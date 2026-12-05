import OMAStatements.S_mo_134137

/-!
Proof of OMA.S_mo_134137.main:
  forall N >= 2, forall n, h N (n + 1) <= h N n.

Architecture:
1. Formal power series Z[[X]] helpers (invOneSub, qPoch, invPoch, pochInf, invPochInf, seriesSum).
2. Connect h N n to the partition-length generating series H n.
3. Prove Euler's two q-series identities and the finite q-binomial theorem, then deduce
   Garvan's crank generating series formula H n = invPochInf 1 * M n.
4. Prove Ji-Zang's Lemma 6.1, Lemma 6.2, Theorem 6.3 (m >= 1), Theorem 6.4 (m >= 2),
   and Theorem 6.5 (m >= 3), resolving n >= 2 (m >= 3) and n = 1 (m = 2) cleanly.
5. Prove Ji-Zang's Lemmas 9.2, 9.3, 9.4, Theorem 9.1 (m = 1), combine with a finite
   degree-178 polynomial certificate for k <= 160 and an elementary rectangle lower bound
   on p_4(k - 36) for k >= 161 to resolve n = 0 (m = 1).
-/

open PowerSeries Finset

namespace OMA.Mo134137

abbrev PS := PowerSeries ℤ

/-! ### Part 1: Formal power series helpers -/

noncomputable def invOneSub (k : ℕ) : PS :=
  PowerSeries.mk fun n => if k = 0 then 0 else if k ∣ n then 1 else 0

@[simp]
lemma coeff_invOneSub (k n : ℕ) :
    (invOneSub k).coeff n = if k = 0 then 0 else if k ∣ n then 1 else 0 :=
  PowerSeries.coeff_mk _ _

lemma invOneSub_nonneg (k n : ℕ) : 0 ≤ (invOneSub k).coeff n := by
  rw [coeff_invOneSub]
  split_ifs <;> omega

lemma one_sub_X_pow_mul_invOneSub {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k) * invOneSub k = 1 := by
  have hk0 : k ≠ 0 := by omega
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [coeff_invOneSub, hk0, ↓reduceIte]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    have hdvd : k ∣ n ↔ k ∣ n - k := ⟨fun h => Nat.dvd_sub h (dvd_refl k),
      fun h => by simpa [Nat.sub_add_cancel hkn] using dvd_add h (dvd_refl k)⟩
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    by_cases h : k ∣ n
    · have h' : k ∣ n - k := hdvd.mp h
      simp [h, h']
    · have h' : ¬ k ∣ n - k := mt hdvd.mpr h
      simp [h, h']
  · rw [if_neg hkn, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      have hndvd : ¬ k ∣ n := fun h => hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndvd]

lemma invOneSub_mul_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) :
    invOneSub k * (1 - X ^ k) = 1 := by
  rw [mul_comm]
  exact one_sub_X_pow_mul_invOneSub hk

noncomputable def qPoch (a m : ℕ) : PS :=
  ∏ i ∈ Finset.range m, (1 - X ^ (a + i))

noncomputable def invPoch (a m : ℕ) : PS :=
  ∏ i ∈ Finset.range m, invOneSub (a + i)

@[simp] lemma qPoch_zero (a : ℕ) : qPoch a 0 = 1 := by simp [qPoch]
@[simp] lemma invPoch_zero (a : ℕ) : invPoch a 0 = 1 := by simp [invPoch]

lemma qPoch_succ (a m : ℕ) : qPoch a (m + 1) = qPoch a m * (1 - X ^ (a + m)) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_succ' (a m : ℕ) : qPoch a (m + 1) = (1 - X ^ a) * qPoch (a + 1) m := by
  simp only [qPoch, Finset.prod_range_succ']
  rw [mul_comm]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
  ring_nf

lemma invPoch_succ (a m : ℕ) : invPoch a (m + 1) = invPoch a m * invOneSub (a + m) := by
  simp [invPoch, Finset.prod_range_succ]

lemma invPoch_succ' (a m : ℕ) : invPoch a (m + 1) = invOneSub a * invPoch (a + 1) m := by
  simp only [invPoch, Finset.prod_range_succ']
  rw [mul_comm]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
  ring_nf

lemma qPoch_mul_invPoch {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    qPoch a m * invPoch a m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPoch_succ, invPoch_succ]
    calc (qPoch a m * (1 - X ^ (a + m))) * (invPoch a m * invOneSub (a + m))
        = (qPoch a m * invPoch a m) * ((1 - X ^ (a + m)) * invOneSub (a + m)) := by ring
      _ = 1 * 1 := by rw [ih, one_sub_X_pow_mul_invOneSub (by omega)]
      _ = 1 := one_mul 1

lemma coeff_nonneg_mul {f g : PS} (hf : ∀ n, 0 ≤ f.coeff n) (hg : ∀ n, 0 ≤ g.coeff n)
    (n : ℕ) : 0 ≤ (f * g).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → PS)
    (hf : ∀ i ∈ s, ∀ n, 0 ≤ (f i).coeff n) : ∀ n, 0 ≤ (∏ i ∈ s, f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) n

lemma invPoch_nonneg (a m n : ℕ) : 0 ≤ (invPoch a m).coeff n :=
  coeff_nonneg_prod (Finset.range m) (fun i => invOneSub (a + i))
    (fun i _ k => invOneSub_nonneg (a + i) k) n

lemma qPoch_add (a m k : ℕ) : qPoch a (m + k) = qPoch a m * qPoch (a + m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ]
    ring_nf

lemma invPoch_add (a m k : ℕ) : invPoch a (m + k) = invPoch a m * invPoch (a + m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, invPoch_succ, ih, invPoch_succ]
    ring_nf

lemma coeff_mul_one_sub_X_pow_of_lt {k n : ℕ} (hk : n < k) (f : PS) :
    (f * (1 - X ^ k)).coeff n = f.coeff n := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]

lemma coeff_mul_invOneSub_of_lt {k n : ℕ} (hk : n < k) (f : PS) :
    (f * invOneSub k).coeff n = f.coeff n := by
  rw [PowerSeries.coeff_mul]
  have hk0 : k ≠ 0 := by omega
  have hsingle : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      f.coeff p.1 * (invOneSub k).coeff p.2 = if p = (n, 0) then f.coeff n else 0 := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp0 : p.2 = 0
    · have hp1 : p.1 = n := by omega
      have hpeq : p = (n, 0) := Prod.ext hp1 hp0
      simp [hpeq, coeff_invOneSub, hk0]
    · have hne : p ≠ (n, 0) := fun h => hp0 (congrArg Prod.snd h)
      have hp2lt : p.2 < k := by omega
      have hndvd : ¬ k ∣ p.2 := fun hd => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hd
        omega
      simp [hne, coeff_invOneSub, hk0, hndvd]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  simp

noncomputable def pochInf (a : ℕ) : PS :=
  PowerSeries.mk fun n => (qPoch a (n + 1)).coeff n

noncomputable def invPochInf (a : ℕ) : PS :=
  PowerSeries.mk fun n => (invPoch a (n + 1)).coeff n

lemma coeff_pochInf_eq (a n m : ℕ) (hm : n < a + m) :
    (pochInf a).coeff n = (qPoch a m).coeff n := by
  rw [pochInf, PowerSeries.coeff_mk]
  have hgen : ∀ s t, n < a + s → s ≤ t → (qPoch a t).coeff n = (qPoch a s).coeff n := by
    intro s t hs hst
    induction t with
    | zero =>
      have : s = 0 := by omega
      subst this; rfl
    | succ t ih =>
      by_cases hst' : s ≤ t
      · rw [qPoch_succ, coeff_mul_one_sub_X_pow_of_lt (by omega), ih hst']
      · have : s = t + 1 := by omega
        subst this; rfl
  rcases le_or_gt m (n + 1) with hle | hgt
  · exact hgen m (n + 1) hm hle
  · exact (hgen (n + 1) m (by omega) (le_of_lt hgt)).symm

lemma coeff_invPochInf_eq (a n m : ℕ) (hm : n < a + m) :
    (invPochInf a).coeff n = (invPoch a m).coeff n := by
  rw [invPochInf, PowerSeries.coeff_mk]
  have hgen : ∀ s t, n < a + s → s ≤ t → (invPoch a t).coeff n = (invPoch a s).coeff n := by
    intro s t hs hst
    induction t with
    | zero =>
      have : s = 0 := by omega
      subst this; rfl
    | succ t ih =>
      by_cases hst' : s ≤ t
      · rw [invPoch_succ, coeff_mul_invOneSub_of_lt (by omega), ih hst']
      · have : s = t + 1 := by omega
        subst this; rfl
  rcases le_or_gt m (n + 1) with hle | hgt
  · exact hgen m (n + 1) hm hle
  · exact (hgen (n + 1) m (by omega) (le_of_lt hgt)).symm

lemma invPochInf_nonneg (a n : ℕ) : 0 ≤ (invPochInf a).coeff n := by
  rw [invPochInf, PowerSeries.coeff_mk]
  exact invPoch_nonneg a (n + 1) n

lemma pochInf_mul_invPochInf {a : ℕ} (ha : 1 ≤ a) :
    pochInf a * invPochInf a = 1 := by
  ext n
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      (pochInf a).coeff p.1 * (invPochInf a).coeff p.2 =
      (qPoch a (n + 1)).coeff p.1 * (invPoch a (n + 1)).coeff p.2 := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_pochInf_eq a p.1 (n + 1) (by omega),
      coeff_invPochInf_eq a p.2 (n + 1) (by omega)]
  rw [Finset.sum_congr rfl h1, ← PowerSeries.coeff_mul, qPoch_mul_invPoch ha (n + 1)]

lemma pochInf_eq_one_sub_mul {a : ℕ} :
    pochInf a = (1 - X ^ a) * pochInf (a + 1) := by
  ext n
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      (1 - X ^ a : PS).coeff p.1 * (pochInf (a + 1)).coeff p.2 =
      (1 - X ^ a : PS).coeff p.1 * (qPoch (a + 1) (n + 1)).coeff p.2 := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_pochInf_eq (a + 1) p.2 (n + 1) (by omega)]
  rw [Finset.sum_congr rfl h1, ← PowerSeries.coeff_mul, ← qPoch_succ']
  exact coeff_pochInf_eq a n (n + 2) (by omega)

lemma invPochInf_eq_invOneSub_mul {a : ℕ} :
    invPochInf a = invOneSub a * invPochInf (a + 1) := by
  ext n
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      (invOneSub a).coeff p.1 * (invPochInf (a + 1)).coeff p.2 =
      (invOneSub a).coeff p.1 * (invPoch (a + 1) (n + 1)).coeff p.2 := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_invPochInf_eq (a + 1) p.2 (n + 1) (by omega)]
  rw [Finset.sum_congr rfl h1, ← PowerSeries.coeff_mul, ← invPoch_succ']
  exact coeff_invPochInf_eq a n (n + 2) (by omega)

lemma one_sub_mul_invPochInf {a : ℕ} (ha : 1 ≤ a) :
    (1 - X ^ a) * invPochInf a = invPochInf (a + 1) := by
  rw [invPochInf_eq_invOneSub_mul, ← mul_assoc, one_sub_X_pow_mul_invOneSub ha, one_mul]

lemma pochInf_mul_invPoch {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    pochInf a * invPoch a m = pochInf (a + m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [invPoch_succ', pochInf_eq_one_sub_mul]
    calc ((1 - X ^ a) * pochInf (a + 1)) * (invOneSub a * invPoch (a + 1) m)
        = ((1 - X ^ a) * invOneSub a) * (pochInf (a + 1) * invPoch (a + 1) m) := by ring
      _ = 1 * pochInf (a + 1 + m) := by
          rw [one_sub_X_pow_mul_invOneSub ha, ih (by omega)]
      _ = pochInf (a + (m + 1)) := by ring_nf

lemma invPochInf_mul_qPoch {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    invPochInf a * qPoch a m = invPochInf (a + m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [qPoch_succ']
    calc invPochInf a * ((1 - X ^ a) * qPoch (a + 1) m)
        = ((1 - X ^ a) * invPochInf a) * qPoch (a + 1) m := by ring
      _ = invPochInf (a + 1) * qPoch (a + 1) m := by rw [one_sub_mul_invPochInf ha]
      _ = invPochInf (a + 1 + m) := ih (by omega)
      _ = invPochInf (a + (m + 1)) := by ring_nf

lemma invPoch_mul_invPochInf {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    invPoch a m * invPochInf (a + m) = invPochInf a := by
  rw [← invPochInf_mul_qPoch ha m]
  calc invPoch a m * (invPochInf a * qPoch a m)
      = invPochInf a * (qPoch a m * invPoch a m) := by ring
    _ = invPochInf a := by rw [qPoch_mul_invPoch ha m, mul_one]

/-! ### Part 2: Order-supported infinite sums `seriesSum` -/

noncomputable def seriesSum (f : ℕ → PS) : PS :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), (f k).coeff n

def VanishAbove (f : ℕ → PS) : Prop :=
  ∀ k n, n < k → (f k).coeff n = 0

lemma coeff_seriesSum (f : ℕ → PS) (n : ℕ) :
    (seriesSum f).coeff n = ∑ k ∈ Finset.range (n + 1), (f k).coeff n :=
  PowerSeries.coeff_mk _ _

lemma coeff_seriesSum_eq_sum {f : ℕ → PS} (hf : VanishAbove f) {n M : ℕ} (hM : n < M) :
    (seriesSum f).coeff n = ∑ k ∈ Finset.range M, (f k).coeff n := by
  rw [coeff_seriesSum]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hM))
  intro k hk hkn
  rw [Finset.mem_range] at hk hkn
  exact hf k n (by omega)

lemma vanishAbove_add {f g : ℕ → PS} (hf : VanishAbove f) (hg : VanishAbove g) :
    VanishAbove (fun k => f k + g k) := by
  intro k n hnk
  rw [map_add, hf k n hnk, hg k n hnk, add_zero]

lemma vanishAbove_sub {f g : ℕ → PS} (hf : VanishAbove f) (hg : VanishAbove g) :
    VanishAbove (fun k => f k - g k) := by
  intro k n hnk
  rw [map_sub, hf k n hnk, hg k n hnk, sub_zero]

lemma vanishAbove_mul_left (P : PS) {f : ℕ → PS} (hf : VanishAbove f) :
    VanishAbove (fun k => P * f k) := by
  intro k n hnk
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hpn : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf k p.2 (by omega), mul_zero]

lemma vanishAbove_X_pow_mul {e : ℕ → ℕ} (he : ∀ k, k ≤ e k) (g : ℕ → PS) :
    VanishAbove (fun k => X ^ (e k) * g k) := by
  intro k n hnk
  rw [PowerSeries.coeff_X_pow_mul']
  have := he k
  rw [if_neg (by omega)]

lemma vanishAbove_ite_shift {f : ℕ → PS} (hf : VanishAbove f) (m : ℕ) :
    VanishAbove (fun k => if k < m then 0 else f k) := by
  intro k n hnk
  dsimp only
  split_ifs
  · simp
  · exact hf k n hnk

lemma vanishAbove_shift {f : ℕ → PS} (hf : VanishAbove f) :
    VanishAbove (fun k => f (k + 1)) := by
  intro k n hnk
  exact hf (k + 1) n (by omega)

lemma seriesSum_add (f g : ℕ → PS) :
    seriesSum (fun k => f k + g k) = seriesSum f + seriesSum g := by
  ext n
  simp [coeff_seriesSum, Finset.sum_add_distrib]

lemma seriesSum_sub (f g : ℕ → PS) :
    seriesSum (fun k => f k - g k) = seriesSum f - seriesSum g := by
  ext n
  simp [coeff_seriesSum, Finset.sum_sub_distrib]

lemma mul_seriesSum (P : PS) {f : ℕ → PS} (hf : VanishAbove f) :
    P * seriesSum f = seriesSum (fun k => P * f k) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_seriesSum]
  have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      P.coeff p.1 * (seriesSum f).coeff p.2 =
      ∑ k ∈ Finset.range (n + 1), P.coeff p.1 * (f k).coeff p.2 := by
    intro p hp
    have hpn : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_seriesSum_eq_sum hf (n := p.2) (M := n + 1) (by omega), Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul]

lemma seriesSum_mul (P : PS) {f : ℕ → PS} (hf : VanishAbove f) :
    seriesSum f * P = seriesSum (fun k => f k * P) := by
  rw [mul_comm, mul_seriesSum P hf]
  congr 1; funext k; ring

lemma seriesSum_succ {f : ℕ → PS} (hf : VanishAbove f) :
    seriesSum f = f 0 + seriesSum (fun k => f (k + 1)) := by
  ext n
  rw [map_add, coeff_seriesSum, coeff_seriesSum, Finset.sum_range_succ']
  have h0 : (f (n + 1)).coeff n = 0 := hf (n + 1) n (Nat.lt_succ_self n)
  have h2 : ∑ x ∈ Finset.range (n + 1), (f (x + 1)).coeff n =
      ∑ x ∈ Finset.range n, (f (x + 1)).coeff n := by
    rw [Finset.sum_range_succ, h0, add_zero]
  rw [h2, add_comm]

lemma seriesSum_shift_eq {f : ℕ → PS} (hf : VanishAbove f) (h0 : f 0 = 0) :
    seriesSum f = seriesSum (fun k => f (k + 1)) := by
  rw [seriesSum_succ hf, h0, zero_add]

lemma seriesSum_nonneg (f : ℕ → PS) (hf : ∀ k n, 0 ≤ (f k).coeff n) (n : ℕ) :
    0 ≤ (seriesSum f).coeff n := by
  rw [coeff_seriesSum]
  exact Finset.sum_nonneg fun k _ => hf k n

lemma seriesSum_comm {g : ℕ → ℕ → PS}
    (_hg1 : ∀ k i n, n < k → (g k i).coeff n = 0)
    (_hg2 : ∀ k i n, n < i → (g k i).coeff n = 0) :
    seriesSum (fun k => seriesSum (fun i => g k i)) =
    seriesSum (fun i => seriesSum (fun k => g k i)) := by
  ext n
  rw [coeff_seriesSum, coeff_seriesSum]
  have hL : ∀ k ∈ Finset.range (n + 1),
      (seriesSum (fun i => g k i)).coeff n = ∑ i ∈ Finset.range (n + 1), (g k i).coeff n :=
    fun k _ => coeff_seriesSum _ n
  have hR : ∀ i ∈ Finset.range (n + 1),
      (seriesSum (fun k => g k i)).coeff n = ∑ k ∈ Finset.range (n + 1), (g k i).coeff n :=
    fun i _ => coeff_seriesSum _ n
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

/-! ### Part 3: Partition count with exact number of parts -/

lemma multiset_card_le_sum (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) : s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha := hs a (by simp)
    have ht := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    omega

def partCardCount (L n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = L)).card

lemma partCardCount_zero (n : ℕ) : partCardCount 0 n = if n = 0 then 1 else 0 := by
  unfold partCardCount
  rcases n with _ | n
  · simp
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hsum := p.parts_sum
    rw [Multiset.card_eq_zero.mp hp, Multiset.sum_zero] at hsum
    omega

lemma partCardCount_gt {L n : ℕ} (h : n < L) : partCardCount L n = 0 := by
  unfold partCardCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have h1 := multiset_card_le_sum p.parts (fun x hx => p.parts_pos hx)
  rw [p.parts_sum, hp] at h1
  omega

lemma partCardCount_succ_eq (L m : ℕ) :
    partCardCount (L + 1) (m + 1) =
      partCardCount L m + (if L ≤ m then partCardCount (L + 1) (m - L) else 0) := by
  classical
  unfold partCardCount
  set S := (Finset.univ : Finset (Nat.Partition (m + 1))).filter (fun p => p.parts.card = L + 1)
  have hsplit : S.card =
      (S.filter (fun p => 1 ∈ p.parts)).card + (S.filter (fun p => 1 ∉ p.parts)).card := by
    simp only [Finset.card_eq_sum_ones]
    exact (Finset.sum_filter_add_sum_filter_not S (fun p => 1 ∈ p.parts) (fun _ => 1)).symm
  rw [hsplit]
  congr 1
  · refine Finset.card_bij
      (fun p hp =>
        let h1 : 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
        ⟨p.parts.erase 1,
          fun hx => p.parts_pos (Multiset.erase_subset _ _ hx),
          by
            have hs : 1 + (p.parts.erase 1).sum = m + 1 := by
              simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h1)
            omega⟩)
      ?_ ?_ ?_
    · intro p hp
      have hcard : p.parts.card = L + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have h1 : 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.card_erase_of_mem h1,
        hcard, Nat.pred_succ]
    · intro p1 hp1 p2 hp2 heq
      have h1 : 1 ∈ p1.parts := (Finset.mem_filter.mp hp1).2
      have h2 : 1 ∈ p2.parts := (Finset.mem_filter.mp hp2).2
      have hparts : p1.parts.erase 1 = p2.parts.erase 1 := congrArg Nat.Partition.parts heq
      ext x
      have hc := congrArg (fun ms => 1 ::ₘ ms) hparts
      simpa [Multiset.cons_erase h1, Multiset.cons_erase h2] using congrArg (Multiset.count x) hc
    · intro q hq
      have hqcard : q.parts.card = L := (Finset.mem_filter.mp hq).2
      refine ⟨⟨1 ::ₘ q.parts, fun hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · exact q.parts_pos hx,
        by simp [q.parts_sum, Nat.add_comm]⟩, ?_, ?_⟩
      · simp [S, hqcard]
      · ext x; simp [Multiset.erase_cons_head]
  · split_ifs with hLm
    · refine Finset.card_bij
        (fun p hp =>
          let hpS := (Finset.mem_filter.mp hp).1
          let hcard : p.parts.card = L + 1 := (Finset.mem_filter.mp hpS).2
          let hnot1 : 1 ∉ p.parts := (Finset.mem_filter.mp hp).2
          ⟨p.parts.map (· - 1),
            fun {x} hx => by
              rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
              have hypos := p.parts_pos hy
              have hyne : y ≠ 1 := fun h => hnot1 (h ▸ hy)
              omega,
            by
              have hmap : (p.parts.map (· - 1)).sum + p.parts.card = p.parts.sum := by
                have h2 : ∀ y ∈ p.parts, (y - 1) + 1 = y := fun y hy => by
                  have hypos := p.parts_pos hy
                  have hyne : y ≠ 1 := fun h => hnot1 (h ▸ hy)
                  omega
                have hs : (p.parts.map (fun y => (y - 1) + 1)).sum = p.parts.sum := by
                  rw [Multiset.map_congr rfl h2, Multiset.map_id']
                rw [← hs]
                clear hs h2
                induction p.parts using Multiset.induction with
                | empty => simp
                | cons a s ih =>
                  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
                    Multiset.card_cons]
                  omega
              rw [p.parts_sum, hcard] at hmap
              omega⟩)
        ?_ ?_ ?_
      · intro p hp
        have hcard : p.parts.card = L + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp [hcard]
      · intro p1 hp1 p2 hp2 heq
        have hnot1 : 1 ∉ p1.parts := (Finset.mem_filter.mp hp1).2
        have hnot2 : 1 ∉ p2.parts := (Finset.mem_filter.mp hp2).2
        have hparts : p1.parts.map (· - 1) = p2.parts.map (· - 1) := congrArg Nat.Partition.parts heq
        have hinv : ∀ (p : Nat.Partition (m + 1)), 1 ∉ p.parts →
            (p.parts.map (· - 1)).map (· + 1) = p.parts := fun p hnot => by
          rw [Multiset.map_map, Multiset.map_congr rfl (fun y hy => by
            have hypos := p.parts_pos hy
            have hyne : y ≠ 1 := fun h => hnot (h ▸ hy)
            change (y - 1) + 1 = y
            omega), Multiset.map_id']
        exact Nat.Partition.ext (by rw [← hinv p1 hnot1, ← hinv p2 hnot2, hparts])
      · intro q hq
        have hqcard : q.parts.card = L + 1 := (Finset.mem_filter.mp hq).2
        have hsum : (q.parts.map (· + 1)).sum = m + 1 := by
          have hs : (q.parts.map (· + 1)).sum = q.parts.sum + q.parts.card := by
            induction q.parts using Multiset.induction with
            | empty => simp
            | cons a s ih =>
              rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons]
              omega
          rw [hs, q.parts_sum, hqcard]
          omega
        refine ⟨⟨q.parts.map (· + 1),
          fun hx => by
            rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
            omega,
          hsum⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Multiset.card_map, hqcard]
          intro h
          rcases Multiset.mem_map.mp h with ⟨y, hy, hy1⟩
          have := q.parts_pos hy
          omega
        · ext x
          simp [Multiset.map_map]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hnot1
      have hcard : p.parts.card = L + 1 := (Finset.mem_filter.mp hp).2
      have h2sum : 2 * p.parts.card ≤ p.parts.sum := by
        have hle : ∀ y ∈ p.parts, 2 ≤ y := fun y hy => by
          have hypos := p.parts_pos hy
          have hyne : y ≠ 1 := fun h => hnot1 (h ▸ hy)
          omega
        have hs : 2 * p.parts.card = (p.parts.map (fun _ => 2)).sum := by simp [mul_comm]
        rw [hs]
        clear hs
        have hms : ∀ ms : Multiset ℕ, (∀ y ∈ ms, 2 ≤ y) →
            (ms.map (fun _ => 2)).sum ≤ ms.sum := fun ms => by
          induction ms using Multiset.induction with
          | empty => intro _; simp
          | cons a s ih =>
            intro hms'
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            have ha := hms' a (Multiset.mem_cons_self a s)
            have ht := ih (fun y hy => hms' y (Multiset.mem_cons_of_mem hy))
            omega
        exact hms p.parts hle
      rw [p.parts_sum, hcard] at h2sum
      omega

noncomputable def pExact (L : ℕ) : PS :=
  PowerSeries.mk fun n => (partCardCount L n : ℤ)

lemma pExact_eq_X_pow_mul_invPoch (L : ℕ) :
    pExact L = X ^ L * invPoch 1 L := by
  induction L with
  | zero =>
    ext n
    rw [pExact, PowerSeries.coeff_mk, partCardCount_zero, pow_zero, invPoch_zero, mul_one,
      PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ L ih =>
    have hmul : (1 - X ^ (L + 1)) * pExact (L + 1) = X * pExact L := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ← pow_one (X : PS),
        PowerSeries.coeff_X_pow_mul']
      rcases n with _ | m
      · simp [pExact, partCardCount_gt (by omega : 0 < L + 1)]
      · simp only [Nat.add_one_sub_one, pExact, PowerSeries.coeff_mk,
          show (1 : ℕ) ≤ m + 1 from by omega, ↓reduceIte]
        have hrec := partCardCount_succ_eq L m
        by_cases hLm : L + 1 ≤ m + 1
        · have hLm' : L ≤ m := by omega
          rw [if_pos hLm]
          rw [if_pos hLm'] at hrec
          have hsub : m + 1 - (L + 1) = m - L := by omega
          rw [hsub]
          omega
        · have hLm' : ¬ L ≤ m := by omega
          rw [if_neg hLm]
          rw [if_neg hLm'] at hrec
          omega
    calc pExact (L + 1)
        = (invOneSub (L + 1) * (1 - X ^ (L + 1))) * pExact (L + 1) := by
            rw [invOneSub_mul_one_sub_X_pow (by omega), one_mul]
      _ = invOneSub (L + 1) * ((1 - X ^ (L + 1)) * pExact (L + 1)) := by ring
      _ = invOneSub (L + 1) * (X * (X ^ L * invPoch 1 L)) := by rw [hmul, ih]
      _ = X ^ (L + 1) * (invPoch 1 L * invOneSub (L + 1)) := by ring
      _ = X ^ (L + 1) * invPoch 1 (L + 1) := by rw [invPoch_succ, Nat.add_comm 1 L]

noncomputable def H_series (n : ℕ) : PS :=
  seriesSum fun b => X ^ (2 * b + n) * invPoch 1 (b + n) * invPoch 1 b

lemma h_eq_coeff_H (N n : ℕ) : (OMA.S_mo_134137.h N n : ℤ) = (H_series n).coeff N := by
  classical
  unfold OMA.S_mo_134137.h
  rw [Nat.cast_sum]
  have h1 : ∀ k ∈ Finset.range (N + 1),
      (((Finset.univ : Finset (Nat.Partition k × Nat.Partition (N - k))).filter
        (fun p => Multiset.card p.1.parts = Multiset.card p.2.parts + n)).card : ℤ) =
      ∑ b ∈ Finset.range (N + 1), (partCardCount (b + n) k : ℤ) * (partCardCount b (N - k) : ℤ) := by
    intro k _
    have hfib :
        ((Finset.univ : Finset (Nat.Partition k × Nat.Partition (N - k))).filter
          (fun p => Multiset.card p.1.parts = Multiset.card p.2.parts + n)) =
        (Finset.range (N + 1)).biUnion (fun b =>
          ((Finset.univ : Finset (Nat.Partition k)).filter (fun p1 => p1.parts.card = b + n)) ×ˢ
          ((Finset.univ : Finset (Nat.Partition (N - k))).filter (fun p2 => p2.parts.card = b))) := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_product]
      constructor
      · intro hp
        refine ⟨p2.parts.card, ?_, ?_, rfl⟩
        · have hc : p2.parts.card ≤ N - k := by
            simpa [p2.parts_sum] using multiset_card_le_sum p2.parts (fun x hx => p2.parts_pos hx)
          omega
        · exact hp
      · rintro ⟨b, _, h1, rfl⟩
        exact h1
    rw [hfib, Finset.card_biUnion]
    · simp [partCardCount, Finset.card_product]
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨p1, p2⟩ hmem1 hmem2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      exact hne (hmem1.2.symm.trans hmem2.2)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [H_series, coeff_seriesSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmul : (X ^ (2 * b + n) * invPoch 1 (b + n) * invPoch 1 b : PS) =
      pExact (b + n) * pExact b := by
    rw [pExact_eq_X_pow_mul_invPoch, pExact_eq_X_pow_mul_invPoch]
    ring
  rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [pExact]

/-! ### Part 4: Euler identities, q-binomial theorem, and Garvan crank formula -/

lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_one_sub_one]
    have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

lemma tri_sum_identity (m k : ℕ) (hk : k ≤ m) :
    k ^ 2 + k + (m - k) * (m - k - 1) / 2 + (m - k) * k =
    m * (m - 1) / 2 + k * (k - 1) / 2 + 2 * k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have h2 (a : ℕ) : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
    rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rcases r with _ | r <;> simp; ring_nf; omega
    · simp; ring_nf; omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  have hk2 := h2 k
  have hm2 := h2 (k + d)
  have hd2 := h2 d
  have h1 : 2 * (k ^ 2 + k + d * (d - 1) / 2 + d * k) =
      2 * k ^ 2 + 2 * k + d * (d - 1) + 2 * (d * k) := by
    rw [mul_add, mul_add, mul_add, hd2]
  have h2' : 2 * ((k + d) * (k + d - 1) / 2 + k * (k - 1) / 2 + 2 * k) =
      (k + d) * (k + d - 1) + k * (k - 1) + 4 * k := by
    rw [mul_add, mul_add, hm2, hk2]; ring
  rw [h1, h2']
  rcases k with _ | k <;> rcases d with _ | d <;> simp <;> ring

noncomputable def eulerAlt (c : ℕ) : PS :=
  seriesSum fun k => (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * invPoch 1 k

lemma vanishAbove_eulerAlt {c : ℕ} (hc : 1 ≤ c) :
    VanishAbove (fun k => (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * invPoch 1 k) := by
  intro k n hnk
  dsimp only
  have heq : (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * invPoch 1 k =
      X ^ (k * (k - 1) / 2 + k * c) * ((-1 : PS) ^ k * invPoch 1 k) := by ring
  rw [heq, PowerSeries.coeff_X_pow_mul']
  have hle0 : k ≤ k * c := Nat.le_mul_of_pos_right k hc
  have hle : k ≤ k * (k - 1) / 2 + k * c := by omega
  rw [if_neg (by omega)]

lemma eulerAlt_eq_one_sub_mul {c : ℕ} (hc : 1 ≤ c) :
    eulerAlt c = (1 - X ^ c) * eulerAlt (c + 1) := by
  have hdiff : eulerAlt c - eulerAlt (c + 1) = - X ^ c * eulerAlt (c + 1) := by
    unfold eulerAlt
    rw [← seriesSum_sub]
    have hterm : (fun k => (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * invPoch 1 k -
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * (c + 1)) * invPoch 1 k) =
        (fun k => (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * (1 - X ^ k) * invPoch 1 k) := by
      funext k
      have hpow : (X : PS) ^ (k * (k - 1) / 2 + k * (c + 1)) =
          X ^ (k * (k - 1) / 2 + k * c) * X ^ k := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      ring
    rw [hterm]
    have hv : VanishAbove (fun k =>
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * c) * (1 - X ^ k) * invPoch 1 k) := by
      have hv' := vanishAbove_sub (vanishAbove_eulerAlt hc)
        (vanishAbove_eulerAlt (by omega : 1 ≤ c + 1))
      intro k n hnk
      dsimp only
      have htk := congrFun hterm k
      rw [← htk]
      exact hv' k n hnk
    rw [seriesSum_shift_eq hv (by simp)]
    rw [mul_seriesSum _ (vanishAbove_eulerAlt (by omega))]
    congr 1
    funext k
    have hinv : (1 - X ^ (k + 1)) * invPoch 1 (k + 1) = invPoch 1 k := by
      rw [invPoch_succ, Nat.add_comm 1 k]
      calc (1 - X ^ (k + 1)) * (invPoch 1 k * invOneSub (k + 1))
          = invPoch 1 k * ((1 - X ^ (k + 1)) * invOneSub (k + 1)) := by ring
        _ = invPoch 1 k := by rw [one_sub_X_pow_mul_invOneSub (by omega), mul_one]
    have hexp : (k + 1) * k / 2 + (k + 1) * c = c + (k * (k - 1) / 2 + k * (c + 1)) := by
      rw [tri_succ]; ring
    calc (-1 : PS) ^ (k + 1) * X ^ ((k + 1) * ((k + 1) - 1) / 2 + (k + 1) * c) *
          (1 - X ^ (k + 1)) * invPoch 1 (k + 1)
        = (-1 : PS) ^ (k + 1) * X ^ ((k + 1) * k / 2 + (k + 1) * c) *
            ((1 - X ^ (k + 1)) * invPoch 1 (k + 1)) := by
          simp only [Nat.add_one_sub_one]; ring
      _ = (-1 : PS) ^ (k + 1) * X ^ (c + (k * (k - 1) / 2 + k * (c + 1))) * invPoch 1 k := by
          rw [hinv, hexp]
      _ = - X ^ c * ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * (c + 1)) * invPoch 1 k) := by
          rw [pow_succ, pow_add]; ring
  calc eulerAlt c = eulerAlt (c + 1) + (eulerAlt c - eulerAlt (c + 1)) := by ring
    _ = eulerAlt (c + 1) + (- X ^ c * eulerAlt (c + 1)) := by rw [hdiff]
    _ = (1 - X ^ c) * eulerAlt (c + 1) := by ring

lemma eulerAlt_eq_pochInf {c : ℕ} (hc : 1 ≤ c) : eulerAlt c = pochInf c := by
  have hprod : ∀ m, eulerAlt c = qPoch c m * eulerAlt (c + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc eulerAlt c = qPoch c m * eulerAlt (c + m) := ih
        _ = qPoch c m * ((1 - X ^ (c + m)) * eulerAlt (c + m + 1)) := by
            rw [eulerAlt_eq_one_sub_mul (by omega)]
        _ = (qPoch c m * (1 - X ^ (c + m))) * eulerAlt (c + (m + 1)) := by
            rw [mul_assoc, Nat.add_assoc]
        _ = qPoch c (m + 1) * eulerAlt (c + (m + 1)) := by rw [qPoch_succ]
  ext n
  rw [hprod (n + 1), coeff_pochInf_eq c n (n + 1) (by omega), PowerSeries.coeff_mul]
  have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
      (qPoch c (n + 1)).coeff p.1 * (eulerAlt (c + (n + 1))).coeff p.2 =
      if p = (n, 0) then (qPoch c (n + 1)).coeff n else 0 := by
    intro p hp
    have hpn : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp0 : p.2 = 0
    · have hp1 : p.1 = n := by omega
      have hpeq : p = (n, 0) := Prod.ext hp1 hp0
      have he0 : (eulerAlt (c + (n + 1))).coeff 0 = 1 := by
        rw [eulerAlt, coeff_seriesSum, Finset.range_one, Finset.sum_singleton]
        simp
      rw [if_pos hpeq, hp0, he0, hp1, mul_one]
    · have hne : p ≠ (n, 0) := fun h => hp0 (congrArg Prod.snd h)
      rw [if_neg hne]
      have he2 : (eulerAlt (c + (n + 1))).coeff p.2 = 0 := by
        rw [eulerAlt, coeff_seriesSum]
        apply Finset.sum_eq_zero
        intro k _
        have heq : (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + k * (c + (n + 1))) * invPoch 1 k =
            X ^ (k * (k - 1) / 2 + k * (c + (n + 1))) * ((-1 : PS) ^ k * invPoch 1 k) := by ring
        rw [heq, PowerSeries.coeff_X_pow_mul']
        rcases k with _ | k
        · simp [PowerSeries.coeff_one, hp0]
        · have hge : p.2 < (k + 1) * ((k + 1) - 1) / 2 + (k + 1) * (c + (n + 1)) := by
            have h1' : n + 1 ≤ (k + 1) * (c + (n + 1)) := by nlinarith
            omega
          rw [if_neg (by omega)]
      rw [he2, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp

noncomputable def eulerPos (c : ℕ) : PS :=
  seriesSum fun k => X ^ (k * c) * invPoch 1 k

lemma vanishAbove_eulerPos {c : ℕ} (hc : 1 ≤ c) :
    VanishAbove (fun k => X ^ (k * c) * invPoch 1 k) :=
  vanishAbove_X_pow_mul (fun k => by nlinarith) _

lemma one_sub_mul_eulerPos {c : ℕ} (hc : 1 ≤ c) :
    (1 - X ^ c) * eulerPos c = eulerPos (c + 1) := by
  have h1 : eulerPos c = 1 + seriesSum (fun j => X ^ ((j + 1) * c) * invPoch 1 (j + 1)) := by
    unfold eulerPos
    rw [seriesSum_succ (vanishAbove_eulerPos hc)]
    simp
  have h2 : X ^ c * eulerPos c = seriesSum (fun j => X ^ ((j + 1) * c) * invPoch 1 j) := by
    unfold eulerPos
    rw [mul_seriesSum _ (vanishAbove_eulerPos hc)]
    congr 1; funext j
    rw [← mul_assoc, ← pow_add, show c + j * c = (j + 1) * c by ring]
  have h3 : eulerPos (c + 1) =
      1 + seriesSum (fun j => X ^ ((j + 1) * (c + 1)) * invPoch 1 (j + 1)) := by
    unfold eulerPos
    rw [seriesSum_succ (vanishAbove_eulerPos (by omega))]
    simp
  rw [sub_mul, one_mul, h2, h1, h3, add_sub_assoc, ← seriesSum_sub]
  congr 1
  congr 1
  funext j
  have hinv : invPoch 1 (j + 1) - invPoch 1 j = X ^ (j + 1) * invPoch 1 (j + 1) := by
    rw [invPoch_succ, Nat.add_comm 1 j]
    have hdiff1 : invOneSub (j + 1) - 1 = X ^ (j + 1) * invOneSub (j + 1) := by
      calc invOneSub (j + 1) - 1
          = invOneSub (j + 1) - (1 - X ^ (j + 1)) * invOneSub (j + 1) := by
            rw [one_sub_X_pow_mul_invOneSub (by omega)]
        _ = X ^ (j + 1) * invOneSub (j + 1) := by ring
    calc invPoch 1 j * invOneSub (j + 1) - invPoch 1 j
        = invPoch 1 j * (invOneSub (j + 1) - 1) := by ring
      _ = invPoch 1 j * (X ^ (j + 1) * invOneSub (j + 1)) := by rw [hdiff1]
      _ = X ^ (j + 1) * (invPoch 1 j * invOneSub (j + 1)) := by ring
  calc X ^ ((j + 1) * c) * invPoch 1 (j + 1) - X ^ ((j + 1) * c) * invPoch 1 j
      = X ^ ((j + 1) * c) * (invPoch 1 (j + 1) - invPoch 1 j) := by ring
    _ = X ^ ((j + 1) * c) * (X ^ (j + 1) * invPoch 1 (j + 1)) := by rw [hinv]
    _ = X ^ ((j + 1) * (c + 1)) * invPoch 1 (j + 1) := by
      rw [← mul_assoc, ← pow_add, show (j + 1) * c + (j + 1) = (j + 1) * (c + 1) by ring]

lemma eulerPos_eq_invPochInf {c : ℕ} (hc : 1 ≤ c) : eulerPos c = invPochInf c := by
  have hprod : ∀ m, qPoch c m * eulerPos c = eulerPos (c + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [qPoch_succ, mul_comm (qPoch c m), mul_assoc, ih, one_sub_mul_eulerPos (by omega)]
      ring_nf
  have hmul : pochInf c * eulerPos c = 1 := by
    ext n
    rw [PowerSeries.coeff_mul]
    have h1 : ∀ (p : ℕ × ℕ), p ∈ HasAntidiagonal.antidiagonal n →
        (pochInf c).coeff p.1 * (eulerPos c).coeff p.2 =
        (qPoch c (n + 1)).coeff p.1 * (eulerPos c).coeff p.2 := by
      intro p hp
      have hpn : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_pochInf_eq c p.1 (n + 1) (by omega)]
    rw [Finset.sum_congr rfl h1, ← PowerSeries.coeff_mul, hprod (n + 1)]
    rw [eulerPos, coeff_seriesSum, PowerSeries.coeff_one]
    have h0 : ∀ k ∈ Finset.range (n + 1),
        (X ^ (k * (c + (n + 1))) * invPoch 1 k).coeff n =
        if k = 0 then (if n = 0 then 1 else 0) else 0 := by
      intro k _
      rw [PowerSeries.coeff_X_pow_mul']
      rcases k with _ | k
      · simp [PowerSeries.coeff_one]
      · have hgt : n < (k + 1) * (c + (n + 1)) := by nlinarith
        rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
    simp
  calc eulerPos c = (invPochInf c * pochInf c) * eulerPos c := by
        rw [mul_comm (invPochInf c), pochInf_mul_invPochInf hc, one_mul]
    _ = invPochInf c * (pochInf c * eulerPos c) := by ring
    _ = invPochInf c := by rw [hmul, mul_one]

noncomputable def qBinom : ℕ → ℕ → PS
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => qBinom m (k + 1) + X ^ (m - k) * qBinom m k

lemma qBinom_of_gt {m k : ℕ} (h : m < k) : qBinom m k = 0 := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k
    · omega
    · simp [qBinom]
  | succ m ih =>
    rcases k with _ | k
    · omega
    · rw [qBinom, ih (by omega), ih (by omega), mul_zero, add_zero]

@[simp]
lemma qBinom_zero_right (m : ℕ) : qBinom m 0 = 1 := by
  induction m with
  | zero => simp [qBinom]
  | succ m _ => simp [qBinom]

@[simp]
lemma qBinom_self (m : ℕ) : qBinom m m = 1 := by
  induction m with
  | zero => simp [qBinom]
  | succ m ih => simp [qBinom, ih, qBinom_of_gt]

lemma qBinom_mul_qPoch {m k : ℕ} (hk : k ≤ m) :
    qPoch 1 k * qPoch 1 (m - k) * qBinom m k = qPoch 1 m := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [qBinom]
  | succ m ih =>
    rcases k with _ | k
    · simp [qBinom]
    · by_cases hkm : k + 1 ≤ m
      · have hk' : k ≤ m := by omega
        have hsub : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [qBinom, hsub, mul_add]
        have t1 : qPoch 1 (k + 1) * qPoch 1 (m - k) * qBinom m (k + 1) =
            (1 - X ^ (m - k)) * qPoch 1 m := by
          have hq : qPoch 1 (m - k) = qPoch 1 (m - (k + 1)) * (1 - X ^ (m - k)) := by
            conv_lhs => rw [hsub2]
            rw [qPoch_succ (1 : ℕ) (m - (k + 1)), show 1 + (m - (k + 1)) = m - k by omega]
          rw [hq]
          calc qPoch 1 (k + 1) * (qPoch 1 (m - (k + 1)) * (1 - X ^ (m - k))) * qBinom m (k + 1)
              = (1 - X ^ (m - k)) * (qPoch 1 (k + 1) * qPoch 1 (m - (k + 1)) * qBinom m (k + 1)) := by ring
            _ = (1 - X ^ (m - k)) * qPoch 1 m := by rw [ih hkm]
        have t2 : qPoch 1 (k + 1) * qPoch 1 (m - k) * (X ^ (m - k) * qBinom m k) =
            X ^ (m - k) * (1 - X ^ (k + 1)) * qPoch 1 m := by
          rw [qPoch_succ 1 k, show 1 + k = k + 1 by omega]
          calc (qPoch 1 k * (1 - X ^ (k + 1))) * qPoch 1 (m - k) * (X ^ (m - k) * qBinom m k)
              = X ^ (m - k) * (1 - X ^ (k + 1)) * (qPoch 1 k * qPoch 1 (m - k) * qBinom m k) := by ring
            _ = X ^ (m - k) * (1 - X ^ (k + 1)) * qPoch 1 m := by rw [ih hk']
        rw [t1, t2, qPoch_succ 1 m, show 1 + m = m + 1 by omega]
        have hexp : (X : PS) ^ (m - k) * X ^ (k + 1) = X ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        calc (1 - X ^ (m - k)) * qPoch 1 m + X ^ (m - k) * (1 - X ^ (k + 1)) * qPoch 1 m
            = (1 - X ^ (m - k) * X ^ (k + 1)) * qPoch 1 m := by ring
          _ = qPoch 1 m * (1 - X ^ (m + 1)) := by rw [hexp]; ring
      · have hkeq : k = m := by omega
        subst hkeq
        simp [qBinom, qBinom_of_gt (by omega : k < k + 1)]

lemma qBinom_eq_qPoch_mul_invPoch {m k : ℕ} (hk : k ≤ m) :
    qBinom m k = qPoch 1 m * invPoch 1 k * invPoch 1 (m - k) := by
  calc qBinom m k
      = (invPoch 1 k * qPoch 1 k) * (invPoch 1 (m - k) * qPoch 1 (m - k)) * qBinom m k := by
        rw [mul_comm (invPoch 1 k), qPoch_mul_invPoch (by omega),
          mul_comm (invPoch 1 (m - k)), qPoch_mul_invPoch (by omega), one_mul, one_mul]
    _ = (qPoch 1 k * qPoch 1 (m - k) * qBinom m k) * invPoch 1 k * invPoch 1 (m - k) := by ring
    _ = qPoch 1 m * invPoch 1 k * invPoch 1 (m - k) := by rw [qBinom_mul_qPoch hk]

lemma qBinom_thm (m : ℕ) (z : PS) :
    ∏ i ∈ Finset.range m, (1 - z * X ^ i) =
    ∑ k ∈ Finset.range (m + 1), (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k := by
  induction m with
  | zero => simp [qBinom]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, mul_one]
    have h1 : (∑ k ∈ Finset.range (m + 1),
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k) =
        ∑ k ∈ Finset.range (m + 2),
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k := by
      symm
      rw [Finset.sum_range_succ, qBinom_of_gt (by omega : m < m + 1), mul_zero, add_zero]
    have h2 : (∑ k ∈ Finset.range (m + 1),
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k) * (z * X ^ m) =
        - ∑ k ∈ Finset.range (m + 1),
        (-1 : PS) ^ (k + 1) * X ^ ((k + 1) * k / 2) * z ^ (k + 1) * (X ^ (m - k) * qBinom m k) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : k * (k - 1) / 2 + m = (k + 1) * k / 2 + (m - k) := by
        rw [tri_succ]; omega
      calc (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k * (z * X ^ m)
          = - ((-1 : PS) ^ (k + 1) * (X ^ (k * (k - 1) / 2 + m)) * z ^ (k + 1) * qBinom m k) := by
            rw [pow_succ z, pow_succ (-1 : PS), pow_add]; ring
        _ = - ((-1 : PS) ^ (k + 1) * X ^ ((k + 1) * k / 2) * z ^ (k + 1) *
              (X ^ (m - k) * qBinom m k)) := by
            rw [hexp, pow_add]; ring
    rw [h2, h1, sub_neg_eq_add]
    have h3 : (∑ k ∈ Finset.range (m + 2),
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom m k) =
        1 + ∑ k ∈ Finset.range (m + 1),
        (-1 : PS) ^ (k + 1) * X ^ ((k + 1) * k / 2) * z ^ (k + 1) * qBinom m (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [h3, add_assoc, ← Finset.sum_add_distrib]
    have h4 : (∑ k ∈ Finset.range (m + 2),
        (-1 : PS) ^ k * X ^ (k * (k - 1) / 2) * z ^ k * qBinom (m + 1) k) =
        1 + ∑ k ∈ Finset.range (m + 1),
        (-1 : PS) ^ (k + 1) * X ^ ((k + 1) * k / 2) * z ^ (k + 1) * qBinom (m + 1) (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [h4]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [qBinom]
    ring

lemma qBinom_thm_X_sq (m : ℕ) :
    qPoch 2 m =
    ∑ k ∈ Finset.range (m + 1),
      (-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k) * qBinom m k := by
  have h := qBinom_thm m (X ^ 2)
  have hL : qPoch 2 m = ∏ i ∈ Finset.range m, (1 - (X : PS) ^ 2 * X ^ i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.add_comm 2 i]
  rw [hL, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_assoc ((-1 : PS) ^ k), ← pow_add]

noncomputable def S1_aux (c : ℕ) : PS :=
  seriesSum fun b => X ^ (2 * b) * invPoch c b * invPoch 1 b

lemma vanishAbove_S1_aux (c : ℕ) :
    VanishAbove (fun b => X ^ (2 * b) * invPoch c b * invPoch 1 b) := fun b m hbm => by
  dsimp only
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

lemma pochInf_mul_S1_aux {c : ℕ} (hc : 1 ≤ c) :
    pochInf 2 * (pochInf c * S1_aux c) =
    seriesSum (fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * qPoch 2 j * invPoch 1 j) := by
  have hv1 := vanishAbove_S1_aux c
  have hLHS1 : pochInf c * S1_aux c =
      seriesSum (fun b => X ^ (2 * b) * pochInf (c + b) * invPoch 1 b) := by
    unfold S1_aux
    rw [mul_seriesSum _ hv1]
    congr 1; funext b
    calc pochInf c * (X ^ (2 * b) * invPoch c b * invPoch 1 b)
        = X ^ (2 * b) * (pochInf c * invPoch c b) * invPoch 1 b := by ring
      _ = X ^ (2 * b) * pochInf (c + b) * invPoch 1 b := by rw [pochInf_mul_invPoch hc]
  have hLHS2 : seriesSum (fun b => X ^ (2 * b) * pochInf (c + b) * invPoch 1 b) =
      seriesSum (fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * invPoch 1 j *
        invPochInf (j + 2)) := by
    let g : ℕ → ℕ → PS := fun b j =>
      (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) * invPoch 1 j * invPoch 1 b
    have hg_swap1 : ∀ b j m, m < b → (g b j).coeff m = 0 := fun b j m hmb => by
      dsimp [g]
      rw [show (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) * invPoch 1 j *
        invPoch 1 b = X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) *
          ((-1 : PS) ^ j * invPoch 1 j * invPoch 1 b) by ring, PowerSeries.coeff_X_pow_mul']
      have hle0 : b ≤ (j + 2) * b := Nat.le_mul_of_pos_left b (by omega)
      have hle : b ≤ j * (j - 1) / 2 + j * c + (j + 2) * b := by omega
      rw [if_neg (by omega)]
    have hg_swap2 : ∀ b j m, m < j → (g b j).coeff m = 0 := fun b j m hmj => by
      dsimp [g]
      rw [show (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) * invPoch 1 j *
        invPoch 1 b = X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) *
          ((-1 : PS) ^ j * invPoch 1 j * invPoch 1 b) by ring, PowerSeries.coeff_X_pow_mul']
      have hle0 : j ≤ j * c := Nat.le_mul_of_pos_right j hc
      have hle : j ≤ j * (j - 1) / 2 + j * c + (j + 2) * b := by omega
      rw [if_neg (by omega)]
    have hA : seriesSum (fun b => X ^ (2 * b) * pochInf (c + b) * invPoch 1 b) =
        seriesSum (fun b => seriesSum (fun j => g b j)) := by
      congr 1; funext b
      rw [← eulerAlt_eq_pochInf (by omega : 1 ≤ c + b), eulerAlt]
      rw [mul_seriesSum _ (vanishAbove_eulerAlt (by omega : 1 ≤ c + b)),
        seriesSum_mul _ (vanishAbove_mul_left _ (vanishAbove_eulerAlt (by omega : 1 ≤ c + b)))]
      congr 1; funext j
      dsimp [g]
      have hexp : (X : PS) ^ (2 * b) * X ^ (j * (j - 1) / 2 + j * (c + b)) =
          X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) := by
        rw [← pow_add]; congr 1; ring
      calc X ^ (2 * b) * ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * (c + b)) * invPoch 1 j) *
            invPoch 1 b
          = (-1 : PS) ^ j * (X ^ (2 * b) * X ^ (j * (j - 1) / 2 + j * (c + b))) *
            invPoch 1 j * invPoch 1 b := by ring
        _ = (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) *
            invPoch 1 j * invPoch 1 b := by rw [hexp]
    have hB : seriesSum (fun j => seriesSum (fun b => g b j)) =
        seriesSum (fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * invPoch 1 j *
          invPochInf (j + 2)) := by
      congr 1; funext j
      rw [← eulerPos_eq_invPochInf (by omega : 1 ≤ j + 2), eulerPos,
        mul_seriesSum _ (vanishAbove_eulerPos (by omega : 1 ≤ j + 2))]
      congr 1; funext b
      dsimp [g]
      have hexp : (X : PS) ^ (j * (j - 1) / 2 + j * c + (j + 2) * b) =
          X ^ (j * (j - 1) / 2 + j * c) * X ^ (b * (j + 2)) := by
        rw [← pow_add]; congr 1; ring
      rw [hexp]; ring
    rw [hA, seriesSum_comm hg_swap1 hg_swap2, hB]
  have hv_j : VanishAbove (fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) *
      invPoch 1 j * invPochInf (j + 2)) := fun j m hmj => by
    dsimp only
    rw [show (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * invPoch 1 j * invPochInf (j + 2) =
      X ^ (j * (j - 1) / 2 + j * c) * ((-1 : PS) ^ j * invPoch 1 j * invPochInf (j + 2)) by ring,
      PowerSeries.coeff_X_pow_mul']
    have hle0 : j ≤ j * c := Nat.le_mul_of_pos_right j hc
    have hle : j ≤ j * (j - 1) / 2 + j * c := by omega
    rw [if_neg (by omega)]
  rw [hLHS1, hLHS2, mul_seriesSum _ hv_j]
  congr 1; funext j
  have hqp : pochInf 2 * invPochInf (j + 2) = qPoch 2 j := by
    calc pochInf 2 * invPochInf (j + 2)
        = pochInf 2 * (invPochInf 2 * qPoch 2 j) := by
          rw [invPochInf_mul_qPoch (by omega) j, Nat.add_comm 2 j]
      _ = (pochInf 2 * invPochInf 2) * qPoch 2 j := by ring
      _ = qPoch 2 j := by rw [pochInf_mul_invPochInf (by omega), one_mul]
  calc pochInf 2 * ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * invPoch 1 j *
        invPochInf (j + 2))
      = (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * (pochInf 2 * invPochInf (j + 2)) *
        invPoch 1 j := by ring
    _ = (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * c) * qPoch 2 j * invPoch 1 j := by rw [hqp]

lemma H_series_eq_formula3 (n : ℕ) :
    H_series n = invPochInf 2 * seriesSum fun k =>
      X ^ (k ^ 2 + (n + 2) * k + n) * invPoch 1 (n + k) * invPoch 1 k := by
  set c := n + 1
  have hc : 1 ≤ c := by omega
  have hL : H_series n = X ^ n * invPoch 1 n * S1_aux c := by
    unfold H_series S1_aux
    rw [mul_seriesSum _ (vanishAbove_S1_aux c)]
    congr 1; funext b
    rw [Nat.add_comm b n, invPoch_add 1 n b, Nat.add_comm 1 n]
    have hpow : (X : PS) ^ (2 * b + n) = X ^ n * X ^ (2 * b) := by
      rw [← pow_add, Nat.add_comm]
    rw [hpow]; ring
  have hR : invPochInf 2 * seriesSum (fun k =>
      X ^ (k ^ 2 + (n + 2) * k + n) * invPoch 1 (n + k) * invPoch 1 k) =
      X ^ n * invPoch 1 n * (invPochInf 2 * seriesSum (fun k =>
      X ^ (k ^ 2 + (c + 1) * k) * invPoch c k * invPoch 1 k)) := by
    have hv : VanishAbove (fun k => X ^ (k ^ 2 + (c + 1) * k) * invPoch c k * invPoch 1 k) :=
      fun k m hkm => by
        dsimp only
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
        have hle : k ≤ k ^ 2 + (c + 1) * k := by nlinarith
        rw [if_neg (by omega)]
    rw [← mul_assoc, mul_comm (X ^ n * invPoch 1 n) (invPochInf 2), mul_assoc (invPochInf 2),
      mul_seriesSum _ hv]
    congr 1; congr 1; funext k
    rw [invPoch_add 1 n k, Nat.add_comm 1 n]
    have hpow : (X : PS) ^ (k ^ 2 + (n + 2) * k + n) = X ^ n * X ^ (k ^ 2 + (c + 1) * k) := by
      rw [← pow_add]; congr 1; simp only [c]; ring
    rw [hpow]; ring
  rw [hL, hR]
  congr 1
  set S1 := S1_aux c
  set S2 := seriesSum (fun k => X ^ (k ^ 2 + (c + 1) * k) * invPoch c k * invPoch 1 k)
  have hv2 : VanishAbove (fun k => X ^ (k ^ 2 + (c + 1) * k) * invPoch c k * invPoch 1 k) :=
    fun k m hkm => by
      dsimp only
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ k ^ 2 + (c + 1) * k := by nlinarith
      rw [if_neg (by omega)]
  have htarget : pochInf 2 * (pochInf c * S1) = pochInf c * S2 := by
    rw [pochInf_mul_S1_aux hc]
    have hRHS1 : pochInf c * S2 =
        seriesSum (fun k => X ^ (k ^ 2 + (c + 1) * k) * pochInf (c + k) * invPoch 1 k) := by
      rw [mul_seriesSum _ hv2]
      congr 1; funext k
      calc pochInf c * (X ^ (k ^ 2 + (c + 1) * k) * invPoch c k * invPoch 1 k)
          = X ^ (k ^ 2 + (c + 1) * k) * (pochInf c * invPoch c k) * invPoch 1 k := by ring
        _ = X ^ (k ^ 2 + (c + 1) * k) * pochInf (c + k) * invPoch 1 k := by rw [pochInf_mul_invPoch hc]
    have hRHS2 : seriesSum (fun k => X ^ (k ^ 2 + (c + 1) * k) * pochInf (c + k) * invPoch 1 k) =
        seriesSum (fun m => (-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c) * qPoch 2 m *
          invPoch 1 m) := by
      let h : ℕ → ℕ → PS := fun k j =>
        (-1 : PS) ^ j * X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
          invPoch 1 j * invPoch 1 k
      have hh1 : ∀ k j d, d < k → (h k j).coeff d = 0 := fun k j d hdk => by
        dsimp [h]
        rw [show (-1 : PS) ^ j * X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
          invPoch 1 j * invPoch 1 k =
          X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
            ((-1 : PS) ^ j * invPoch 1 j * invPoch 1 k) by ring, PowerSeries.coeff_X_pow_mul']
        have hle0 : k ≤ (c + 1) * k := Nat.le_mul_of_pos_left k (by omega)
        have hle : k ≤ k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k) := by omega
        rw [if_neg (by omega)]
      have hh2 : ∀ k j d, d < j → (h k j).coeff d = 0 := fun k j d hdj => by
        dsimp [h]
        rw [show (-1 : PS) ^ j * X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
          invPoch 1 j * invPoch 1 k =
          X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
            ((-1 : PS) ^ j * invPoch 1 j * invPoch 1 k) by ring, PowerSeries.coeff_X_pow_mul']
        have hle0 : j ≤ j * (c + k) := Nat.le_mul_of_pos_right j (by omega)
        have hle : j ≤ k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k) := by omega
        rw [if_neg (by omega)]
      have hS2_expand : seriesSum (fun k => X ^ (k ^ 2 + (c + 1) * k) * pochInf (c + k) * invPoch 1 k) =
          seriesSum (fun k => seriesSum (fun j => h k j)) := by
        congr 1; funext k
        rw [← eulerAlt_eq_pochInf (by omega : 1 ≤ c + k), eulerAlt]
        rw [mul_seriesSum _ (vanishAbove_eulerAlt (by omega : 1 ≤ c + k)),
          seriesSum_mul _ (vanishAbove_mul_left _ (vanishAbove_eulerAlt (by omega : 1 ≤ c + k)))]
        congr 1; funext j
        dsimp [h]
        have hexp : (X : PS) ^ (k ^ 2 + (c + 1) * k) * X ^ (j * (j - 1) / 2 + j * (c + k)) =
            X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) := by
          rw [← pow_add]; ring_nf
        calc X ^ (k ^ 2 + (c + 1) * k) *
              ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * (c + k)) * invPoch 1 j) * invPoch 1 k
            = (-1 : PS) ^ j * (X ^ (k ^ 2 + (c + 1) * k) *
                X ^ (j * (j - 1) / 2 + j * (c + k))) * invPoch 1 j * invPoch 1 k := by ring
          _ = (-1 : PS) ^ j * X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
                invPoch 1 j * invPoch 1 k := by rw [hexp]
      rw [hS2_expand]
      ext d
      rw [coeff_seriesSum, coeff_seriesSum]
      have hLk : ∀ k ∈ Finset.range (d + 1),
          (seriesSum (fun j => h k j)).coeff d = ∑ j ∈ Finset.range (d + 1), (h k j).coeff d :=
        fun k _ => coeff_seriesSum _ d
      rw [Finset.sum_congr rfl hLk]
      have hdiag : (∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), (h k j).coeff d) =
          ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1), (h k (m - k)).coeff d := by
        rw [← Finset.sum_product']
        have hfilt : (∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1), (h p.1 p.2).coeff d) =
            ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d),
              (h p.1 p.2).coeff d := by
          symm
          apply Finset.sum_filter_of_ne
          intro ⟨k, j⟩ _ hne
          by_contra hkj
          apply hne
          dsimp [h]
          rw [show (-1 : PS) ^ j * X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
            invPoch 1 j * invPoch 1 k =
            X ^ (k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k)) *
              ((-1 : PS) ^ j * invPoch 1 j * invPoch 1 k) by ring, PowerSeries.coeff_X_pow_mul']
          have hle : k + j ≤ k ^ 2 + (c + 1) * k + j * (j - 1) / 2 + j * (c + k) := by
            have hk1 : k ≤ k ^ 2 + (c + 1) * k := by nlinarith
            have hj1 : j ≤ j * (c + k) := by nlinarith
            omega
          rw [if_neg (by omega)]
        rw [hfilt]
        have hrhs : (∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (m + 1), (h k (m - k)).coeff d) =
            ∑ q ∈ (Finset.range (d + 1)).sigma (fun m => Finset.range (m + 1)),
              (h q.2 (q.1 - q.2)).coeff d := by
          rw [Finset.sum_sigma']
        rw [hrhs]
        refine Finset.sum_bij'
          (fun p _ => ⟨p.1 + p.2, p.1⟩)
          (fun q _ => (q.2, q.1 - q.2))
          (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega)
          (fun q hq => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega)
          (fun p _ => by ext <;> simp)
          (fun q hq => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            ext
            · simp; omega
            · simp)
          (fun p _ => by simp)
      rw [hdiag]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← map_sum (PowerSeries.coeff (R := ℤ) d)]
      congr 1
      have hinner : ∑ k ∈ Finset.range (m + 1), h k (m - k) =
          (-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c) * qPoch 2 m * invPoch 1 m := by
        have hterm : ∀ k ∈ Finset.range (m + 1),
            h k (m - k) =
            ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c) * invPoch 1 m) *
              ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k) * qBinom m k) := by
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          dsimp [h]
          have hsign : (-1 : PS) ^ (m - k) = (-1 : PS) ^ m * (-1 : PS) ^ k := by
            have h1 : (-1 : PS) ^ (m - k) * (-1 : PS) ^ k = (-1 : PS) ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hkm]
            calc (-1 : PS) ^ (m - k)
                = (-1 : PS) ^ (m - k) * ((-1 : PS) ^ k * (-1 : PS) ^ k) := by
                  rw [← pow_add, ← two_mul, pow_mul]; norm_num
              _ = ((-1 : PS) ^ (m - k) * (-1 : PS) ^ k) * (-1 : PS) ^ k := by ring
              _ = (-1 : PS) ^ m * (-1 : PS) ^ k := by rw [h1]
          have hexp : k ^ 2 + (c + 1) * k + (m - k) * (m - k - 1) / 2 + (m - k) * (c + k) =
              (m * (m - 1) / 2 + m * c) + (k * (k - 1) / 2 + 2 * k) := by
            have ht := tri_sum_identity m k hkm
            have hmc : m * c = k * c + (m - k) * c := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hkm]
            linarith
          have hqb := qBinom_eq_qPoch_mul_invPoch hkm
          calc (-1 : PS) ^ (m - k) * X ^ (k ^ 2 + (c + 1) * k + (m - k) * (m - k - 1) / 2 +
                (m - k) * (c + k)) * invPoch 1 (m - k) * invPoch 1 k
              = ((-1 : PS) ^ m * (-1 : PS) ^ k) *
                  (X ^ (m * (m - 1) / 2 + m * c) * X ^ (k * (k - 1) / 2 + 2 * k)) *
                  (invPoch 1 k * invPoch 1 (m - k)) := by
                rw [hsign, hexp, pow_add]; ring
            _ = ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c)) *
                  ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k)) *
                  (invPoch 1 k * invPoch 1 (m - k)) := by ring
            _ = ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c) * invPoch 1 m) *
                  ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k) *
                    (qPoch 1 m * invPoch 1 k * invPoch 1 (m - k))) := by
                calc ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c)) *
                      ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k)) *
                      (invPoch 1 k * invPoch 1 (m - k))
                    = ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c)) *
                        ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k)) *
                        ((invPoch 1 m * qPoch 1 m) * invPoch 1 k * invPoch 1 (m - k)) := by
                      rw [mul_comm (invPoch 1 m), qPoch_mul_invPoch (by omega), one_mul]
                  _ = _ := by ring
            _ = ((-1 : PS) ^ m * X ^ (m * (m - 1) / 2 + m * c) * invPoch 1 m) *
                  ((-1 : PS) ^ k * X ^ (k * (k - 1) / 2 + 2 * k) * qBinom m k) := by rw [← hqb]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← qBinom_thm_X_sq m]
        ring
      rw [hinner]
    rw [hRHS1, hRHS2]
  calc S1 = (invPochInf c * pochInf c) * S1 := by
        rw [mul_comm (invPochInf c), pochInf_mul_invPochInf hc, one_mul]
    _ = invPochInf c * (invPochInf 2 * (pochInf 2 * (pochInf c * S1))) := by
        rw [← mul_assoc (invPochInf 2), mul_comm (invPochInf 2) (pochInf 2),
          pochInf_mul_invPochInf (by omega : 1 ≤ 2), one_mul]
        ring
    _ = invPochInf c * (invPochInf 2 * (pochInf c * S2)) := by rw [htarget]
    _ = invPochInf 2 * ((invPochInf c * pochInf c) * S2) := by ring
    _ = invPochInf 2 * S2 := by
        rw [mul_comm (invPochInf c), pochInf_mul_invPochInf hc, one_mul]

noncomputable def M_series (m : ℕ) : PS :=
  (1 - X) * X ^ m * invPoch 1 m +
    seriesSum fun k => if k = 0 then 0 else
      X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k * invPoch 2 (k + m - 1)

lemma vanishAbove_M_sum (m : ℕ) :
    VanishAbove (fun k => if k = 0 then 0 else
      X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k * invPoch 2 (k + m - 1)) := by
  intro k d hdk
  dsimp only
  split_ifs
  · simp
  · rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ k * (k + m) + 2 * k + m := by nlinarith
    rw [if_neg (by omega)]

lemma H_series_eq_invPochInf_mul_M (m : ℕ) :
    H_series m = invPochInf 1 * M_series m := by
  rw [H_series_eq_formula3]
  have hv : VanishAbove (fun k =>
      X ^ (k ^ 2 + (m + 2) * k + m) * invPoch 1 (m + k) * invPoch 1 k) := fun k d hdk => by
    dsimp only
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ k ^ 2 + (m + 2) * k + m := by nlinarith
    rw [if_neg (by omega)]
  rw [seriesSum_succ hv]
  have h0 : (X ^ (0 ^ 2 + (m + 2) * 0 + m) * invPoch 1 (m + 0) * invPoch 1 0 : PS) =
      X ^ m * invPoch 1 m := by simp
  rw [h0, mul_add, ← one_sub_mul_invPochInf (a := 1) (by omega), pow_one]
  unfold M_series
  rw [mul_add]
  congr 1
  · ring
  · rw [mul_seriesSum _ (vanishAbove_shift hv),
      mul_seriesSum _ (vanishAbove_M_sum m),
      seriesSum_shift_eq (vanishAbove_mul_left _ (vanishAbove_M_sum m)) (by simp)]
    congr 1; funext k
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hsub : k + 1 + m - 1 = k + m := by omega
    rw [hsub]
    have hpow : (k + 1) ^ 2 + (m + 2) * (k + 1) + m = (k + 1) * (k + 1 + m) + 2 * (k + 1) + m := by
      ring
    have hinv : (1 - X) * invPoch 1 (m + (k + 1)) = invPoch 2 (k + m) := by
      rw [show m + (k + 1) = 1 + (k + m) by omega, invPoch_add 1 1 (k + m)]
      simp only [invPoch, Finset.range_one, Finset.prod_singleton, add_zero]
      calc (1 - X) * (invOneSub 1 * invPoch 2 (k + m))
          = ((1 - X ^ 1) * invOneSub 1) * invPoch 2 (k + m) := by rw [pow_one]; ring
        _ = invPoch 2 (k + m) := by rw [one_sub_X_pow_mul_invOneSub (by omega), one_mul]
    calc (1 - X) * invPochInf 1 *
          (X ^ ((k + 1) ^ 2 + (m + 2) * (k + 1) + m) * invPoch 1 (m + (k + 1)) * invPoch 1 (k + 1))
        = invPochInf 1 * (X ^ ((k + 1) * (k + 1 + m) + 2 * (k + 1) + m) * invPoch 1 (k + 1) *
            ((1 - X) * invPoch 1 (m + (k + 1)))) := by rw [hpow]; ring
      _ = invPochInf 1 * (X ^ ((k + 1) * (k + 1 + m) + 2 * (k + 1) + m) * invPoch 1 (k + 1) *
            invPoch 2 (k + m)) := by rw [hinv]

lemma pochInf_mul_M_series (m : ℕ) :
    pochInf 1 * M_series m =
    seriesSum fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) *
      (1 - X ^ (j + 1)) := by
  have h1 : pochInf 1 * M_series m =
      (1 - X) * X ^ m * (pochInf 2 * (pochInf (m + 1) * S1_aux (m + 1))) := by
    have hH : H_series m = X ^ m * invPoch 1 m * S1_aux (m + 1) := by
      unfold H_series S1_aux
      rw [mul_seriesSum _ (vanishAbove_S1_aux (m + 1))]
      congr 1; funext b
      rw [Nat.add_comm b m, invPoch_add 1 m b, Nat.add_comm 1 m]
      have hpow : (X : PS) ^ (2 * b + m) = X ^ m * X ^ (2 * b) := by
        rw [← pow_add, Nat.add_comm]
      rw [hpow]; ring
    have hp1 : pochInf 1 * M_series m = pochInf 1 * (pochInf 1 * H_series m) := by
      rw [H_series_eq_invPochInf_mul_M m]
      calc pochInf 1 * M_series m
          = pochInf 1 * ((pochInf 1 * invPochInf 1) * M_series m) := by
            rw [pochInf_mul_invPochInf (by omega : 1 ≤ 1), one_mul]
        _ = pochInf 1 * (pochInf 1 * (invPochInf 1 * M_series m)) := by ring
    rw [hp1, hH]
    have hpc : pochInf 1 * invPoch 1 m = pochInf (m + 1) := by
      rw [pochInf_mul_invPoch (by omega : 1 ≤ 1) m, Nat.add_comm 1 m]
    have hp12 : pochInf 1 = (1 - X) * pochInf 2 := by
      rw [pochInf_eq_one_sub_mul (a := 1), pow_one]
    calc pochInf 1 * (pochInf 1 * (X ^ m * invPoch 1 m * S1_aux (m + 1)))
        = pochInf 1 * (X ^ m * (pochInf 1 * invPoch 1 m) * S1_aux (m + 1)) := by ring
      _ = ((1 - X) * pochInf 2) * (X ^ m * pochInf (m + 1) * S1_aux (m + 1)) := by
          rw [hpc, hp12]
      _ = (1 - X) * X ^ m * (pochInf 2 * (pochInf (m + 1) * S1_aux (m + 1))) := by ring
  rw [h1, pochInf_mul_S1_aux (by omega : 1 ≤ m + 1)]
  have hv_j : VanishAbove (fun j => (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * (m + 1)) *
      qPoch 2 j * invPoch 1 j) := fun j d hdj => by
    dsimp only
    rw [show (-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * (m + 1)) * qPoch 2 j * invPoch 1 j =
      X ^ (j * (j - 1) / 2 + j * (m + 1)) * ((-1 : PS) ^ j * qPoch 2 j * invPoch 1 j) by ring,
      PowerSeries.coeff_X_pow_mul']
    have hle0 : j ≤ j * (m + 1) := Nat.le_mul_of_pos_right j (by omega)
    have hle : j ≤ j * (j - 1) / 2 + j * (m + 1) := by omega
    rw [if_neg (by omega)]
  rw [mul_seriesSum _ hv_j]
  congr 1; funext j
  have hqp : (1 - X) * qPoch 2 j * invPoch 1 j = 1 - X ^ (j + 1) := by
    calc (1 - X) * qPoch 2 j * invPoch 1 j
        = qPoch 1 (j + 1) * invPoch 1 j := by
          rw [qPoch_succ' 1 j, pow_one]
      _ = (qPoch 1 j * (1 - X ^ (1 + j))) * invPoch 1 j := by rw [qPoch_succ]
      _ = (qPoch 1 j * invPoch 1 j) * (1 - X ^ (j + 1)) := by rw [Nat.add_comm 1 j]; ring
      _ = 1 - X ^ (j + 1) := by rw [qPoch_mul_invPoch (by omega), one_mul]
  have hexp : (X : PS) ^ m * X ^ (j * (j - 1) / 2 + j * (m + 1)) =
      X ^ (j * (j - 1) / 2 + (j + 1) * m + j) := by
    rw [← pow_add]; congr 1; ring
  rw [show (1 - X) * X ^ m *
        ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + j * (m + 1)) * qPoch 2 j * invPoch 1 j) =
      (-1 : PS) ^ j * (X ^ m * X ^ (j * (j - 1) / 2 + j * (m + 1))) *
        ((1 - X) * qPoch 2 j * invPoch 1 j) by ring]
  rw [hexp, hqp]

/-! ### Part 5: Ji-Zang algebraic decompositions (m >= 3 and m = 2) -/

noncomputable def sumFrom (k0 : ℕ) (f : ℕ → PS) : PS :=
  seriesSum fun k => f (k + k0)

lemma sumFrom_congr {k0 : ℕ} {f g : ℕ → PS} (h : ∀ k, k0 ≤ k → f k = g k) :
    sumFrom k0 f = sumFrom k0 g := by
  unfold sumFrom
  congr 1; funext k
  exact h (k + k0) (by omega)

lemma sumFrom_succ (k0 : ℕ) {f : ℕ → PS} (hf : VanishAbove (fun k => f (k + k0))) :
    sumFrom k0 f = f k0 + sumFrom (k0 + 1) f := by
  unfold sumFrom
  rw [seriesSum_succ hf, zero_add]
  congr 1; congr 1; funext k; rw [show k + 1 + k0 = k + (k0 + 1) by omega]

lemma sumFrom_add (k0 : ℕ) (f g : ℕ → PS) :
    sumFrom k0 f + sumFrom k0 g = sumFrom k0 (fun k => f k + g k) := by
  unfold sumFrom
  exact (seriesSum_add _ _).symm

lemma sumFrom_sub (k0 : ℕ) (f g : ℕ → PS) :
    sumFrom k0 f - sumFrom k0 g = sumFrom k0 (fun k => f k - g k) := by
  unfold sumFrom
  exact (seriesSum_sub _ _).symm

lemma mul_sumFrom (P : PS) (k0 : ℕ) {f : ℕ → PS} (hf : VanishAbove (fun k => f (k + k0))) :
    P * sumFrom k0 f = sumFrom k0 (fun k => P * f k) := by
  unfold sumFrom
  exact mul_seriesSum P hf

lemma sumFrom_nonneg (k0 : ℕ) (f : ℕ → PS) (hf : ∀ k, k0 ≤ k → ∀ n, 0 ≤ (f k).coeff n)
    (n : ℕ) : 0 ≤ (sumFrom k0 f).coeff n :=
  seriesSum_nonneg (fun k => f (k + k0)) (fun k m => hf (k + k0) (by omega) m) n

lemma vanishAbove_shift_of_exp {e : ℕ → ℕ} (k0 : ℕ) (he : ∀ k, k0 ≤ k → k - k0 ≤ e k)
    (g : ℕ → PS) :
    VanishAbove (fun k => X ^ (e (k + k0)) * g (k + k0)) := by
  intro k n hnk
  dsimp only
  rw [PowerSeries.coeff_X_pow_mul']
  have h1 := he (k + k0) (by omega)
  rw [if_neg (by omega)]

lemma invOneSub_eq_one_add {a : ℕ} (ha : 1 ≤ a) :
    invOneSub a = 1 + X ^ a * invOneSub a := by
  calc invOneSub a
      = invOneSub a * (1 - X ^ a) + X ^ a * invOneSub a := by ring
    _ = 1 + X ^ a * invOneSub a := by rw [invOneSub_mul_one_sub_X_pow ha]

lemma invOneSub_6_3 {k : ℕ} (hk : 1 ≤ k) :
    invOneSub k = 1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k := by
  have h : (1 - X ^ k) * (1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k) = 1 := by
    calc (1 - X ^ k) * (1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k)
        = (1 - X ^ k) + (X ^ k * (1 - X) + X ^ (k + 1)) * ((1 - X ^ k) * invOneSub k) := by ring
      _ = (1 - X ^ k) + (X ^ k * (1 - X) + X ^ (k + 1)) * 1 := by
          rw [one_sub_X_pow_mul_invOneSub hk]
      _ = 1 := by rw [pow_succ]; ring
  calc invOneSub k
      = invOneSub k * 1 := (mul_one _).symm
    _ = invOneSub k * ((1 - X ^ k) *
          (1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k)) := by rw [h]
    _ = (invOneSub k * (1 - X ^ k)) *
          (1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k) := by ring
    _ = 1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k := by
        rw [invOneSub_mul_one_sub_X_pow hk, one_mul]

lemma invOneSub_6_8 {r : ℕ} (hr : 1 ≤ r) :
    invOneSub r = 1 + X ^ r * (1 - X) + X ^ (r + 1) * invOneSub r +
      X ^ (2 * r) * (1 - X) + X ^ (3 * r) * (1 - X) * invOneSub r := by
  have h : (1 - X ^ r) * (1 + X ^ r * (1 - X) + X ^ (r + 1) * invOneSub r +
      X ^ (2 * r) * (1 - X) + X ^ (3 * r) * (1 - X) * invOneSub r) = 1 := by
    calc (1 - X ^ r) * (1 + X ^ r * (1 - X) + X ^ (r + 1) * invOneSub r +
          X ^ (2 * r) * (1 - X) + X ^ (3 * r) * (1 - X) * invOneSub r)
        = (1 - X ^ r) * (1 + X ^ r * (1 - X) + X ^ (2 * r) * (1 - X)) +
            (X ^ (r + 1) + X ^ (3 * r) * (1 - X)) * ((1 - X ^ r) * invOneSub r) := by ring
      _ = (1 - X ^ r) * (1 + X ^ r * (1 - X) + X ^ (2 * r) * (1 - X)) +
            (X ^ (r + 1) + X ^ (3 * r) * (1 - X)) * 1 := by
          rw [one_sub_X_pow_mul_invOneSub hr]
      _ = 1 := by
          rw [pow_succ, show X ^ (2 * r) = X ^ r * X ^ r by rw [← pow_add, two_mul],
            show X ^ (3 * r) = X ^ r * X ^ r * X ^ r by rw [← pow_add, ← pow_add]; congr 1; omega]
          ring
  calc invOneSub r
      = invOneSub r * 1 := (mul_one _).symm
    _ = invOneSub r * ((1 - X ^ r) * (1 + X ^ r * (1 - X) + X ^ (r + 1) * invOneSub r +
          X ^ (2 * r) * (1 - X) + X ^ (3 * r) * (1 - X) * invOneSub r)) :=
          congrArg (invOneSub r * ·) h.symm
    _ = (invOneSub r * (1 - X ^ r)) * (1 + X ^ r * (1 - X) + X ^ (r + 1) * invOneSub r +
          X ^ (2 * r) * (1 - X) + X ^ (3 * r) * (1 - X) * invOneSub r) := by ring
    _ = _ := by rw [invOneSub_mul_one_sub_X_pow hr, one_mul]

lemma one_sub_mul_invPoch_left {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    (1 - X ^ a) * invPoch a (m + 1) = invPoch (a + 1) m := by
  rw [invPoch_succ']
  calc (1 - X ^ a) * (invOneSub a * invPoch (a + 1) m)
      = ((1 - X ^ a) * invOneSub a) * invPoch (a + 1) m := by ring
    _ = invPoch (a + 1) m := by rw [one_sub_X_pow_mul_invOneSub ha, one_mul]

lemma one_sub_mul_invPoch_right {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    (1 - X ^ (a + m)) * invPoch a (m + 1) = invPoch a m := by
  rw [invPoch_succ]
  calc (1 - X ^ (a + m)) * (invPoch a m * invOneSub (a + m))
      = invPoch a m * ((1 - X ^ (a + m)) * invOneSub (a + m)) := by ring
    _ = invPoch a m := by rw [one_sub_X_pow_mul_invOneSub (by omega), mul_one]

lemma invPoch_2_succ_eq_invPoch_1 (k : ℕ) :
    (1 - X) * invPoch 1 (k + 1) = invPoch 2 k := by
  have h := one_sub_mul_invPoch_left (a := 1) (by omega) k
  simpa only [pow_one] using h

lemma invPoch_decomp {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    invPoch a r = 1 + ∑ j ∈ Finset.range r, X ^ (a + j) * invPoch (a + j) (r - j) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [invPoch_succ', invOneSub_eq_one_add ha, add_mul, one_mul, mul_assoc, ← invPoch_succ']
    conv_lhs => arg 1; rw [ih (by omega)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero]
    have hterm : ∑ x ∈ Finset.range r,
        X ^ (a + (x + 1)) * invPoch (a + (x + 1)) (r + 1 - (x + 1)) =
        ∑ j ∈ Finset.range r, X ^ (a + 1 + j) * invPoch (a + 1 + j) (r - j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1' : a + (x + 1) = a + 1 + x := by omega
      have h2' : r + 1 - (x + 1) = r - x := by omega
      rw [h1', h2']
    rw [hterm]
    ring

lemma jizang_lemma_6_1 {m : ℕ} (hm : 1 ≤ m) :
    sumFrom 1 (fun k => X ^ (k * (k + m - 1) + 2 * k + m - 1) * invPoch 1 k *
      invPoch 2 (k + m - 2)) =
    X ^ (2 * m + 2) * invPoch 2 (m - 1) +
    X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + k + m - 1) * invPoch 1 (k - 1) *
      invPoch 2 (k + m - 2)) +
    sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 4)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
      invPoch 2 (k + m - 2)) +
    sumFrom 3 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 3) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 3)) +
    sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) := by
  -- Step (6.2)-(6.4): split 1 / (1 - X^k) via invOneSub_6_3
  have hvA : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m - 1) + 2 * (j + 1) + m - 1) * invPoch 1 (j + 1) *
        invPoch 2 (j + 1 + m - 2)) := by
    intro k n hnk; dsimp only
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m - 1) + 2 * (k + 1) + m - 1 := by omega
    rw [if_neg (by omega)]
  have hstep1 : sumFrom 1 (fun k => X ^ (k * (k + m - 1) + 2 * k + m - 1) * invPoch 1 k *
      invPoch 2 (k + m - 2)) =
      sumFrom 1 (fun k => X ^ (k * (k + m) + k + m - 1) * invPoch 1 (k - 1) *
        invPoch 2 (k + m - 2)) +
      sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 2)) +
      sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
        invPoch 2 (k + m - 2)) := by
    rw [sumFrom_add, sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hk1 : k ≥ 1 := hk
    have hexp1 : k * (k + m - 1) + 2 * k + m - 1 = k * (k + m) + k + m - 1 := by
      zify [hk1, hm, show 1 ≤ k + m from by omega,
        show 1 ≤ k * (k + m - 1) + 2 * k + m from by omega,
        show 1 ≤ k * (k + m) + k + m from by omega]
      ring
    conv_lhs =>
      rw [hexp1, show invPoch 1 k = invPoch 1 (k - 1) * invOneSub k by
        have h := invPoch_succ 1 (k - 1)
        rw [show k - 1 + 1 = k by omega, show 1 + (k - 1) = k by omega] at h
        exact h]
      rw [invOneSub_6_3 hk1]
    have hexp2 : (X : PS) ^ (k * (k + m) + k + m - 1) * X ^ k = X ^ (k * (k + m) + 2 * k + m - 1) := by
      rw [← pow_add]; congr 1
      zify [hk1, hm, show 1 ≤ k * (k + m) + k + m from by omega,
        show 1 ≤ k * (k + m) + 2 * k + m from by omega]
      ring
    have hexp3 : (X : PS) ^ (k * (k + m) + k + m - 1) * X ^ (k + 1) = X ^ (k * (k + m) + 2 * k + m) := by
      rw [← pow_add]; congr 1
      zify [hk1, hm, show 1 ≤ k * (k + m) + k + m from by omega]
      ring
    have hp1k : invPoch 1 (k - 1) * invOneSub k = invPoch 1 k := by
      have h := invPoch_succ 1 (k - 1)
      rw [show 1 + (k - 1) = k by omega, show k - 1 + 1 = k by omega] at h
      exact h.symm
    have hp2 : invPoch 1 (k - 1) * (1 - X) * invOneSub k = invPoch 2 (k - 1) := by
      rw [show invPoch 1 (k - 1) * (1 - X) * invOneSub k =
        (1 - X) * (invPoch 1 (k - 1) * invOneSub k) by ring, hp1k, show k = (k - 1) + 1 by omega]
      exact invPoch_2_succ_eq_invPoch_1 (k - 1)
    calc X ^ (k * (k + m) + k + m - 1) * (invPoch 1 (k - 1) *
            (1 + X ^ k * (1 - X) * invOneSub k + X ^ (k + 1) * invOneSub k)) *
            invPoch 2 (k + m - 2)
        = X ^ (k * (k + m) + k + m - 1) * invPoch 1 (k - 1) * invPoch 2 (k + m - 2) +
          (X ^ (k * (k + m) + k + m - 1) * X ^ k) *
            (invPoch 1 (k - 1) * (1 - X) * invOneSub k) * invPoch 2 (k + m - 2) +
          (X ^ (k * (k + m) + k + m - 1) * X ^ (k + 1)) *
            (invPoch 1 (k - 1) * invOneSub k) * invPoch 2 (k + m - 2) := by ring
      _ = _ := by rw [hexp2, hexp3, hp2, hp1k]
  -- Step (6.5): split the middle sum sumFrom 1 (2k+m-1)
  have hvMid1 : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m) + 2 * (j + 1) + m - 1) * invPoch 2 (j + 1 - 1) *
        invPoch 2 (j + 1 + m - 2)) := by
    intro k n hnk; dsimp only
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m) + 2 * (k + 1) + m - 1 := by omega
    rw [if_neg (by omega)]
  have hvMid2 : VanishAbove (fun j =>
      X ^ ((j + 2) * (j + 2 + m) + 2 * (j + 2) + m - 1) * invPoch 2 (j + 2 - 1) *
        invPoch 2 (j + 2 + m - 3)) := by
    intro k n hnk; dsimp only
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 2) * (k + 2 + m) + 2 * (k + 2) + m - 1 := by omega
    rw [if_neg (by omega)]
  have hmid : sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) =
      X ^ (2 * m + 2) * invPoch 2 (m - 1) +
      X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) +
      sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 2)) +
      sumFrom 3 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 3) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 3)) +
      sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 4)) := by
    rw [sumFrom_succ 1 hvMid1]
    have hk1 : X ^ (1 * (1 + m) + 2 * 1 + m - 1) * invPoch 2 (1 - 1) *
        invPoch 2 (1 + m - 2) = X ^ (2 * m + 2) * invPoch 2 (m - 1) := by
      rw [show 1 * (1 + m) + 2 * 1 + m - 1 = 2 * m + 2 by omega, show (1 : ℕ) - 1 = 0 by rfl,
        invPoch_zero, mul_one, show 1 + m - 2 = m - 1 by omega]
    rw [hk1]
    have hsplit1 : sumFrom 2 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 2)) =
        sumFrom 2 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
          invPoch 2 (k + m - 3)) +
        sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) *
          invPoch 2 (k + m - 2)) := by
      rw [sumFrom_add]
      apply sumFrom_congr
      intro k hk
      have hkm : 1 ≤ k + m - 2 := by omega
      have hsub : k + m - 2 = (k + m - 3) + 1 := by omega
      conv_lhs =>
        rw [hsub, invPoch_succ 2 (k + m - 3),
          show 2 + (k + m - 3) = k + m - 1 by omega,
          invOneSub_eq_one_add (by omega : 1 ≤ k + m - 1)]
      have hexp : (X : PS) ^ (k * (k + m) + 2 * k + m - 1) * X ^ (k + m - 1) =
          X ^ (k * (k + m) + 3 * k + 2 * m - 2) := by
        rw [← pow_add]; congr 1
        zify [hk, hm, show 1 ≤ k + m from by omega,
          show 1 ≤ k * (k + m) + 2 * k + m from by omega,
          show 2 ≤ k * (k + m) + 3 * k + 2 * m from by omega]
        ring
      have hback : invPoch 2 (k + m - 3) * (1 + X ^ (k + m - 1) * invOneSub (k + m - 1)) =
          invPoch 2 (k + m - 3) + X ^ (k + m - 1) * invPoch 2 (k + m - 2) := by
        have h := invPoch_succ 2 (k + m - 3)
        rw [show k + m - 3 + 1 = k + m - 2 by omega, show 2 + (k + m - 3) = k + m - 1 by omega] at h
        calc invPoch 2 (k + m - 3) * (1 + X ^ (k + m - 1) * invOneSub (k + m - 1))
            = invPoch 2 (k + m - 3) + X ^ (k + m - 1) * (invPoch 2 (k + m - 3) * invOneSub (k + m - 1)) := by ring
          _ = invPoch 2 (k + m - 3) + X ^ (k + m - 1) * invPoch 2 (k + m - 2) := by rw [← h]
      conv_lhs => rw [hback, mul_add]
      congr 1
      calc X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
            (X ^ (k + m - 1) * invPoch 2 (k + m - 2))
          = (X ^ (k * (k + m) + 2 * k + m - 1) * X ^ (k + m - 1)) * invPoch 2 (k - 1) *
              invPoch 2 (k + m - 2) := by ring
        _ = _ := by rw [hexp]
    rw [hsplit1, sumFrom_succ 2 hvMid2]
    have hk2 : X ^ (2 * (2 + m) + 2 * 2 + m - 1) * invPoch 2 (2 - 1) *
        invPoch 2 (2 + m - 3) = X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) := by
      simp only [show 2 * (2 + m) + 2 * 2 + m - 1 = 3 * m + 7 by omega,
        show 2 - 1 = 1 by rfl, show 2 + m - 3 = m - 1 by omega,
        invPoch, Finset.range_one, Finset.prod_singleton, add_zero]
    rw [hk2]
    have hsplit2 : sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 3)) =
        sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
          invPoch 2 (k + m - 4)) +
        sumFrom 3 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 3) * invPoch 2 (k - 1) *
          invPoch 2 (k + m - 3)) := by
      rw [sumFrom_add]
      apply sumFrom_congr
      intro k hk
      have hsub : k + m - 3 = (k + m - 4) + 1 := by omega
      conv_lhs =>
        rw [hsub, invPoch_succ 2 (k + m - 4),
          show 2 + (k + m - 4) = k + m - 2 by omega,
          invOneSub_eq_one_add (by omega : 1 ≤ k + m - 2)]
      have hexp : (X : PS) ^ (k * (k + m) + 2 * k + m - 1) * X ^ (k + m - 2) =
          X ^ (k * (k + m) + 3 * k + 2 * m - 3) := by
        rw [← pow_add]; congr 1
        zify [hk, hm, show 2 ≤ k + m from by omega,
          show 1 ≤ k * (k + m) + 2 * k + m from by omega,
          show 3 ≤ k * (k + m) + 3 * k + 2 * m from by omega]
        ring
      have hback : invPoch 2 (k + m - 4) * (1 + X ^ (k + m - 2) * invOneSub (k + m - 2)) =
          invPoch 2 (k + m - 4) + X ^ (k + m - 2) * invPoch 2 (k + m - 3) := by
        have h := invPoch_succ 2 (k + m - 4)
        rw [show k + m - 4 + 1 = k + m - 3 by omega, show 2 + (k + m - 4) = k + m - 2 by omega] at h
        calc invPoch 2 (k + m - 4) * (1 + X ^ (k + m - 2) * invOneSub (k + m - 2))
            = invPoch 2 (k + m - 4) + X ^ (k + m - 2) * (invPoch 2 (k + m - 4) * invOneSub (k + m - 2)) := by ring
          _ = invPoch 2 (k + m - 4) + X ^ (k + m - 2) * invPoch 2 (k + m - 3) := by rw [← h]
      conv_lhs => rw [hback, mul_add]
      congr 1
      calc X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
            (X ^ (k + m - 2) * invPoch 2 (k + m - 3))
          = (X ^ (k * (k + m) + 2 * k + m - 1) * X ^ (k + m - 2)) * invPoch 2 (k - 1) *
              invPoch 2 (k + m - 3) := by ring
        _ = _ := by rw [hexp]
    rw [hsplit2]
    ring
  rw [hstep1, hmid]
  ring

lemma jizang_lemma_6_2 {m : ℕ} (hm : 1 ≤ m) :
    sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
      invPoch 2 (k + m - 1)) =
    sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
      invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m + 1) * invPoch 1 k *
      invPoch 2 (k + m - 1)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 4 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 1)) := by
  rw [sumFrom_add, sumFrom_add, sumFrom_add, sumFrom_add]
  apply sumFrom_congr
  intro k hk
  have hsub : k + m - 1 = (k + m - 2) + 1 := by omega
  conv_lhs =>
    rw [show invPoch 2 (k + m - 1) = invPoch 2 (k + m - 2) * invOneSub (k + m) by
      rw [hsub, invPoch_succ 2 (k + m - 2), show 2 + (k + m - 2) = k + m by omega]]
    rw [invOneSub_6_8 (by omega : 1 ≤ k + m)]
  have hp2 : (1 - X) * invPoch 1 k = invPoch 2 (k - 1) := by
    rw [show k = (k - 1) + 1 by omega]
    exact invPoch_2_succ_eq_invPoch_1 (k - 1)
  have hkm1 : invPoch 2 (k + m - 2) * invOneSub (k + m) = invPoch 2 (k + m - 1) := by
    rw [hsub, invPoch_succ 2 (k + m - 2), show 2 + (k + m - 2) = k + m by omega]
  have he1 : (X : PS) ^ (k * (k + m) + 2 * k + m) * X ^ (k + m) =
      X ^ (k * (k + m) + 3 * k + 2 * m) := by
    rw [← pow_add]; congr 1; ring
  have he2 : (X : PS) ^ (k * (k + m) + 2 * k + m) * X ^ (k + m + 1) =
      X ^ (k * (k + m) + 3 * k + 2 * m + 1) := by
    rw [← pow_add]; congr 1; ring
  have he3 : (X : PS) ^ (k * (k + m) + 2 * k + m) * X ^ (2 * (k + m)) =
      X ^ (k * (k + m) + 4 * k + 3 * m) := by
    rw [← pow_add]; congr 1; ring
  have he4 : (X : PS) ^ (k * (k + m) + 2 * k + m) * X ^ (3 * (k + m)) =
      X ^ (k * (k + m) + 5 * k + 4 * m) := by
    rw [← pow_add]; congr 1; ring
  calc X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
        (invPoch 2 (k + m - 2) * (1 + X ^ (k + m) * (1 - X) + X ^ (k + m + 1) * invOneSub (k + m) +
          X ^ (2 * (k + m)) * (1 - X) + X ^ (3 * (k + m)) * (1 - X) * invOneSub (k + m)))
      = X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k * invPoch 2 (k + m - 2) +
        (X ^ (k * (k + m) + 2 * k + m) * X ^ (k + m)) * ((1 - X) * invPoch 1 k) *
          invPoch 2 (k + m - 2) +
        (X ^ (k * (k + m) + 2 * k + m) * X ^ (k + m + 1)) * invPoch 1 k *
          (invPoch 2 (k + m - 2) * invOneSub (k + m)) +
        (X ^ (k * (k + m) + 2 * k + m) * X ^ (2 * (k + m))) * ((1 - X) * invPoch 1 k) *
          invPoch 2 (k + m - 2) +
        (X ^ (k * (k + m) + 2 * k + m) * X ^ (3 * (k + m))) * ((1 - X) * invPoch 1 k) *
          (invPoch 2 (k + m - 2) * invOneSub (k + m)) := by ring
    _ = _ := by rw [hp2, hkm1, he1, he2, he3, he4]

lemma jizang_thm_6_3 {m : ℕ} (hm : 1 ≤ m) :
    M_series (m - 1) - M_series m =
    (1 - X) * X ^ (m - 1) * invPoch 1 (m - 1) -
    X ^ m * invPoch 2 (m - 1) +
    X ^ (2 * m + 1) * invPoch 2 (m - 1) +
    X ^ (2 * m + 2) * invPoch 2 (m - 1) -
    X ^ (3 * m + 4) * invPoch 2 (m - 1) +
    X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
    X ^ (5 * m + 6) * invPoch 2 m +
    sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 4)) +
    sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + m - 2)) -
    sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) +
    sumFrom 2 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
      invPoch 2 k * invPoch 2 (k + m - 1)) := by
  have hMdiff : M_series (m - 1) - M_series m =
      (1 - X) * X ^ (m - 1) * invPoch 1 (m - 1) - X ^ m * invPoch 2 (m - 1) +
      sumFrom 1 (fun k => X ^ (k * (k + m - 1) + 2 * k + m - 1) * invPoch 1 k *
        invPoch 2 (k + m - 2)) -
      sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
        invPoch 2 (k + m - 1)) := by
    unfold M_series
    have hm1 : (1 - X) * X ^ m * invPoch 1 m = X ^ m * invPoch 2 (m - 1) := by
      rw [show m = (m - 1) + 1 by omega]
      calc (1 - X) * X ^ (m - 1 + 1) * invPoch 1 (m - 1 + 1)
          = X ^ (m - 1 + 1) * ((1 - X) * invPoch 1 (m - 1 + 1)) := by ring
        _ = X ^ (m - 1 + 1) * invPoch 2 (m - 1) := by rw [invPoch_2_succ_eq_invPoch_1 (m - 1)]
    have hsA : (seriesSum fun k => if k = 0 then 0 else
        X ^ (k * (k + (m - 1)) + 2 * k + (m - 1)) * invPoch 1 k * invPoch 2 (k + (m - 1) - 1)) =
        sumFrom 1 (fun k => X ^ (k * (k + m - 1) + 2 * k + m - 1) * invPoch 1 k *
          invPoch 2 (k + m - 2)) := by
      rw [seriesSum_shift_eq (vanishAbove_M_sum (m - 1)) (by simp)]
      unfold sumFrom
      refine congrArg seriesSum (funext fun k => ?_)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h1 : (k + 1) * (k + 1 + (m - 1)) + 2 * (k + 1) + (m - 1) =
          (k + 1) * (k + 1 + m - 1) + 2 * (k + 1) + m - 1 := by
        zify [hm, show 1 ≤ k + 1 + m by omega,
          show 1 ≤ (k + 1) * (k + 1 + m - 1) + 2 * (k + 1) + m by omega]
        ring
      have h2 : k + 1 + (m - 1) - 1 = k + 1 + m - 2 := by omega
      rw [h1, h2]
    have hsB : (seriesSum fun k => if k = 0 then 0 else
        X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k * invPoch 2 (k + m - 1)) =
        sumFrom 1 (fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
          invPoch 2 (k + m - 1)) := by
      rw [seriesSum_shift_eq (vanishAbove_M_sum m) (by simp)]
      unfold sumFrom
      refine congrArg seriesSum (funext fun k => ?_)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [hm1, hsA, hsB]
    ring
  rw [hMdiff, jizang_lemma_6_1 hm, jizang_lemma_6_2 hm]
  -- Simplify (6.11): sumFrom 2 (3k+2m-2) - sumFrom 1 (3k+2m)
  have h611 : sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) -
      sumFrom 1 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 2)) =
      - X ^ (3 * m + 4) * invPoch 2 (m - 1) +
      sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
        invPoch 2 (k + m - 2)) := by
    have hv : VanishAbove (fun j =>
        X ^ ((j + 1) * (j + 1 + m) + 3 * (j + 1) + 2 * m) * invPoch 2 (j + 1 - 1) *
          invPoch 2 (j + 1 + m - 2)) := fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) * (k + 1 + m) + 3 * (k + 1) + 2 * m := by omega
      rw [if_neg (by omega)]
    rw [sumFrom_succ 1 hv]
    have hk1 : X ^ (1 * (1 + m) + 3 * 1 + 2 * m) * invPoch 2 (1 - 1) *
        invPoch 2 (1 + m - 2) = X ^ (3 * m + 4) * invPoch 2 (m - 1) := by
      rw [show 1 * (1 + m) + 3 * 1 + 2 * m = 3 * m + 4 by omega, show (1 : ℕ) - 1 = 0 by rfl,
        invPoch_zero, mul_one, show 1 + m - 2 = m - 1 by omega]
    rw [hk1, show ∀ A B C : PS, A - (B + C) = - B + (A - C) from fun A B C => by ring]
    rw [sumFrom_sub]
    have hdiff : sumFrom 2 (fun k =>
        X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) * invPoch 2 (k + m - 2) -
        X ^ (k * (k + m) + 3 * k + 2 * m) * invPoch 2 (k - 1) * invPoch 2 (k + m - 2)) =
        sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
          invPoch 2 (k + m - 2)) := by
      apply sumFrom_congr; intro k hk
      have hexp : (X : PS) ^ (k * (k + m) + 3 * k + 2 * m) =
          X ^ (k * (k + m) + 3 * k + 2 * m - 2) * X ^ 2 := by
        rw [← pow_add]; congr 1
        have : 2 ≤ k * (k + m) + 3 * k + 2 * m := by omega
        omega
      have hp : (1 - X ^ 2) * invPoch 2 (k - 1) = invPoch 3 (k - 2) := by
        rw [show k - 1 = (k - 2) + 1 by omega]
        exact one_sub_mul_invPoch_left (by omega) (k - 2)
      calc X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 2 (k - 1) * invPoch 2 (k + m - 2) -
            X ^ (k * (k + m) + 3 * k + 2 * m) * invPoch 2 (k - 1) * invPoch 2 (k + m - 2)
          = X ^ (k * (k + m) + 3 * k + 2 * m - 2) * ((1 - X ^ 2) * invPoch 2 (k - 1)) *
              invPoch 2 (k + m - 2) := by rw [hexp]; ring
        _ = _ := by rw [hp]
    rw [hdiff]; ring
  -- Simplify (6.12): sumFrom 3 (3k+2m-3) - sumFrom 1 (5k+4m)
  have h612 : sumFrom 3 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 3) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 3)) -
      sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 4 * m) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 1)) =
      - X ^ (5 * m + 6) * invPoch 2 m +
      sumFrom 2 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 k * invPoch 2 (k + m - 1)) := by
    have hv : VanishAbove (fun j =>
        X ^ ((j + 1) * (j + 1 + m) + 5 * (j + 1) + 4 * m) * invPoch 2 (j + 1 - 1) *
          invPoch 2 (j + 1 + m - 1)) := fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) * (k + 1 + m) + 5 * (k + 1) + 4 * m := by omega
      rw [if_neg (by omega)]
    rw [sumFrom_succ 1 hv]
    have hk1 : X ^ (1 * (1 + m) + 5 * 1 + 4 * m) * invPoch 2 (1 - 1) *
        invPoch 2 (1 + m - 1) = X ^ (5 * m + 6) * invPoch 2 m := by
      rw [show 1 * (1 + m) + 5 * 1 + 4 * m = 5 * m + 6 by omega, show (1 : ℕ) - 1 = 0 by rfl,
        invPoch_zero, mul_one, show 1 + m - 1 = m by omega]
    have hshift : sumFrom 3 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 3) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 3)) =
        sumFrom 2 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * invPoch 2 k *
          invPoch 2 (k + m - 2)) := by
      unfold sumFrom
      congr 1; funext j
      dsimp only
      have h1 : (j + 3) * (j + 3 + m) + 3 * (j + 3) + 2 * m - 3 =
          (j + 2) * (j + 2 + m) + 5 * (j + 2) + 3 * m + 1 := by
        zify [hm, show 3 ≤ (j + 3) * (j + 3 + m) + 3 * (j + 3) + 2 * m by omega]; ring
      rw [h1, show j + 3 - 1 = j + 2 by omega, show j + 3 + m - 3 = j + 2 + m - 2 by omega]
    rw [hk1, hshift, show ∀ A B C : PS, A - (B + C) = - B + (A - C) from fun A B C => by ring]
    rw [sumFrom_sub]
    congr 1
    · ring
    apply sumFrom_congr
    intro k hk
    have hsub1 : k + m - 1 = (k + m - 2) + 1 := by omega
    have hsub2 : k = (k - 1) + 1 := by omega
    have hA : invPoch 2 (k + m - 2) = (1 - X ^ (k + m)) * invPoch 2 (k + m - 1) := by
      have h := (one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k + m - 2)).symm
      rw [show 2 + (k + m - 2) = k + m by omega, show k + m - 2 + 1 = k + m - 1 by omega] at h
      exact h
    have hB : invPoch 2 (k - 1) = (1 - X ^ (k + 1)) * invPoch 2 k := by
      have h := (one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 1)).symm
      rw [show 2 + (k - 1) = k + 1 by omega, show k - 1 + 1 = k by omega] at h
      exact h
    have hexp : (X : PS) ^ (k * (k + m) + 5 * k + 4 * m) =
        X ^ (k * (k + m) + 5 * k + 3 * m + 1) * X ^ (m - 1) := by
      rw [← pow_add]; congr 1
      zify [hm]; ring
    have hexp2 : (X : PS) ^ (m - 1) * X ^ (k + 1) = X ^ (k + m) := by
      rw [← pow_add]; congr 1; omega
    calc X ^ (k * (k + m) + 5 * k + 3 * m + 1) * invPoch 2 k * invPoch 2 (k + m - 2) -
          X ^ (k * (k + m) + 5 * k + 4 * m) * invPoch 2 (k - 1) * invPoch 2 (k + m - 1)
        = X ^ (k * (k + m) + 5 * k + 3 * m + 1) * invPoch 2 k *
            ((1 - X ^ (k + m)) * invPoch 2 (k + m - 1)) -
          (X ^ (k * (k + m) + 5 * k + 3 * m + 1) * X ^ (m - 1)) *
            ((1 - X ^ (k + 1)) * invPoch 2 k) * invPoch 2 (k + m - 1) := by
          rw [hA, hB, hexp]
      _ = X ^ (k * (k + m) + 5 * k + 3 * m + 1) *
            ((1 - X ^ (k + m)) - (X ^ (m - 1) - X ^ (m - 1) * X ^ (k + 1))) *
            invPoch 2 k * invPoch 2 (k + m - 1) := by ring
      _ = X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
            invPoch 2 k * invPoch 2 (k + m - 1) := by rw [hexp2]; ring
  -- Simplify (6.13): sumFrom 1 (k+m-1) - sumFrom 1 (3k+2m+1) = X^(2m+1) * invPoch 2 (m-1)
  have h613 : sumFrom 1 (fun k => X ^ (k * (k + m) + k + m - 1) * invPoch 1 (k - 1) *
      invPoch 2 (k + m - 2)) -
      sumFrom 1 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m + 1) * invPoch 1 k *
        invPoch 2 (k + m - 1)) =
      X ^ (2 * m + 1) * invPoch 2 (m - 1) := by
    have hv : VanishAbove (fun j =>
        X ^ ((j + 1) * (j + 1 + m) + (j + 1) + m - 1) * invPoch 1 (j + 1 - 1) *
          invPoch 2 (j + 1 + m - 2)) := fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) * (k + 1 + m) + (k + 1) + m - 1 := by omega
      rw [if_neg (by omega)]
    rw [sumFrom_succ 1 hv]
    have hk1 : X ^ (1 * (1 + m) + 1 + m - 1) * invPoch 1 (1 - 1) * invPoch 2 (1 + m - 2) =
        X ^ (2 * m + 1) * invPoch 2 (m - 1) := by
      rw [show 1 * (1 + m) + 1 + m - 1 = 2 * m + 1 by omega, show (1 : ℕ) - 1 = 0 by rfl,
        invPoch_zero, mul_one, show 1 + m - 2 = m - 1 by omega]
    have hshift : sumFrom 2 (fun k => X ^ (k * (k + m) + k + m - 1) * invPoch 1 (k - 1) *
        invPoch 2 (k + m - 2)) =
        sumFrom 1 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m + 1) * invPoch 1 k *
          invPoch 2 (k + m - 1)) := by
      unfold sumFrom; congr 1; funext j; dsimp only
      have h1 : (j + 2) * (j + 2 + m) + (j + 2) + m - 1 =
          (j + 1) * (j + 1 + m) + 3 * (j + 1) + 2 * m + 1 := by
        zify [hm, show 1 ≤ (j + 2) * (j + 2 + m) + (j + 2) + m by omega]; ring
      rw [h1, show j + 2 - 1 = j + 1 by omega, show j + 2 + m - 2 = j + 1 + m - 1 by omega]
    rw [hk1, hshift]; ring
  rw [eq_add_of_sub_eq h611, eq_add_of_sub_eq h612, eq_add_of_sub_eq h613]
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 2 * k + m) * invPoch 1 k *
      invPoch 2 (k + m - 2)) = s1
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 3 * k + 2 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) = s2
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 3 * k + 2 * m + 1) * invPoch 1 k *
      invPoch 2 (k + m - 1)) = s3
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 5 * k + 4 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 1)) = s4
  generalize (sumFrom 3 fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 4)) = s5
  generalize (sumFrom 2 fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + m - 2)) = s6
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) = s7
  generalize (sumFrom 2 fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
      invPoch 2 k * invPoch 2 (k + m - 1)) = s8
  ring

lemma jizang_thm_6_4 {m : ℕ} (hm : 2 ≤ m) :
    M_series (m - 1) - M_series m =
    X ^ (m - 1) * invPoch 2 (m - 2) -
    X ^ m * invPoch 2 (m - 2) -
    X ^ (2 * m) * invPoch 3 (m - 2) +
    X ^ (2 * m + 1) * invPoch 2 (m - 1) -
    X ^ (3 * m + 4) * invPoch 2 (m - 1) +
    sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
      invPoch 2 k * invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
      invPoch 2 k * invPoch 2 (k + m - 1)) := by
  rw [jizang_thm_6_3 (by omega : 1 ≤ m)]
  have h0a : (1 - X) * X ^ (m - 1) * invPoch 1 (m - 1) = X ^ (m - 1) * invPoch 2 (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega]
    calc (1 - X) * X ^ (m - 2 + 1) * invPoch 1 (m - 2 + 1)
        = X ^ (m - 2 + 1) * ((1 - X) * invPoch 1 (m - 2 + 1)) := by ring
      _ = X ^ (m - 2 + 1) * invPoch 2 (m - 2) := by rw [invPoch_2_succ_eq_invPoch_1 (m - 2)]
  -- (6.15): X^m * invPoch 2 (m - 1) = X^m * invPoch 2 (m - 2) + X^(2m) * invPoch 3 (m - 2) + X^(2m+2) * invPoch 2 (m - 1)
  have h615 : X ^ m * invPoch 2 (m - 1) =
      X ^ m * invPoch 2 (m - 2) + X ^ (2 * m) * invPoch 3 (m - 2) +
        X ^ (2 * m + 2) * invPoch 2 (m - 1) := by
    have hs1 : invPoch 2 (m - 1) = invPoch 2 (m - 2) + X ^ m * invPoch 2 (m - 1) := by
      have h := invPoch_succ 2 (m - 2)
      rw [show 2 + (m - 2) = m by omega, show m - 2 + 1 = m - 1 by omega] at h
      calc invPoch 2 (m - 1)
          = invPoch 2 (m - 1) * (1 - X ^ m) + X ^ m * invPoch 2 (m - 1) := by ring
        _ = invPoch 2 (m - 2) * (invOneSub m * (1 - X ^ m)) + X ^ m * invPoch 2 (m - 1) := by
            nth_rw 1 [h]; ring
        _ = invPoch 2 (m - 2) + X ^ m * invPoch 2 (m - 1) := by
            rw [invOneSub_mul_one_sub_X_pow (by omega : 1 ≤ m), mul_one]
    have hs2 : invPoch 2 (m - 1) = invPoch 3 (m - 2) + X ^ 2 * invPoch 2 (m - 1) := by
      have h := invPoch_succ' 2 (m - 2)
      rw [show 2 + 1 = 3 by rfl, show m - 2 + 1 = m - 1 by omega] at h
      calc invPoch 2 (m - 1)
          = (1 - X ^ 2) * invPoch 2 (m - 1) + X ^ 2 * invPoch 2 (m - 1) := by ring
        _ = ((1 - X ^ 2) * invOneSub 2) * invPoch 3 (m - 2) + X ^ 2 * invPoch 2 (m - 1) := by
            nth_rw 1 [h]; ring
        _ = invPoch 3 (m - 2) + X ^ 2 * invPoch 2 (m - 1) := by
            rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 2), one_mul]
    calc X ^ m * invPoch 2 (m - 1)
        = X ^ m * (invPoch 2 (m - 2) + X ^ m * invPoch 2 (m - 1)) := by nth_rw 1 [hs1]
      _ = X ^ m * invPoch 2 (m - 2) + X ^ (2 * m) * invPoch 2 (m - 1) := by
          rw [mul_add, ← mul_assoc, ← pow_add, show m + m = 2 * m by omega]
      _ = X ^ m * invPoch 2 (m - 2) + X ^ (2 * m) * (invPoch 3 (m - 2) + X ^ 2 * invPoch 2 (m - 1)) := by
          nth_rw 1 [hs2]
      _ = X ^ m * invPoch 2 (m - 2) + X ^ (2 * m) * invPoch 3 (m - 2) +
            X ^ (2 * m + 2) * invPoch 2 (m - 1) := by
          rw [mul_add, ← mul_assoc, ← pow_add]; ring_nf
  -- (6.17): sumFrom 3 (2k+m-1) - sumFrom 1 (4k+3m) = -X^(4m+5)*invPoch 2 (m-1) + sumFrom 2 (4k+2m+2)*(1-X^(m-2))...
  have h617 : sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 4)) -
      sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 2)) =
      - X ^ (4 * m + 5) * invPoch 2 (m - 1) +
      sumFrom 2 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 k * invPoch 2 (k + m - 2)) := by
    have hv : VanishAbove (fun j =>
        X ^ ((j + 1) * (j + 1 + m) + 4 * (j + 1) + 3 * m) * invPoch 2 (j + 1 - 1) *
          invPoch 2 (j + 1 + m - 2)) := fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) * (k + 1 + m) + 4 * (k + 1) + 3 * m := by omega
      rw [if_neg (by omega)]
    rw [sumFrom_succ 1 hv]
    have hk1 : X ^ (1 * (1 + m) + 4 * 1 + 3 * m) * invPoch 2 (1 - 1) *
        invPoch 2 (1 + m - 2) = X ^ (4 * m + 5) * invPoch 2 (m - 1) := by
      rw [show 1 * (1 + m) + 4 * 1 + 3 * m = 4 * m + 5 by omega, show (1 : ℕ) - 1 = 0 by rfl,
        invPoch_zero, mul_one, show 1 + m - 2 = m - 1 by omega]
    have hshift : sumFrom 3 (fun k => X ^ (k * (k + m) + 2 * k + m - 1) * invPoch 2 (k - 1) *
        invPoch 2 (k + m - 4)) =
        sumFrom 2 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * invPoch 2 k *
          invPoch 2 (k + m - 3)) := by
      unfold sumFrom; congr 1; funext j; dsimp only
      have h1 : (j + 3) * (j + 3 + m) + 2 * (j + 3) + m - 1 =
          (j + 2) * (j + 2 + m) + 4 * (j + 2) + 2 * m + 2 := by
        zify [hm, show 1 ≤ (j + 3) * (j + 3 + m) + 2 * (j + 3) + m by omega]; ring
      rw [h1, show j + 3 - 1 = j + 2 by omega, show j + 3 + m - 4 = j + 2 + m - 3 by omega]
    rw [hk1, hshift, show ∀ A B C : PS, A - (B + C) = - B + (A - C) from fun A B C => by ring]
    rw [sumFrom_sub]
    congr 1
    · ring
    apply sumFrom_congr
    intro k hk
    have hsub1 : k + m - 2 = (k + m - 3) + 1 := by omega
    have hsub2 : k = (k - 1) + 1 := by omega
    have hA : invPoch 2 (k + m - 3) = (1 - X ^ (k + m - 1)) * invPoch 2 (k + m - 2) := by
      have h := (one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k + m - 3)).symm
      rw [show 2 + (k + m - 3) = k + m - 1 by omega, show k + m - 3 + 1 = k + m - 2 by omega] at h
      exact h
    have hB : invPoch 2 (k - 1) = (1 - X ^ (k + 1)) * invPoch 2 k := by
      have h := (one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 1)).symm
      rw [show 2 + (k - 1) = k + 1 by omega, show k - 1 + 1 = k by omega] at h
      exact h
    have hexp : (X : PS) ^ (k * (k + m) + 4 * k + 3 * m) =
        X ^ (k * (k + m) + 4 * k + 2 * m + 2) * X ^ (m - 2) := by
      rw [← pow_add]; congr 1
      zify [hm]; ring
    have hexp2 : (X : PS) ^ (m - 2) * X ^ (k + 1) = X ^ (k + m - 1) := by
      rw [← pow_add]; congr 1; omega
    calc X ^ (k * (k + m) + 4 * k + 2 * m + 2) * invPoch 2 k * invPoch 2 (k + m - 3) -
          X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) * invPoch 2 (k + m - 2)
        = X ^ (k * (k + m) + 4 * k + 2 * m + 2) * invPoch 2 k *
            ((1 - X ^ (k + m - 1)) * invPoch 2 (k + m - 2)) -
          (X ^ (k * (k + m) + 4 * k + 2 * m + 2) * X ^ (m - 2)) *
            ((1 - X ^ (k + 1)) * invPoch 2 k) * invPoch 2 (k + m - 2) := by
          rw [hA, hB, hexp]
      _ = X ^ (k * (k + m) + 4 * k + 2 * m + 2) *
            ((1 - X ^ (k + m - 1)) - (X ^ (m - 2) - X ^ (m - 2) * X ^ (k + 1))) *
            invPoch 2 k * invPoch 2 (k + m - 2) := by ring
      _ = X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
            invPoch 2 k * invPoch 2 (k + m - 2) := by rw [hexp2]; ring
  -- (6.18): X^(3m+7)*invOneSub 2*invPoch 2 (m-1) - X^(4m+5)*invPoch 2 (m-1) - X^(5m+6)*invPoch 2 m
  -- = k=1 of S1 + k=1 of S2!
  have h618 : X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
      X ^ (4 * m + 5) * invPoch 2 (m - 1) -
      X ^ (5 * m + 6) * invPoch 2 m =
      X ^ (1 * (1 + m) + 4 * 1 + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 1 * invPoch 2 (1 + m - 2) +
      X ^ (1 * (1 + m) + 5 * 1 + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 1 * invPoch 2 (1 + m - 1) := by
    have hpow1 : 1 * (1 + m) + 4 * 1 + 2 * m + 2 = 3 * m + 7 := by ring
    have hpow2 : 1 * (1 + m) + 5 * 1 + 3 * m + 1 = 4 * m + 7 := by ring
    have hsub1 : 1 + m - 2 = m - 1 := by omega
    have hsub2 : 1 + m - 1 = m := by omega
    have hip1 : invPoch 2 1 = invOneSub 2 := by
      simp [invPoch]
    have hip_m : invPoch 2 m = invPoch 2 (m - 1) * invOneSub (m + 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [invPoch_succ 2 (m - 1), show 2 + (m - 1) = m + 1 by omega]
    have hm1_split : invPoch 2 (m - 1) = invPoch 2 (m - 2) * invOneSub m := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
      rw [invPoch_succ 2 (m - 2), show 2 + (m - 2) = m by omega]
    rw [hpow1, hpow2, hsub1, hsub2, hip1]
    have hmul2 : X ^ (4 * m + 5) * invPoch 2 (m - 1) =
        (X ^ (4 * m + 5) - X ^ (4 * m + 7)) * invOneSub 2 * invPoch 2 (m - 1) := by
      calc X ^ (4 * m + 5) * invPoch 2 (m - 1)
          = X ^ (4 * m + 5) * ((1 - X ^ 2) * invOneSub 2) * invPoch 2 (m - 1) := by
            rw [one_sub_X_pow_mul_invOneSub (by omega), mul_one]
        _ = (X ^ (4 * m + 5) - X ^ (4 * m + 7)) * invOneSub 2 * invPoch 2 (m - 1) := by
            rw [show (X : PS) ^ (4 * m + 7) = X ^ (4 * m + 5) * X ^ 2 by rw [← pow_add]]
            ring
    have hstepA : X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
        X ^ (4 * m + 5) * invPoch 2 (m - 1) =
        X ^ (3 * m + 7) * (1 - X ^ (m - 2)) * invOneSub 2 * invPoch 2 (m - 1) +
        X ^ (4 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) := by
      rw [hmul2]
      have h45 : (X : PS) ^ (3 * m + 7) * X ^ (m - 2) = X ^ (4 * m + 5) := by
        rw [← pow_add]; congr 1; omega
      calc X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
            (X ^ (4 * m + 5) - X ^ (4 * m + 7)) * invOneSub 2 * invPoch 2 (m - 1)
          = (X ^ (3 * m + 7) - X ^ (4 * m + 5) + X ^ (4 * m + 7)) *
              invOneSub 2 * invPoch 2 (m - 1) := by ring
        _ = (X ^ (3 * m + 7) * (1 - X ^ (m - 2)) + X ^ (4 * m + 7)) *
              invOneSub 2 * invPoch 2 (m - 1) := by rw [mul_sub, mul_one, h45]
        _ = _ := by ring
    have hstepB : X ^ (4 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
        X ^ (5 * m + 6) * invPoch 2 m =
        X ^ (4 * m + 7) * (1 - X ^ (m - 1)) * invOneSub 2 * invPoch 2 m := by
      have hm_rel : invPoch 2 (m - 1) = (1 - X ^ (m + 1)) * invPoch 2 m := by
        have h := (one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (m - 1)).symm
        rw [show 2 + (m - 1) = m + 1 by omega, show m - 1 + 1 = m by omega] at h
        exact h
      have hm_56 : X ^ (5 * m + 6) * invPoch 2 m =
          X ^ (5 * m + 6) * (1 - X ^ 2) * invOneSub 2 * invPoch 2 m := by
        calc X ^ (5 * m + 6) * invPoch 2 m
            = X ^ (5 * m + 6) * ((1 - X ^ 2) * invOneSub 2) * invPoch 2 m := by
              rw [one_sub_X_pow_mul_invOneSub (by omega), mul_one]
          _ = _ := by ring
      have h58 : (X : PS) ^ (4 * m + 7) * X ^ (m + 1) = X ^ (5 * m + 8) := by
        rw [← pow_add]; congr 1; omega
      have h58' : (X : PS) ^ (5 * m + 6) * X ^ 2 = X ^ (5 * m + 8) := by
        rw [← pow_add]
      have h56' : (X : PS) ^ (4 * m + 7) * X ^ (m - 1) = X ^ (5 * m + 6) := by
        rw [← pow_add]; congr 1; omega
      rw [hm_rel, hm_56]
      calc X ^ (4 * m + 7) * invOneSub 2 * ((1 - X ^ (m + 1)) * invPoch 2 m) -
            X ^ (5 * m + 6) * (1 - X ^ 2) * invOneSub 2 * invPoch 2 m
          = (X ^ (4 * m + 7) - X ^ (4 * m + 7) * X ^ (m + 1) -
              (X ^ (5 * m + 6) - X ^ (5 * m + 6) * X ^ 2)) * invOneSub 2 * invPoch 2 m := by ring
        _ = (X ^ (4 * m + 7) - X ^ (5 * m + 6)) * invOneSub 2 * invPoch 2 m := by
            rw [h58, h58']; ring
        _ = X ^ (4 * m + 7) * (1 - X ^ (m - 1)) * invOneSub 2 * invPoch 2 m := by
            rw [mul_sub, mul_one, h56']
    calc X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
          X ^ (4 * m + 5) * invPoch 2 (m - 1) - X ^ (5 * m + 6) * invPoch 2 m
        = X ^ (3 * m + 7) * (1 - X ^ (m - 2)) * invOneSub 2 * invPoch 2 (m - 1) +
          (X ^ (4 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) - X ^ (5 * m + 6) * invPoch 2 m) := by
          rw [hstepA]; ring
      _ = _ := by rw [hstepB]
  have hvS1 : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m) + 4 * (j + 1) + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 (j + 1) * invPoch 2 (j + 1 + m - 2)) := fun k d hdk => by
    dsimp only
    rw [show X ^ ((k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 2) =
      X ^ ((k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2) * ((1 - X ^ (m - 2)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 2)) by ring, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2 := by omega
    rw [if_neg (by omega)]
  have hvS2 : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m) + 5 * (j + 1) + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 (j + 1) * invPoch 2 (j + 1 + m - 1)) := fun k d hdk => by
    dsimp only
    rw [show X ^ ((k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 1) =
      X ^ ((k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1) * ((1 - X ^ (m - 1)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 1)) by ring, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1 := by omega
    rw [if_neg (by omega)]
  have h618' : X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) =
      X ^ (1 * (1 + m) + 4 * 1 + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 1 * invPoch 2 (1 + m - 2) +
      X ^ (1 * (1 + m) + 5 * 1 + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 1 * invPoch 2 (1 + m - 1) +
      X ^ (4 * m + 5) * invPoch 2 (m - 1) +
      X ^ (5 * m + 6) * invPoch 2 m := by
    calc X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1)
        = (X ^ (3 * m + 7) * invOneSub 2 * invPoch 2 (m - 1) -
            X ^ (4 * m + 5) * invPoch 2 (m - 1) - X ^ (5 * m + 6) * invPoch 2 m) +
            X ^ (4 * m + 5) * invPoch 2 (m - 1) + X ^ (5 * m + 6) * invPoch 2 m := by ring
      _ = _ := by rw [h618]
  rw [h0a, h615, eq_add_of_sub_eq h617, h618']
  conv_rhs =>
    rw [sumFrom_succ 1 hvS1, sumFrom_succ 1 hvS2, show (1 : ℕ) + 1 = 2 by rfl]
  generalize (sumFrom 1 fun k => X ^ (k * (k + m) + 4 * k + 3 * m) * invPoch 2 (k - 1) *
      invPoch 2 (k + m - 2)) = t1
  generalize (sumFrom 2 fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + m - 2)) = t2
  generalize (sumFrom 2 fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
      invPoch 2 k * invPoch 2 (k + m - 2)) = t3
  generalize (sumFrom 2 fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
      invPoch 2 k * invPoch 2 (k + m - 1)) = t4
  ring

lemma jizang_thm_6_5 {m : ℕ} (hm : 3 ≤ m) :
    M_series (m - 1) - M_series m =
    - X ^ (2 * m) + X ^ (2 * m + 1) + X ^ (3 * m + 1) +
    X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2) +
    X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m +
    ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) +
    sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
      invPoch 2 k * invPoch 2 (k + m - 2)) +
    sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
      invPoch 2 k * invPoch 2 (k + m - 1)) := by
  rw [jizang_thm_6_4 (by omega : 2 ≤ m)]
  -- Prove (6.21) and (6.22)
  have h621 : X ^ (2 * m + 1) * invPoch 2 (m - 1) =
      X ^ (2 * m + 1) + X ^ (3 * m + 1) + X ^ (2 * m + 5) * invPoch 2 (m - 1) +
      ∑ k ∈ Finset.Icc 3 m, X ^ (2 * m + k) * invPoch k (m - k + 1) +
      ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) := by
    conv_lhs => rw [invPoch_decomp (by omega : 1 ≤ 2) (m - 1), mul_add, mul_one]
    have hreindex : ∑ j ∈ Finset.range (m - 1),
        X ^ (2 * m + 1) * (X ^ (2 + j) * invPoch (2 + j) (m - 1 - j)) =
        ∑ k ∈ Finset.Icc 2 m, X ^ (2 * m + 1 + k) * invPoch k (m - k + 1) := by
      refine Finset.sum_bij (fun j _ => j + 2)
        (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
        (fun j1 _ j2 _ h => by omega)
        (fun k hk => by
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 2, by simp only [Finset.mem_range]; omega, by omega⟩)
        (fun j hj => by
          simp only [Finset.mem_range] at hj
          rw [← mul_assoc, ← pow_add]
          congr 2
          · ring
          · omega
          · omega)
    rw [Finset.mul_sum, hreindex]
    have hsplit : ∑ k ∈ Finset.Icc 2 m, X ^ (2 * m + 1 + k) * invPoch k (m - k + 1) =
        ∑ k ∈ Finset.Icc 2 m, X ^ (2 * m + 1 + k) * invPoch (k + 1) (m - k) +
        ∑ k ∈ Finset.Icc 2 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      calc X ^ (2 * m + 1 + k) * invPoch k (m - k + 1)
          = X ^ (2 * m + 1 + k) * ((1 + X ^ k * invOneSub k) * invPoch (k + 1) (m - k)) := by
            conv_lhs => rw [invPoch_succ' k (m - k), invOneSub_eq_one_add (by omega : 1 ≤ k)]
        _ = X ^ (2 * m + 1 + k) * invPoch (k + 1) (m - k) +
            (X ^ (2 * m + 1 + k) * X ^ k) * (invOneSub k * invPoch (k + 1) (m - k)) := by ring
        _ = X ^ (2 * m + 1 + k) * invPoch (k + 1) (m - k) +
            X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) := by
            rw [← invPoch_succ' k (m - k), ← pow_add, show 2 * m + 1 + k + k = 2 * k + 2 * m + 1 by ring]
    rw [hsplit]
    have hIcc1 : ∑ k ∈ Finset.Icc 2 m, X ^ (2 * m + 1 + k) * invPoch (k + 1) (m - k) =
        X ^ (3 * m + 1) + ∑ k ∈ Finset.Icc 3 m, X ^ (2 * m + k) * invPoch k (m - k + 1) := by
      have hm_mem : m ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, le_refl m⟩
      rw [← Finset.add_sum_erase _ _ hm_mem]
      have hm_val : X ^ (2 * m + 1 + m) * invPoch (m + 1) (m - m) = X ^ (3 * m + 1) := by
        simp [show 2 * m + 1 + m = 3 * m + 1 by omega]
      rw [hm_val]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => by
          have hk' := Finset.mem_erase.mp hk
          have hkI := Finset.mem_Icc.mp hk'.2
          simp only [Finset.mem_Icc]; omega)
        (fun a _ b _ h => by omega)
        (fun r hr => by
          simp only [Finset.mem_Icc] at hr
          exact ⟨r - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            by omega⟩)
        (fun k hk => by
          have hk' := Finset.mem_erase.mp hk
          have hkI := Finset.mem_Icc.mp hk'.2
          have h1 : 2 * m + 1 + k = 2 * m + (k + 1) := by ring
          have h2 : m - (k + 1) + 1 = m - k := by omega
          rw [h1, h2])
    have hIcc2 : ∑ k ∈ Finset.Icc 2 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) =
        X ^ (2 * m + 5) * invPoch 2 (m - 1) +
        ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) := by
      have h2_mem : 2 ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩
      rw [← Finset.add_sum_erase _ _ h2_mem]
      have h2_val : X ^ (2 * 2 + 2 * m + 1) * invPoch 2 (m - 2 + 1) =
          X ^ (2 * m + 5) * invPoch 2 (m - 1) := by
        rw [show 2 * 2 + 2 * m + 1 = 2 * m + 5 by omega, show m - 2 + 1 = m - 1 by omega]
      rw [h2_val]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hIcc1, hIcc2]
    ring
  have h622 : X ^ (2 * m) * invPoch 3 (m - 2) =
      X ^ (2 * m) + ∑ k ∈ Finset.Icc 3 m, X ^ (2 * m + k) * invPoch k (m - k + 1) := by
    rw [invPoch_decomp (by omega : 1 ≤ 3) (m - 2), mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ => j + 3)
      (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ h => by omega)
      (fun k hk => by
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - 3, by simp only [Finset.mem_range]; omega, by omega⟩)
      (fun j hj => by
        simp only [Finset.mem_range] at hj
        rw [← mul_assoc, ← pow_add]
        congr 2
        · ring
        · omega
        · omega)
  have hdiff : X ^ (2 * m + 5) * invPoch 2 (m - 1) - X ^ (3 * m + 4) * invPoch 2 (m - 1) =
      X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m := by
    have hsplit : invPoch 2 (m - 1) = invPoch 2 (m - 3) * invOneSub (m - 1) * invOneSub m := by
      conv_lhs =>
        rw [show m - 1 = (m - 2) + 1 by omega, invPoch_succ 2 (m - 2),
          show 2 + (m - 2) = m by omega,
          show m - 2 = (m - 3) + 1 by omega, invPoch_succ 2 (m - 3),
          show 2 + (m - 3) = m - 1 by omega]
    have h3m4 : (X : PS) ^ (3 * m + 4) = X ^ (2 * m + 5) * X ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, h3m4]
    calc X ^ (2 * m + 5) * (invPoch 2 (m - 3) * invOneSub (m - 1) * invOneSub m) -
          X ^ (2 * m + 5) * X ^ (m - 1) * (invPoch 2 (m - 3) * invOneSub (m - 1) * invOneSub m)
        = X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m *
            ((1 - X ^ (m - 1)) * invOneSub (m - 1)) := by ring
      _ = X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m := by
          rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ m - 1), mul_one]
  rw [h621, h622]
  have hre : X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2) -
        (X ^ (2 * m) + ∑ k ∈ Finset.Icc 3 m, X ^ (2 * m + k) * invPoch k (m - k + 1)) +
        (X ^ (2 * m + 1) + X ^ (3 * m + 1) + X ^ (2 * m + 5) * invPoch 2 (m - 1) +
          ∑ k ∈ Finset.Icc 3 m, X ^ (2 * m + k) * invPoch k (m - k + 1) +
          ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1)) -
        X ^ (3 * m + 4) * invPoch 2 (m - 1) =
        - X ^ (2 * m) + X ^ (2 * m + 1) + X ^ (3 * m + 1) +
        X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2) +
        (X ^ (2 * m + 5) * invPoch 2 (m - 1) - X ^ (3 * m + 4) * invPoch 2 (m - 1)) +
        ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) := by ring
  rw [hre, hdiff]

lemma coeff_invPoch_2_sub_X_pow_nonneg {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    0 ≤ (invPoch 2 (m - 2) - X ^ (m + 1)).coeff n := by
  rw [map_sub, PowerSeries.coeff_X_pow]
  by_cases hn : n = m + 1
  · subst hn
    rw [if_pos rfl]
    suffices h1 : 1 ≤ (invPoch 2 (m - 2)).coeff (m + 1) by omega
    by_cases hm3 : m = 3
    · subst hm3
      simp [invPoch]
    · have hm4 : 4 ≤ m := by omega
      have hdecomp : invPoch 2 (m - 2) =
          (invOneSub 2 * invOneSub (m - 1)) * invPoch 3 (m - 4) := by
        rw [show m - 2 = 1 + (m - 3) by omega, invPoch_add 2 1 (m - 3),
          show 2 + 1 = 3 by rfl, show m - 3 = (m - 4) + 1 by omega, invPoch_succ 3 (m - 4),
          show 3 + (m - 4) = m - 1 by omega]
        simp only [invPoch, Finset.range_one, Finset.prod_singleton, add_zero]
        ring
      rw [hdecomp, PowerSeries.coeff_mul]
      have hmem : (m + 1, 0) ∈ HasAntidiagonal.antidiagonal (m + 1) := by
        rw [HasAntidiagonal.mem_antidiagonal]; omega
      have hnonneg : ∀ p ∈ HasAntidiagonal.antidiagonal (m + 1),
          0 ≤ (invOneSub 2 * invOneSub (m - 1)).coeff p.1 * (invPoch 3 (m - 4)).coeff p.2 :=
        fun p _ => mul_nonneg
          (coeff_nonneg_mul (invOneSub_nonneg 2) (invOneSub_nonneg (m - 1)) p.1)
          (invPoch_nonneg 3 (m - 4) p.2)
      have hle := Finset.single_le_sum hnonneg hmem
      have h0 : (invPoch 3 (m - 4)).coeff 0 = 1 := by
        clear hdecomp hmem hnonneg hle
        induction (m - 4) with
        | zero => simp
        | succ r ih =>
          rw [invPoch_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
            Finset.sum_singleton, ih, one_mul, coeff_invOneSub]
          simp
      have hpair : 1 ≤ (invOneSub 2 * invOneSub (m - 1)).coeff (m + 1) := by
        rw [PowerSeries.coeff_mul]
        have hmem2 : (2, m - 1) ∈ HasAntidiagonal.antidiagonal (m + 1) := by
          rw [HasAntidiagonal.mem_antidiagonal]; omega
        have hnn2 : ∀ p ∈ HasAntidiagonal.antidiagonal (m + 1),
            0 ≤ (invOneSub 2).coeff p.1 * (invOneSub (m - 1)).coeff p.2 :=
          fun p _ => mul_nonneg (invOneSub_nonneg 2 p.1) (invOneSub_nonneg (m - 1) p.2)
        have hle2 := Finset.single_le_sum hnn2 hmem2
        have ha : (invOneSub 2).coeff 2 = 1 := by simp [coeff_invOneSub]
        have hb : (invOneSub (m - 1)).coeff (m - 1) = 1 := by
          simp [coeff_invOneSub, show m - 1 ≠ 0 by omega]
        rw [ha, hb, mul_one] at hle2
        exact hle2
      dsimp only at hle
      rw [h0, mul_one] at hle
      omega
  · rw [if_neg hn, sub_zero]
    exact invPoch_nonneg 2 (m - 2) n

lemma solve_ge_two {m : ℕ} (hm : 3 ≤ m) (N : ℕ) :
    0 ≤ (H_series (m - 1) - H_series m).coeff N := by
  have hH : H_series (m - 1) - H_series m = invPochInf 1 * (M_series (m - 1) - M_series m) := by
    rw [H_series_eq_invPochInf_mul_M (m - 1), H_series_eq_invPochInf_mul_M m, mul_sub]
  rw [hH, jizang_thm_6_5 hm]
  have hv1 : VanishAbove (fun j =>
      X ^ ((j + 2) * (j + 2 + m) + 3 * (j + 2) + 2 * m - 2) * invPoch 3 (j + 2 - 2) *
        invPoch 2 (j + 2 + m - 2)) := by
    intro k d hdk; dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 2) * (k + 2 + m) + 3 * (k + 2) + 2 * m - 2 := by omega
    rw [if_neg (by omega)]
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m) + 4 * (j + 1) + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 (j + 1) * invPoch 2 (j + 1 + m - 2)) := by
    intro k d hdk; dsimp only
    rw [show X ^ ((k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 2) =
      X ^ ((k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2) * ((1 - X ^ (m - 2)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 2)) by ring, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m) + 4 * (k + 1) + 2 * m + 2 := by omega
    rw [if_neg (by omega)]
  have hv3 : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + m) + 5 * (j + 1) + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 (j + 1) * invPoch 2 (j + 1 + m - 1)) := by
    intro k d hdk; dsimp only
    rw [show X ^ ((k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 1) =
      X ^ ((k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1) * ((1 - X ^ (m - 1)) *
        invPoch 2 (k + 1) * invPoch 2 (k + 1 + m - 1)) by ring, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + m) + 5 * (k + 1) + 3 * m + 1 := by omega
    rw [if_neg (by omega)]
  -- Group into nonneg pieces after multiplying by invPochInf 1
  have hfirst : invPochInf 1 * (- X ^ (2 * m) + X ^ (2 * m + 1) +
      X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2)) =
      invPochInf 2 * (X ^ (m - 1) * (invPoch 2 (m - 2) - X ^ (m + 1))) := by
    have h2m : (X : PS) ^ (m - 1) * X ^ (m + 1) = X ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hxm : (X : PS) ^ m = X ^ (m - 1) * X := by
      rw [← pow_succ]; congr 1; omega
    have h2m1 : (X : PS) ^ (2 * m + 1) = X ^ (2 * m) * X := by rw [pow_succ]
    calc invPochInf 1 * (- X ^ (2 * m) + X ^ (2 * m + 1) +
          X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2))
        = (invPochInf 1 * (1 - X)) * (X ^ (m - 1) * invPoch 2 (m - 2) - X ^ (2 * m)) := by
          rw [hxm, h2m1]; ring
      _ = invPochInf 2 * (X ^ (m - 1) * (invPoch 2 (m - 2) - X ^ (m + 1))) := by
          rw [mul_comm (invPochInf 1), ← pow_one (X : PS), one_sub_mul_invPochInf (by omega),
            show (1 : ℕ) + 1 = 2 by rfl, pow_one, ← h2m]
          ring
  have hfirst_nn : ∀ d, 0 ≤ (invPochInf 2 * (X ^ (m - 1) * (invPoch 2 (m - 2) - X ^ (m + 1)))).coeff d := by
    intro d
    apply coeff_nonneg_mul (invPochInf_nonneg 2) _ d
    intro k
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact coeff_invPoch_2_sub_X_pow_nonneg hm _
    · rfl
  have hS2_nn : ∀ d, 0 ≤ (invPochInf 1 * sumFrom 1 (fun k =>
      X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) * invPoch 2 k *
        invPoch 2 (k + m - 2))).coeff d := by
    intro d
    rw [mul_sumFrom _ 1 hv2]
    apply sumFrom_nonneg 1
    intro k hk n
    by_cases hm3 : m = 3
    · subst hm3
      have heq : invPochInf 1 * (X ^ (k * (k + 3) + 4 * k + 2 * 3 + 2) * (1 - X ^ (3 - 2)) *
          invPoch 2 k * invPoch 2 (k + 3 - 2)) =
          invPochInf 2 * (X ^ (k * (k + 3) + 4 * k + 8) * invPoch 2 k * invPoch 2 (k + 1)) := by
        rw [show 3 - 2 = 1 by rfl, pow_one]
        have h12 : invPochInf 1 * (1 - X) = invPochInf 2 := by
          rw [mul_comm, ← pow_one (X : PS), one_sub_mul_invPochInf (by omega)]
        calc invPochInf 1 * (X ^ (k * (k + 3) + 4 * k + 2 * 3 + 2) * (1 - X) *
              invPoch 2 k * invPoch 2 (k + 3 - 2))
            = (invPochInf 1 * (1 - X)) *
                (X ^ (k * (k + 3) + 4 * k + 8) * invPoch 2 k * invPoch 2 (k + 1)) := by
              rw [show k * (k + 3) + 4 * k + 2 * 3 + 2 = k * (k + 3) + 4 * k + 8 by omega,
                show k + 3 - 2 = k + 1 by omega]; ring
          _ = _ := by rw [h12]
      rw [heq]
      apply coeff_nonneg_mul (invPochInf_nonneg 2)
      intro r
      apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k + 1)) r
      intro s
      apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
        (invPoch_nonneg 2 k) s
    · have hm4 : 4 ≤ m := by omega
      have hcancel : (1 - X ^ (m - 2)) * invPoch 2 (k + m - 2) =
          invPoch 2 (m - 4) * invPoch (m - 1) (k + 1) := by
        rw [show k + m - 2 = (m - 4) + (1 + (k + 1)) by omega, invPoch_add 2 (m - 4) (1 + (k + 1)),
          show 2 + (m - 4) = m - 2 by omega, invPoch_add (m - 2) 1 (k + 1),
          show m - 2 + 1 = m - 1 by omega]
        simp only [invPoch, Finset.range_one, Finset.prod_singleton, add_zero]
        calc (1 - X ^ (m - 2)) * (invPoch 2 (m - 4) * (invOneSub (m - 2) * invPoch (m - 1) (k + 1)))
            = invPoch 2 (m - 4) * ((1 - X ^ (m - 2)) * invOneSub (m - 2)) *
                invPoch (m - 1) (k + 1) := by ring
          _ = invPoch 2 (m - 4) * invPoch (m - 1) (k + 1) := by
              rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ m - 2), mul_one]
      have heq : invPochInf 1 * (X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
          invPoch 2 k * invPoch 2 (k + m - 2)) =
          invPochInf 1 * (X ^ (k * (k + m) + 4 * k + 2 * m + 2) * invPoch 2 k *
            (invPoch 2 (m - 4) * invPoch (m - 1) (k + 1))) := by
        rw [← hcancel]; ring
      rw [heq]
      apply coeff_nonneg_mul (invPochInf_nonneg 1)
      intro r
      apply coeff_nonneg_mul _ (coeff_nonneg_mul (invPoch_nonneg 2 (m - 4)) (invPoch_nonneg (m - 1) (k + 1))) r
      intro s
      apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
        (invPoch_nonneg 2 k) s
  have hS3_nn : ∀ d, 0 ≤ (invPochInf 1 * sumFrom 1 (fun k =>
      X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) * invPoch 2 k *
        invPoch 2 (k + m - 1))).coeff d := by
    intro d
    rw [mul_sumFrom _ 1 hv3]
    apply sumFrom_nonneg 1
    intro k hk n
    have hcancel : (1 - X ^ (m - 1)) * invPoch 2 (k + m - 1) =
        invPoch 2 (m - 3) * invPoch m (k + 1) := by
      rw [show k + m - 1 = (m - 3) + (1 + (k + 1)) by omega, invPoch_add 2 (m - 3) (1 + (k + 1)),
        show 2 + (m - 3) = m - 1 by omega, invPoch_add (m - 1) 1 (k + 1),
        show m - 1 + 1 = m by omega]
      simp only [invPoch, Finset.range_one, Finset.prod_singleton, add_zero]
      calc (1 - X ^ (m - 1)) * (invPoch 2 (m - 3) * (invOneSub (m - 1) * invPoch m (k + 1)))
          = invPoch 2 (m - 3) * ((1 - X ^ (m - 1)) * invOneSub (m - 1)) *
              invPoch m (k + 1) := by ring
        _ = invPoch 2 (m - 3) * invPoch m (k + 1) := by
            rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ m - 1), mul_one]
    have heq : invPochInf 1 * (X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 k * invPoch 2 (k + m - 1)) =
        invPochInf 1 * (X ^ (k * (k + m) + 5 * k + 3 * m + 1) * invPoch 2 k *
          (invPoch 2 (m - 3) * invPoch m (k + 1))) := by
      rw [← hcancel]; ring
    rw [heq]
    apply coeff_nonneg_mul (invPochInf_nonneg 1)
    intro r
    apply coeff_nonneg_mul _ (coeff_nonneg_mul (invPoch_nonneg 2 (m - 3)) (invPoch_nonneg m (k + 1))) r
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 2 k) s
  have hsplit : invPochInf 1 * (- X ^ (2 * m) + X ^ (2 * m + 1) + X ^ (3 * m + 1) +
      X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2) +
      X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m +
      ∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1) +
      sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) * invPoch 3 (k - 2) *
        invPoch 2 (k + m - 2)) +
      sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) * (1 - X ^ (m - 2)) *
        invPoch 2 k * invPoch 2 (k + m - 2)) +
      sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) * (1 - X ^ (m - 1)) *
        invPoch 2 k * invPoch 2 (k + m - 1))) =
      invPochInf 1 * (- X ^ (2 * m) + X ^ (2 * m + 1) +
        X ^ (m - 1) * invPoch 2 (m - 2) - X ^ m * invPoch 2 (m - 2)) +
      invPochInf 1 * X ^ (3 * m + 1) +
      invPochInf 1 * (X ^ (2 * m + 5) * invPoch 2 (m - 3) * invOneSub m) +
      invPochInf 1 * (∑ k ∈ Finset.Icc 3 m, X ^ (2 * k + 2 * m + 1) * invPoch k (m - k + 1)) +
      invPochInf 1 * sumFrom 2 (fun k => X ^ (k * (k + m) + 3 * k + 2 * m - 2) *
        invPoch 3 (k - 2) * invPoch 2 (k + m - 2)) +
      invPochInf 1 * sumFrom 1 (fun k => X ^ (k * (k + m) + 4 * k + 2 * m + 2) *
        (1 - X ^ (m - 2)) * invPoch 2 k * invPoch 2 (k + m - 2)) +
      invPochInf 1 * sumFrom 1 (fun k => X ^ (k * (k + m) + 5 * k + 3 * m + 1) *
        (1 - X ^ (m - 1)) * invPoch 2 k * invPoch 2 (k + m - 1)) := by ring
  rw [hsplit, hfirst]
  simp only [map_add]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact hfirst_nn N
  · apply coeff_nonneg_mul (invPochInf_nonneg 1) _ N
    intro d; rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
  · apply coeff_nonneg_mul (invPochInf_nonneg 1) _ N
    intro d
    apply coeff_nonneg_mul _ (invOneSub_nonneg m) d
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 2 (m - 3)) s
  · rw [Finset.mul_sum, map_sum]
    apply Finset.sum_nonneg
    intro k _
    apply coeff_nonneg_mul (invPochInf_nonneg 1) _ N
    intro d
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg k (m - k + 1)) d
  · rw [mul_sumFrom _ 2 hv1]
    apply sumFrom_nonneg 2
    intro k _ d
    apply coeff_nonneg_mul (invPochInf_nonneg 1) _ d
    intro r
    apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k + m - 2)) r
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 3 (k - 2)) s
  · exact hS2_nn N
  · exact hS3_nn N

/-! ### Part 6: Polynomial list certificate helpers and case n = 1 (m = 2) -/

noncomputable def polyOfIntList (xs : List ℤ) : PS :=
  (xs.zipIdx.map fun p => C p.1 * X ^ p.2).sum

noncomputable def polyOfNatList (xs : List ℕ) : PS :=
  (xs.zipIdx.map fun p => C (p.1 : ℤ) * X ^ p.2).sum

noncomputable def polyOfSparse (xs : List (ℕ × ℤ)) : PS :=
  (xs.map fun p => C p.2 * X ^ p.1).sum

lemma coeff_polyOfIntList (xs : List ℤ) (n : ℕ) :
    (polyOfIntList xs).coeff n = xs.getD n 0 := by
  unfold polyOfIntList
  have hgen : ∀ (ys : List ℤ) (start n : ℕ),
      ((ys.zipIdx start).map (fun p => C p.1 * X ^ p.2 : ℤ × ℕ → PS)).sum.coeff n =
      if start ≤ n then ys.getD (n - start) 0 else 0 := by
    intro ys
    induction ys with
    | nil =>
      intro start n
      simp [List.getD]
    | cons a ys ih =>
      intro start n
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, map_add,
        PowerSeries.coeff_C_mul_X_pow]
      rw [ih (start + 1) n]
      by_cases hn : n = start
      · subst hn
        simp [List.getD]
      · split_ifs with h1 h2
        · have : n - start = (n - (start + 1)) + 1 := by omega
          rw [this]
          simp [List.getD]
        · omega
        · omega
        · rfl
  simpa using hgen xs 0 n

lemma coeff_polyOfNatList (xs : List ℕ) (n : ℕ) :
    (polyOfNatList xs).coeff n = (xs.getD n 0 : ℤ) := by
  have h : polyOfNatList xs = polyOfIntList (xs.map Int.ofNat) := by
    unfold polyOfNatList polyOfIntList
    congr 1
    have hgen : ∀ (ys : List ℕ) (start : ℕ),
        (ys.zipIdx start).map (fun p => C (p.1 : ℤ) * X ^ p.2 : ℕ × ℕ → PS) =
        ((ys.map Int.ofNat).zipIdx start).map (fun p => C p.1 * X ^ p.2 : ℤ × ℕ → PS) := by
      intro ys
      induction ys with
      | nil => intro _; simp
      | cons a ys ih =>
        intro start
        simp only [List.map_cons, List.zipIdx_cons]
        exact congrArg (_ :: ·) (ih (start + 1))
    exact hgen xs 0
  rw [h, coeff_polyOfIntList]
  rcases hopt : xs[n]? with _ | a <;> simp [List.getD, hopt]

lemma polyOfNatList_nonneg (xs : List ℕ) (n : ℕ) : 0 ≤ (polyOfNatList xs).coeff n := by
  rw [coeff_polyOfNatList]
  exact Int.natCast_nonneg _

def coeffMulSparse (a : List ℤ) (b : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  b.foldl (fun acc p => if p.1 ≤ n then acc + p.2 * a.getD (n - p.1) 0 else acc) 0

lemma foldl_coeffMulSparse_add (a : List ℤ) (b : List (ℕ × ℤ)) (n : ℕ) (acc0 : ℤ) :
    b.foldl (fun acc p => if p.1 ≤ n then acc + p.2 * a.getD (n - p.1) 0 else acc) acc0 =
    acc0 + coeffMulSparse a b n := by
  unfold coeffMulSparse
  induction b generalizing acc0 with
  | nil => simp
  | cons p bs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (if p.1 ≤ n then 0 + p.2 * a.getD (n - p.1) 0 else 0)]
    split_ifs <;> ring

lemma coeff_polyOfIntList_mul_sparse (a : List ℤ) (b : List (ℕ × ℤ)) (n : ℕ) :
    (polyOfIntList a * polyOfSparse b).coeff n = coeffMulSparse a b n := by
  induction b with
  | nil => simp [polyOfSparse, coeffMulSparse]
  | cons p bs ih =>
    simp only [polyOfSparse, List.map_cons, List.sum_cons, mul_add, map_add]
    have ih' : (polyOfIntList a * (bs.map fun p => C p.2 * X ^ p.1).sum).coeff n =
        coeffMulSparse a bs n := ih
    rw [ih']
    have h1 : (polyOfIntList a * (C p.2 * X ^ p.1)).coeff n =
        if p.1 ≤ n then p.2 * a.getD (n - p.1) 0 else 0 := by
      rw [show polyOfIntList a * (C p.2 * X ^ p.1) = C p.2 * (X ^ p.1 * polyOfIntList a) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_polyOfIntList]
      split_ifs <;> simp
    rw [h1]
    conv_rhs => unfold coeffMulSparse; rw [List.foldl_cons, foldl_coeffMulSparse_add]
    split_ifs <;> ring

lemma polyOfIntList_mul_sparse_eq_int {a : List ℤ} {b : List (ℕ × ℤ)} {c : List ℤ}
    {degB N : ℕ}
    (hb : b.all (fun p => p.1 ≤ degB) = true)
    (hc : c.length ≤ N)
    (hN : a.length + degB ≤ N)
    (hcheck : (List.range N).all (fun n => coeffMulSparse a b n == c.getD n 0) = true) :
    polyOfIntList a * polyOfSparse b = polyOfIntList c := by
  ext n
  rw [coeff_polyOfIntList_mul_sparse, coeff_polyOfIntList]
  by_cases hn : n < N
  · have hmem : n ∈ List.range N := List.mem_range.mpr hn
    have h1 := List.all_eq_true.mp hcheck n hmem
    exact eq_of_beq h1
  · have hge : N ≤ n := by omega
    have hRHS : c.getD n 0 = 0 := List.getD_eq_default c 0 (by omega)
    have hLHS : coeffMulSparse a b n = 0 := by
      have hgen : ∀ (bs : List (ℕ × ℤ)) (acc0 : ℤ),
          bs.all (fun p => p.1 ≤ degB) = true →
          bs.foldl (fun acc p => if p.1 ≤ n then acc + p.2 * a.getD (n - p.1) 0 else acc) acc0 =
          acc0 := by
        intro bs
        induction bs with
        | nil => intro _ _; simp
        | cons p bs ih =>
          intro acc0 hp
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
          have hle : a.length ≤ n - p.1 := by omega
          have ha : a.getD (n - p.1) 0 = 0 := List.getD_eq_default a 0 hle
          simp only [List.foldl_cons, ha, mul_zero, add_zero, ite_self]
          exact ih acc0 hp.2
      exact hgen b 0 hb
    rw [hLHS, hRHS]

lemma polyOfNatList_eq_polyOfIntList (xs : List ℕ) :
    polyOfNatList xs = polyOfIntList (xs.map Int.ofNat) := by
  unfold polyOfNatList polyOfIntList
  congr 1
  have hgen : ∀ (ys : List ℕ) (start : ℕ),
      (ys.zipIdx start).map (fun p => C (p.1 : ℤ) * X ^ p.2 : ℕ × ℕ → PS) =
      ((ys.map Int.ofNat).zipIdx start).map (fun p => C p.1 * X ^ p.2 : ℤ × ℕ → PS) := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons a ys ih =>
      intro start
      simp only [List.map_cons, List.zipIdx_cons]
      exact congrArg (_ :: ·) (ih (start + 1))
  exact hgen xs 0

def p1Sparse : List (ℕ × ℤ) :=
  [(1, 1), (2, -1), (3, -1), (4, -1), (5, 2), (6, 2), (8, -1), (9, -1), (10, -1), (13, 1), (16, 1)]

def k1f1List : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def k1f2Sparse : List (ℕ × ℤ) := [(0, 1), (2, 1), (4, 1), (6, 1), (8, 1), (10, 1)]
def k1f3Sparse : List (ℕ × ℤ) := [(0, 1), (3, 1), (6, 1), (9, 1)]

def k1a1List : List ℤ :=
  [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1]
def k1a2List : List ℤ :=
  [1, 1, 3, 3, 6, 6, 10, 10, 15, 15, 21, 21, 25, 25, 27, 27, 27, 27, 25, 25, 21, 21, 15, 15,
    10, 10, 6, 6, 3, 3, 1, 1]
def k1a3List : List ℤ :=
  [1, 1, 3, 4, 7, 9, 14, 17, 24, 29, 38, 45, 53, 62, 69, 77, 83, 90, 92, 98, 96, 98, 92, 90,
    83, 77, 69, 62, 53, 45, 38, 29, 24, 17, 14, 9, 7, 4, 3, 1, 1]
def k1a4List : List ℤ :=
  [1, 1, 3, 5, 8, 12, 19, 25, 36, 48, 63, 81, 100, 124, 147, 173, 200, 228, 251, 281, 300, 320,
    335, 345, 350, 350, 345, 335, 320, 300, 281, 251, 228, 200, 173, 147, 124, 100, 81, 63, 48,
    36, 25, 19, 12, 8, 5, 3, 1, 1]

def q1NatList : List ℕ :=
  [0, 1, 0, 1, 0, 1, 0, 2, 1, 4, 3, 7, 6, 6, 10, 11, 16, 18, 24, 24, 31, 29, 40, 36, 51, 59,
    68, 78, 91, 103, 120, 140, 161, 189, 206, 242, 255, 277, 296, 314, 323, 337, 336, 336, 325,
    311, 296, 268, 249, 224, 196, 169, 145, 116, 96, 74, 58, 43, 31, 23, 15, 9, 6, 3, 1, 1]

set_option maxRecDepth 4096 in
lemma k1_mul1 : polyOfIntList k1f1List * polyOfSparse k1f2Sparse = polyOfIntList k1a1List :=
  polyOfIntList_mul_sparse_eq_int (degB := 10) (N := 22) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 4096 in
lemma k1_mul2 : polyOfIntList k1a1List * polyOfSparse k1f2Sparse = polyOfIntList k1a2List :=
  polyOfIntList_mul_sparse_eq_int (degB := 10) (N := 32) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 4096 in
lemma k1_mul3 : polyOfIntList k1a2List * polyOfSparse k1f3Sparse = polyOfIntList k1a3List :=
  polyOfIntList_mul_sparse_eq_int (degB := 9) (N := 41) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 4096 in
lemma k1_mul4 : polyOfIntList k1a3List * polyOfSparse k1f3Sparse = polyOfIntList k1a4List :=
  polyOfIntList_mul_sparse_eq_int (degB := 9) (N := 50) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 4096 in
lemma q1_cert : polyOfIntList k1a4List * polyOfSparse p1Sparse = polyOfNatList q1NatList := by
  rw [polyOfNatList_eq_polyOfIntList]
  exact polyOfIntList_mul_sparse_eq_int (degB := 16) (N := 66) (by decide) (by decide) (by decide)
    (by decide)

lemma solve_one (N : ℕ) : 0 ≤ (H_series 1 - H_series 2).coeff N := by
  have hH : H_series 1 - H_series 2 = invPochInf 1 * (M_series 1 - M_series 2) := by
    rw [H_series_eq_invPochInf_mul_M 1, H_series_eq_invPochInf_mul_M 2, mul_sub]
  rw [hH]
  have h64 := jizang_thm_6_4 (m := 2) (by omega)
  simp only [show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
    show 2 * 2 = 4 by rfl, show 2 * 2 + 1 = 5 by rfl,
    show 3 * 2 + 4 = 10 by rfl,
    pow_zero, pow_one, invPoch_zero, mul_one, sub_self] at h64
  -- Pull k=2 out of sumFrom 2 (k*(k+2)+3k+2)
  have hvA : VanishAbove (fun j =>
      X ^ ((j + 2) * (j + 2 + 2) + 3 * (j + 2) + 2) * invPoch 3 (j + 2 - 2) *
        invPoch 2 (j + 2)) := fun k d hdk => by
    dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 2) * (k + 2 + 2) + 3 * (k + 2) + 2 := by omega
    rw [if_neg (by omega)]
  have hvB : VanishAbove (fun j =>
      X ^ ((j + 1) * (j + 1 + 2) + 5 * (j + 1) + 7) * (1 - X) * invPoch 2 (j + 1) *
        invPoch 2 (j + 1 + 1)) := fun k d hdk => by
    dsimp only
    rw [show X ^ ((k + 1) * (k + 1 + 2) + 5 * (k + 1) + 7) * (1 - X) * invPoch 2 (k + 1) *
        invPoch 2 (k + 1 + 1) =
      X ^ ((k + 1) * (k + 1 + 2) + 5 * (k + 1) + 7) * ((1 - X) * invPoch 2 (k + 1) *
        invPoch 2 (k + 1 + 1)) by ring, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ (k + 1) * (k + 1 + 2) + 5 * (k + 1) + 7 := by omega
    rw [if_neg (by omega)]
  have hsumA_split : sumFrom 2 (fun k =>
      X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) =
      X ^ 16 * invOneSub 2 * invOneSub 3 +
      sumFrom 3 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) := by
    rw [sumFrom_succ 2 hvA]
    have hfirst : X ^ (2 * (2 + 2) + 3 * 2 + 2) * invPoch 3 (2 - 2) * invPoch 2 2 =
        X ^ 16 * invOneSub 2 * invOneSub 3 := by
      rw [show 2 * (2 + 2) + 3 * 2 + 2 = 16 by omega, show (2 : ℕ) - 2 = 0 by rfl, invPoch_zero,
        mul_one]
      simp only [invPoch, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        add_zero]
      ring
    rw [hfirst]
  have hB1_id : X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2 =
      - X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3 := by
    have h1 : (X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2) *
        ((1 - X ^ 2) * (1 - X ^ 3)) =
        (- X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3) *
        ((1 - X ^ 2) * (1 - X ^ 3)) := by
      calc (X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2) *
            ((1 - X ^ 2) * (1 - X ^ 3))
          = X ^ 16 * ((1 - X ^ 2) * invOneSub 2) * ((1 - X ^ 3) * invOneSub 3) -
            X ^ 10 * ((1 - X ^ 2) * invOneSub 2) * (1 - X ^ 3) := by ring
        _ = X ^ 16 - X ^ 10 * (1 - X ^ 3) := by
            rw [one_sub_X_pow_mul_invOneSub (by omega), one_sub_X_pow_mul_invOneSub (by omega)]; ring
        _ = (- X ^ 10 - X ^ 12 - X ^ 14) * ((1 - X ^ 2) * (1 - X ^ 3)) + X ^ 19 := by ring
        _ = (- X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3) *
              ((1 - X ^ 2) * (1 - X ^ 3)) := by
            have h23 : X ^ 19 * invOneSub 2 * invOneSub 3 * ((1 - X ^ 2) * (1 - X ^ 3)) =
                X ^ 19 * ((1 - X ^ 2) * invOneSub 2) * ((1 - X ^ 3) * invOneSub 3) := by ring
            rw [add_mul, h23, one_sub_X_pow_mul_invOneSub (by omega),
              one_sub_X_pow_mul_invOneSub (by omega), mul_one, mul_one]
    have hinv23 : ((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3) = 1 := by
      calc ((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3)
          = ((1 - X ^ 2) * invOneSub 2) * ((1 - X ^ 3) * invOneSub 3) := by ring
        _ = 1 := by
          rw [one_sub_X_pow_mul_invOneSub (by omega), one_sub_X_pow_mul_invOneSub (by omega),
            one_mul]
    calc X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2
        = (X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2) *
            (((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3)) := by
          rw [hinv23, mul_one]
      _ = (X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2) *
            ((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3) := by ring
      _ = (- X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3) *
            ((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3) := by rw [h1]
      _ = (- X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3) *
            (((1 - X ^ 2) * (1 - X ^ 3)) * (invOneSub 2 * invOneSub 3)) := by ring
      _ = - X ^ 10 - X ^ 12 - X ^ 14 + X ^ 19 * invOneSub 2 * invOneSub 3 := by
          rw [hinv23, mul_one]
  set B1 : PS := X - X ^ 2 - X ^ 4 + X ^ 5 * invOneSub 2 - X ^ 10 - X ^ 12 - X ^ 14 +
    X ^ 19 * invOneSub 2 * invOneSub 3
  have hM12 : M_series 1 - M_series 2 = B1 +
      sumFrom 3 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) +
      sumFrom 1 (fun k => X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
        invPoch 2 (k + 1)) := by
    rw [h64]
    have hs1 : invPoch 2 1 = invOneSub 2 := by simp [invPoch]
    have hs2 : (sumFrom 1 fun k => X ^ (k * (k + 2) + 4 * k + 4 + 2) * 0 * invPoch 2 k *
        invPoch 2 (k + 2 - 2)) = 0 := by
      unfold sumFrom; ext n; simp [coeff_seriesSum]
    have hs3 : (sumFrom 1 fun k => X ^ (k * (k + 2) + 5 * k + 3 * 2 + 1) * (1 - X) * invPoch 2 k *
        invPoch 2 (k + 2 - 1)) =
        sumFrom 1 (fun k => X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
          invPoch 2 (k + 1)) := by
      apply sumFrom_congr; intro k _
      rw [show k * (k + 2) + 5 * k + 3 * 2 + 1 = k * (k + 2) + 5 * k + 7 by omega,
        show k + 2 - 1 = k + 1 by omega]
    rw [hs1, hs2, hs3, add_zero]
    have hsumA_eq : (sumFrom 2 fun k => X ^ (k * (k + 2) + 3 * k + 4 - 2) * invPoch 3 (k - 2) *
        invPoch 2 (k + 2 - 2)) =
        X ^ 16 * invOneSub 2 * invOneSub 3 +
        sumFrom 3 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) := by
      rw [show (sumFrom 2 fun k => X ^ (k * (k + 2) + 3 * k + 4 - 2) * invPoch 3 (k - 2) *
          invPoch 2 (k + 2 - 2)) =
          sumFrom 2 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) by
        apply sumFrom_congr; intro k _
        rw [show k * (k + 2) + 3 * k + 4 - 2 = k * (k + 2) + 3 * k + 2 by omega,
          show k + 2 - 2 = k by omega]]
      exact hsumA_split
    rw [hsumA_eq]
    calc X - X ^ 2 - X ^ 4 + X ^ 5 * invOneSub 2 - X ^ 10 * invOneSub 2 +
          (X ^ 16 * invOneSub 2 * invOneSub 3 +
            sumFrom 3 fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) +
          sumFrom 1 (fun k => X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
            invPoch 2 (k + 1))
        = X - X ^ 2 - X ^ 4 + X ^ 5 * invOneSub 2 +
          (X ^ 16 * invOneSub 2 * invOneSub 3 - X ^ 10 * invOneSub 2) +
          sumFrom 3 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) +
          sumFrom 1 (fun k => X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
            invPoch 2 (k + 1)) := by ring
      _ = B1 +
          sumFrom 3 (fun k => X ^ (k * (k + 2) + 3 * k + 2) * invPoch 3 (k - 2) * invPoch 2 k) +
          sumFrom 1 (fun k => X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
            invPoch 2 (k + 1)) := by rw [hB1_id]; dsimp [B1]; ring
  -- Now prove invPochInf 1 * B1 = invPochInf 4 * polyOfNatList q1NatList * (invOneSub 12)^5
  have hB1_mul : B1 * (1 - X ^ 2) * (1 - X ^ 3) = polyOfSparse p1Sparse := by
    have hsp : polyOfSparse p1Sparse =
        X - X ^ 2 - X ^ 3 - X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 - X ^ 8 - X ^ 9 - X ^ 10 +
          X ^ 13 + X ^ 16 := by
      simp [polyOfSparse, p1Sparse]
      ring
    rw [hsp]
    dsimp [B1]
    calc (X - X ^ 2 - X ^ 4 + X ^ 5 * invOneSub 2 - X ^ 10 - X ^ 12 - X ^ 14 +
            X ^ 19 * invOneSub 2 * invOneSub 3) * (1 - X ^ 2) * (1 - X ^ 3)
        = (X - X ^ 2 - X ^ 4 - X ^ 10 - X ^ 12 - X ^ 14) * (1 - X ^ 2) * (1 - X ^ 3) +
            X ^ 5 * ((1 - X ^ 2) * invOneSub 2) * (1 - X ^ 3) +
            X ^ 19 * ((1 - X ^ 2) * invOneSub 2) * ((1 - X ^ 3) * invOneSub 3) := by ring
      _ = (X - X ^ 2 - X ^ 4 - X ^ 10 - X ^ 12 - X ^ 14) * (1 - X ^ 2) * (1 - X ^ 3) +
            X ^ 5 * (1 - X ^ 3) + X ^ 19 := by
            rw [one_sub_X_pow_mul_invOneSub (by omega), one_sub_X_pow_mul_invOneSub (by omega)]
            ring
      _ = _ := by ring
  have hk1_rel : (1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3) ^ 2 * polyOfIntList k1a4List =
      (1 - X ^ 12) ^ 5 := by
    have hf1 : (1 - X) * polyOfIntList k1f1List = 1 - X ^ 12 := by
      simp [polyOfIntList, k1f1List]; ring
    have hf2 : (1 - X ^ 2) * polyOfSparse k1f2Sparse = 1 - X ^ 12 := by
      simp [polyOfSparse, k1f2Sparse]; ring
    have hf3 : (1 - X ^ 3) * polyOfSparse k1f3Sparse = 1 - X ^ 12 := by
      simp [polyOfSparse, k1f3Sparse]; ring
    rw [← k1_mul4, ← k1_mul3, ← k1_mul2, ← k1_mul1]
    calc (1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3) ^ 2 *
          (polyOfIntList k1f1List * polyOfSparse k1f2Sparse * polyOfSparse k1f2Sparse *
            polyOfSparse k1f3Sparse * polyOfSparse k1f3Sparse)
        = ((1 - X) * polyOfIntList k1f1List) * ((1 - X ^ 2) * polyOfSparse k1f2Sparse) *
            ((1 - X ^ 2) * polyOfSparse k1f2Sparse) * ((1 - X ^ 3) * polyOfSparse k1f3Sparse) *
            ((1 - X ^ 3) * polyOfSparse k1f3Sparse) := by ring
      _ = (1 - X ^ 12) ^ 5 := by rw [hf1, hf2, hf3]; ring
  have hB1_eq : invPochInf 1 * B1 = invPochInf 4 * polyOfNatList q1NatList * invOneSub 12 ^ 5 := by
    have hp14 : invPochInf 1 = invPochInf 4 * invOneSub 1 * invOneSub 2 * invOneSub 3 := by
      rw [← invPoch_mul_invPochInf (a := 1) (by omega) 3]
      simp only [invPoch, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        add_zero]
      ring
    have hmul_id : (1 - X ^ 12) ^ 5 * (invPochInf 1 * B1) =
        (1 - X ^ 12) ^ 5 * (invPochInf 4 * polyOfNatList q1NatList * invOneSub 12 ^ 5) := by
      have h12 : (1 - X ^ 12) ^ 5 * invOneSub 12 ^ 5 = 1 := by
        rw [← mul_pow, one_sub_X_pow_mul_invOneSub (by omega), one_pow]
      calc (1 - X ^ 12) ^ 5 * (invPochInf 1 * B1)
          = ((1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3) ^ 2 * polyOfIntList k1a4List) *
              ((invPochInf 4 * invOneSub 1 * invOneSub 2 * invOneSub 3) * B1) := by
              rw [hk1_rel, hp14]
        _ = invPochInf 4 * ((1 - X) * invOneSub 1) * ((1 - X ^ 2) * invOneSub 2) *
              ((1 - X ^ 3) * invOneSub 3) *
              (polyOfIntList k1a4List * (B1 * (1 - X ^ 2) * (1 - X ^ 3))) := by ring
        _ = invPochInf 4 * (polyOfIntList k1a4List * polyOfSparse p1Sparse) := by
              nth_rw 1 [← pow_one (X : PS)]
              rw [one_sub_X_pow_mul_invOneSub (by omega),
                one_sub_X_pow_mul_invOneSub (by omega), one_sub_X_pow_mul_invOneSub (by omega),
                hB1_mul]
              ring
        _ = invPochInf 4 * polyOfNatList q1NatList := by rw [q1_cert]
        _ = (1 - X ^ 12) ^ 5 * (invPochInf 4 * polyOfNatList q1NatList * invOneSub 12 ^ 5) := by
              calc invPochInf 4 * polyOfNatList q1NatList
                  = ((1 - X ^ 12) ^ 5 * invOneSub 12 ^ 5) * (invPochInf 4 * polyOfNatList q1NatList) := by
                    rw [h12, one_mul]
                _ = _ := by ring
    calc invPochInf 1 * B1
        = (invOneSub 12 ^ 5 * (1 - X ^ 12) ^ 5) * (invPochInf 1 * B1) := by
          rw [← mul_pow, invOneSub_mul_one_sub_X_pow (by omega), one_pow, one_mul]
      _ = invOneSub 12 ^ 5 * ((1 - X ^ 12) ^ 5 * (invPochInf 1 * B1)) := by ring
      _ = invOneSub 12 ^ 5 * ((1 - X ^ 12) ^ 5 * (invPochInf 4 * polyOfNatList q1NatList *
            invOneSub 12 ^ 5)) := by rw [hmul_id]
      _ = (invOneSub 12 ^ 5 * (1 - X ^ 12) ^ 5) *
            (invPochInf 4 * polyOfNatList q1NatList * invOneSub 12 ^ 5) := by ring
      _ = invPochInf 4 * polyOfNatList q1NatList * invOneSub 12 ^ 5 := by
          rw [← mul_pow, invOneSub_mul_one_sub_X_pow (by omega), one_pow, one_mul]
  rw [hM12, mul_add, mul_add, hB1_eq]
  simp only [map_add]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · apply coeff_nonneg_mul
    · intro d
      exact coeff_nonneg_mul (invPochInf_nonneg 4) (polyOfNatList_nonneg q1NatList) d
    · intro d
      rw [show (invOneSub 12 ^ 5 : PS) = ∏ _i ∈ Finset.range 5, invOneSub 12 by simp]
      exact coeff_nonneg_prod (Finset.range 5) (fun _ => invOneSub 12)
        (fun _ _ k => invOneSub_nonneg 12 k) d
  · have hv3 : VanishAbove (fun j =>
        X ^ ((j + 3) * ((j + 3) + 2) + 3 * (j + 3) + 2) * invPoch 3 ((j + 3) - 2) *
          invPoch 2 (j + 3)) := fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 3) * (k + 3 + 2) + 3 * (k + 3) + 2 := by omega
      rw [if_neg (by omega)]
    rw [mul_sumFrom _ 3 hv3]
    apply sumFrom_nonneg 3
    intro k _ d
    apply coeff_nonneg_mul (invPochInf_nonneg 1) _ d
    intro r
    apply coeff_nonneg_mul _ (invPoch_nonneg 2 k) r
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 3 (k - 2)) s
  · rw [mul_sumFrom _ 1 hvB]
    apply sumFrom_nonneg 1
    intro k _ d
    have heq : invPochInf 1 * (X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
        invPoch 2 (k + 1)) =
        invPochInf 2 * (X ^ (k * (k + 2) + 5 * k + 7) * invPoch 2 k * invPoch 2 (k + 1)) := by
      have h12 : invPochInf 1 * (1 - X) = invPochInf 2 := by
        rw [mul_comm, ← pow_one (X : PS), one_sub_mul_invPochInf (by omega)]
      calc invPochInf 1 * (X ^ (k * (k + 2) + 5 * k + 7) * (1 - X) * invPoch 2 k *
            invPoch 2 (k + 1))
          = (invPochInf 1 * (1 - X)) *
              (X ^ (k * (k + 2) + 5 * k + 7) * invPoch 2 k * invPoch 2 (k + 1)) := by ring
        _ = _ := by rw [h12]
    rw [heq]
    apply coeff_nonneg_mul (invPochInf_nonneg 2) _ d
    intro r
    apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k + 1)) r
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 2 k) s

/-! ### Part 7: Case n = 0 (m = 1) via Ji-Zang Theorem 9.1 and deg-160 certificate -/

lemma invOneSub_9_5 {k : ℕ} (hk : 1 ≤ k) :
    invOneSub k = (1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k := by
  have h : (1 - X ^ k) * ((1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k) = 1 := by
    calc (1 - X ^ k) * ((1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k)
        = (1 - X ^ k) * (1 + X ^ k) + X ^ (2 * k) * ((1 - X ^ k) * invOneSub k) := by ring
      _ = (1 - X ^ k) * (1 + X ^ k) + X ^ (2 * k) * 1 := by
          rw [one_sub_X_pow_mul_invOneSub hk]
      _ = 1 := by
          rw [show (X : PS) ^ (2 * k) = X ^ k * X ^ k by rw [← pow_add, two_mul]]
          ring
  calc invOneSub k
      = invOneSub k * 1 := (mul_one _).symm
    _ = invOneSub k * ((1 - X ^ k) *
          ((1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k)) :=
          congrArg (invOneSub k * ·) h.symm
    _ = (invOneSub k * (1 - X ^ k)) *
          ((1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k) := by ring
    _ = _ := by rw [invOneSub_mul_one_sub_X_pow hk, one_mul]

lemma invOneSub_9_8 {k : ℕ} (hk : 1 ≤ k) :
    invOneSub k = (1 - X ^ k) + X ^ k * invOneSub k + X ^ k := by
  have h : (1 - X ^ k) * ((1 - X ^ k) + X ^ k * invOneSub k + X ^ k) = 1 := by
    calc (1 - X ^ k) * ((1 - X ^ k) + X ^ k * invOneSub k + X ^ k)
        = (1 - X ^ k) * ((1 - X ^ k) + X ^ k) + X ^ k * ((1 - X ^ k) * invOneSub k) := by ring
      _ = (1 - X ^ k) * ((1 - X ^ k) + X ^ k) + X ^ k * 1 := by
          rw [one_sub_X_pow_mul_invOneSub hk]
      _ = 1 := by ring
  calc invOneSub k
      = invOneSub k * 1 := (mul_one _).symm
    _ = invOneSub k * ((1 - X ^ k) * ((1 - X ^ k) + X ^ k * invOneSub k + X ^ k)) :=
          congrArg (invOneSub k * ·) h.symm
    _ = (invOneSub k * (1 - X ^ k)) * ((1 - X ^ k) + X ^ k * invOneSub k + X ^ k) := by ring
    _ = _ := by rw [invOneSub_mul_one_sub_X_pow hk, one_mul]

lemma invOneSub_9_11 (k : ℕ) :
    invOneSub 2 = 1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2 := by
  have h : (1 - X ^ 2) * (1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2) = 1 := by
    calc (1 - X ^ 2) * (1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2)
        = (1 - X ^ 2) + (X ^ 2 * (1 - X ^ k) + X ^ (k + 2)) * ((1 - X ^ 2) * invOneSub 2) := by ring
      _ = (1 - X ^ 2) + (X ^ 2 * (1 - X ^ k) + X ^ (k + 2)) * 1 := by
          rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 2)]
      _ = 1 := by
          rw [show (X : PS) ^ (k + 2) = X ^ 2 * X ^ k by rw [← pow_add]; congr 1; ring]
          ring
  calc invOneSub 2
      = invOneSub 2 * 1 := (mul_one _).symm
    _ = invOneSub 2 * ((1 - X ^ 2) *
          (1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2)) :=
          congrArg (invOneSub 2 * ·) h.symm
    _ = (invOneSub 2 * (1 - X ^ 2)) *
          (1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2) := by ring
    _ = _ := by rw [invOneSub_mul_one_sub_X_pow (by omega : 1 ≤ 2), one_mul]

lemma invOneSub_9_15 {k : ℕ} (hk : 2 ≤ k) :
    invOneSub (k - 1) =
    1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h : (1 - X ^ (k - 1)) *
      (1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1)) = 1 := by
    calc (1 - X ^ (k - 1)) *
          (1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1))
        = (1 - X ^ (k - 1)) +
            (X ^ (k - 1) * (1 - X ^ 4) + X ^ (k + 3)) * ((1 - X ^ (k - 1)) * invOneSub (k - 1)) := by
          ring
      _ = (1 - X ^ (k - 1)) + (X ^ (k - 1) * (1 - X ^ 4) + X ^ (k + 3)) * 1 := by
          rw [one_sub_X_pow_mul_invOneSub hk1]
      _ = 1 := by
          rw [show (X : PS) ^ (k + 3) = X ^ (k - 1) * X ^ 4 by rw [← pow_add]; congr 1; omega]
          ring
  calc invOneSub (k - 1)
      = invOneSub (k - 1) * 1 := (mul_one _).symm
    _ = invOneSub (k - 1) * ((1 - X ^ (k - 1)) *
          (1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1))) :=
          congrArg (invOneSub (k - 1) * ·) h.symm
    _ = (invOneSub (k - 1) * (1 - X ^ (k - 1))) *
          (1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1)) := by
          ring
    _ = _ := by rw [invOneSub_mul_one_sub_X_pow hk1, one_mul]

lemma jizang_lemma_9_2 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) =
    sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 3) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k - 1) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) := by
  rw [sumFrom_add, sumFrom_add, sumFrom_add]
  apply sumFrom_congr
  intro k hk
  have hk1 : invPoch 2 (k - 1) = invPoch 2 (k - 2) * invOneSub k := by
    have h := invPoch_succ 2 (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show 2 + (k - 2) = k by omega] at h
    exact h
  have hk2 : (1 - X ^ (k - 1)) * invPoch 2 (k - 2) = invPoch 2 (k - 3) := by
    have h := one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 3)
    rw [show 2 + (k - 3) = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at h
    exact h
  have he1 : (X : PS) ^ (k ^ 2 + 3 * k) * X ^ (k - 1) = X ^ (k ^ 2 + 4 * k - 1) := by
    rw [← pow_add]; congr 1; omega
  have he2 : (X : PS) ^ (k ^ 2 + 3 * k) * X ^ k = X ^ (k ^ 2 + 4 * k) := by
    rw [← pow_add]; congr 1; ring
  have he3 : (X : PS) ^ (k ^ 2 + 3 * k) * X ^ (2 * k) = X ^ (k ^ 2 + 5 * k) := by
    rw [← pow_add]; congr 1; ring
  calc X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)
      = X ^ (k ^ 2 + 3 * k) * (invPoch 2 (k - 2) * invOneSub k) * invPoch 2 (k - 3) := by
        rw [hk1]
    _ = X ^ (k ^ 2 + 3 * k) * (invPoch 2 (k - 2) *
          ((1 - X ^ (k - 1)) + X ^ (k - 1) + X ^ k + X ^ (2 * k) * invOneSub k)) *
          invPoch 2 (k - 3) := by
        nth_rw 1 [invOneSub_9_5 (by omega : 1 ≤ k)]
    _ = X ^ (k ^ 2 + 3 * k) * ((1 - X ^ (k - 1)) * invPoch 2 (k - 2)) * invPoch 2 (k - 3) +
        (X ^ (k ^ 2 + 3 * k) * X ^ (k - 1)) * invPoch 2 (k - 2) * invPoch 2 (k - 3) +
        (X ^ (k ^ 2 + 3 * k) * X ^ k) * invPoch 2 (k - 2) * invPoch 2 (k - 3) +
        (X ^ (k ^ 2 + 3 * k) * X ^ (2 * k)) * (invPoch 2 (k - 2) * invOneSub k) *
          invPoch 2 (k - 3) := by ring
    _ = _ := by rw [hk2, ← hk1, he1, he2, he3]

lemma jizang_lemma_9_3 :
    sumFrom 2 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) =
    X ^ 12 * invOneSub 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 1)) := by
  have hv : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 4 * (j + 2)) * invPoch 3 (j + 2 - 2) * invPoch 2 (j + 2 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 4 * (k + 2) := by omega
      rw [if_neg (by omega)]
  rw [sumFrom_succ 2 hv]
  have hk2 : X ^ (2 ^ 2 + 4 * 2) * invPoch 3 (2 - 2) * invPoch 2 (2 - 1) = X ^ 12 * invOneSub 2 := by
    rw [show 2 ^ 2 + 4 * 2 = 12 by rfl, show (2 : ℕ) - 2 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      invPoch_zero, mul_one]
    simp [invPoch]
  have hsum : sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 2)) +
      sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) +
      sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 1)) := by
    rw [sumFrom_add, sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hk3 : invPoch 3 (k - 2) = invPoch 3 (k - 3) * invOneSub k := by
      have h := invPoch_succ 3 (k - 3)
      rw [show k - 3 + 1 = k - 2 by omega, show 3 + (k - 3) = k by omega] at h
      exact h
    have hk2' : (1 - X ^ k) * invPoch 2 (k - 1) = invPoch 2 (k - 2) := by
      have h := one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 2)
      rw [show 2 + (k - 2) = k by omega, show k - 2 + 1 = k - 1 by omega] at h
      exact h
    have he1 : (X : PS) ^ (k ^ 2 + 4 * k) * X ^ k = X ^ (k ^ 2 + 5 * k) := by
      rw [← pow_add]; congr 1; ring
    calc X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)
        = X ^ (k ^ 2 + 4 * k) * (invPoch 3 (k - 3) * invOneSub k) * invPoch 2 (k - 1) := by
          rw [hk3]
      _ = X ^ (k ^ 2 + 4 * k) * (invPoch 3 (k - 3) * ((1 - X ^ k) + X ^ k * invOneSub k + X ^ k)) *
            invPoch 2 (k - 1) := by
          nth_rw 1 [invOneSub_9_8 (by omega : 1 ≤ k)]
      _ = X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 3) * ((1 - X ^ k) * invPoch 2 (k - 1)) +
          (X ^ (k ^ 2 + 4 * k) * X ^ k) * (invPoch 3 (k - 3) * invOneSub k) * invPoch 2 (k - 1) +
          (X ^ (k ^ 2 + 4 * k) * X ^ k) * invPoch 3 (k - 3) * invPoch 2 (k - 1) := by ring
      _ = _ := by rw [hk2', ← hk3, he1]
  rw [hk2, hsum]
  ring

private lemma jizang_lemma_9_4_a :
    sumFrom 1 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
    X ^ 9 +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
  have hv1 : VanishAbove (fun j =>
      X ^ ((j + 1) ^ 2 + 5 * (j + 1) + 3) * invPoch 2 (j + 1 - 1) * invPoch 2 (j + 1 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) ^ 2 + 5 * (k + 1) + 3 := by omega
      rw [if_neg (by omega)]
  rw [sumFrom_succ 1 hv1]
  have hk1 : X ^ (1 ^ 2 + 5 * 1 + 3) * invPoch 2 (1 - 1) * invPoch 2 (1 - 1) = X ^ 9 := by
    simp
  have hsplit : sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
      sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) +
      sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
    rw [sumFrom_add, sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hk_split : invPoch 2 (k - 1) = invOneSub 2 * invPoch 3 (k - 2) := by
      have h := invPoch_succ' 2 (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 + 1 = 3 by rfl] at h
      exact h
    have he1 : (X : PS) ^ (k ^ 2 + 5 * k + 3) * X ^ 2 = X ^ (k ^ 2 + 5 * k + 5) := by
      rw [← pow_add]
    have he2 : (X : PS) ^ (k ^ 2 + 5 * k + 3) * X ^ (k + 2) = X ^ (k ^ 2 + 6 * k + 5) := by
      rw [← pow_add]; congr 1; ring
    calc X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)
        = X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * (invOneSub 2 * invPoch 3 (k - 2)) := by
          nth_rw 2 [hk_split]
      _ = X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) *
            ((1 + X ^ 2 * (1 - X ^ k) * invOneSub 2 + X ^ (k + 2) * invOneSub 2) *
              invPoch 3 (k - 2)) := by
          nth_rw 1 [invOneSub_9_11 k]
      _ = X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2) +
          (X ^ (k ^ 2 + 5 * k + 3) * X ^ 2) * invPoch 2 (k - 1) *
            ((1 - X ^ k) * (invOneSub 2 * invPoch 3 (k - 2))) +
          (X ^ (k ^ 2 + 5 * k + 3) * X ^ (k + 2)) * invPoch 2 (k - 1) *
            (invOneSub 2 * invPoch 3 (k - 2)) := by ring
      _ = _ := by
          have hkm2 : (1 - X ^ k) * (invOneSub 2 * invPoch 3 (k - 2)) = invPoch 2 (k - 2) := by
            rw [← hk_split]
            have h2 := one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 2)
            rw [show 2 + (k - 2) = k by omega, show k - 2 + 1 = k - 1 by omega] at h2
            exact h2
          rw [hkm2, ← hk_split, he1, he2]
  rw [hk1, hsplit, ← add_assoc, ← add_assoc]

private lemma jizang_lemma_9_4_b :
    sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) =
    X ^ 19 * invOneSub 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) := by
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 5 * (j + 2) + 5) * invPoch 2 (j + 2 - 1) * invPoch 2 (j + 2 - 2)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 5 * (k + 2) + 5 := by omega
      rw [if_neg (by omega)]
  rw [sumFrom_succ 2 hv2]
  have hk2 : X ^ (2 ^ 2 + 5 * 2 + 5) * invPoch 2 (2 - 1) * invPoch 2 (2 - 2) =
      X ^ 19 * invOneSub 2 := by
    rw [show 2 ^ 2 + 5 * 2 + 5 = 19 by rfl, show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
      invPoch_zero, mul_one]
    simp [invPoch]
  have hs : sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) +
      sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) := by
    rw [sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hsub : invPoch 2 (k - 2) = invPoch 2 (k - 3) * invOneSub (k - 1) := by
      have h := invPoch_succ 2 (k - 3)
      rw [show k - 3 + 1 = k - 2 by omega, show 2 + (k - 3) = k - 1 by omega] at h
      exact h
    have he : (X : PS) ^ (k ^ 2 + 5 * k + 5) * X ^ (k - 1) = X ^ (k ^ 2 + 6 * k + 4) := by
      rw [← pow_add]; congr 1; omega
    calc X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)
        = X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * (invPoch 2 (k - 3) * invOneSub (k - 1)) := by
          rw [hsub]
      _ = X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) *
            (invPoch 2 (k - 3) * (1 + X ^ (k - 1) * invOneSub (k - 1))) := by
          nth_rw 1 [invOneSub_eq_one_add (by omega : 1 ≤ k - 1)]
      _ = X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) +
          (X ^ (k ^ 2 + 5 * k + 5) * X ^ (k - 1)) * invPoch 2 (k - 1) *
            (invPoch 2 (k - 3) * invOneSub (k - 1)) := by ring
      _ = _ := by rw [← hsub, he]
  rw [hk2, hs, add_assoc]

private lemma jizang_lemma_9_4_c :
    sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
    X ^ 23 * invOneSub 2 ^ 2 +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      invOneSub k) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
      invPoch 3 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
  have hsplitA : sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
      sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
    rw [sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hk_split : invPoch 2 (k - 1) = invOneSub 2 * invPoch 3 (k - 2) := by
      have h := invPoch_succ' 2 (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 + 1 = 3 by rfl] at h
      exact h
    have he : (X : PS) ^ (k ^ 2 + 6 * k + 5) * X ^ 2 = X ^ (k ^ 2 + 6 * k + 7) := by
      rw [← pow_add]
    calc X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 1)
        = X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * (invOneSub 2 * invPoch 3 (k - 2)) := by
          nth_rw 2 [hk_split]
      _ = X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) *
            ((1 + X ^ 2 * invOneSub 2) * invPoch 3 (k - 2)) := by
          nth_rw 1 [invOneSub_eq_one_add (by omega : 1 ≤ 2)]
      _ = X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2) +
          (X ^ (k ^ 2 + 6 * k + 5) * X ^ 2) * invPoch 2 (k - 1) *
            (invOneSub 2 * invPoch 3 (k - 2)) := by ring
      _ = _ := by rw [← hk_split, he]
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 6 * (j + 2) + 7) * invPoch 2 (j + 2 - 1) * invPoch 2 (j + 2 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 6 * (k + 2) + 7 := by omega
      rw [if_neg (by omega)]
  have hsucc2 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) 2 hv2
  have hk2 : X ^ (2 ^ 2 + 6 * 2 + 7) * invPoch 2 (2 - 1) * invPoch 2 (2 - 1) =
      X ^ 23 * invOneSub 2 ^ 2 := by
    rw [show 2 ^ 2 + 6 * 2 + 7 = 23 by rfl, show (2 : ℕ) - 1 = 1 by rfl]
    simp [invPoch, sq, mul_assoc]
  have hsplitB : sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
        invOneSub k) +
      sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
        invPoch 3 (k - 2)) +
      sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
    rw [sumFrom_add, sumFrom_add]
    apply sumFrom_congr
    intro k hk
    have hk_rel : invPoch 2 (k - 1) = invPoch 2 (k - 3) * invOneSub (k - 1) * invOneSub k := by
      have h1' := invPoch_succ 2 (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 + (k - 2) = k by omega] at h1'
      have h2' := invPoch_succ 2 (k - 3)
      rw [show k - 3 + 1 = k - 2 by omega, show 2 + (k - 3) = k - 1 by omega] at h2'
      rw [h1', h2']
    have hk_left : (1 - X ^ 2) * invPoch 2 (k - 1) = invPoch 3 (k - 2) := by
      have h := one_sub_mul_invPoch_left (by omega : 1 ≤ 2) (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 + 1 = 3 by rfl] at h
      exact h
    have h14 : (1 : PS) - X ^ 4 = (1 - X ^ 2) * (1 + X ^ 2) := by ring
    have he1 : (X : PS) ^ (k ^ 2 + 6 * k + 7) * X ^ (k - 1) = X ^ (k ^ 2 + 7 * k + 6) := by
      rw [← pow_add]; congr 1; omega
    have he2 : (X : PS) ^ (k ^ 2 + 6 * k + 7) * X ^ (k + 3) = X ^ (k ^ 2 + 7 * k + 10) := by
      rw [← pow_add]; congr 1; omega
    calc X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 1)
        = X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) *
            (invPoch 2 (k - 3) * invOneSub (k - 1) * invOneSub k) := by
          nth_rw 2 [hk_rel]
      _ = X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) *
            (invPoch 2 (k - 3) *
              (1 + X ^ (k - 1) * (1 - X ^ 4) * invOneSub (k - 1) + X ^ (k + 3) * invOneSub (k - 1)) *
              invOneSub k) := by
          nth_rw 1 [invOneSub_9_15 (by omega : 2 ≤ k)]
      _ = X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) * invOneSub k +
          (X ^ (k ^ 2 + 6 * k + 7) * X ^ (k - 1)) * (1 + X ^ 2) *
            ((1 - X ^ 2) * invPoch 2 (k - 1)) *
            (invPoch 2 (k - 3) * invOneSub (k - 1) * invOneSub k) +
          (X ^ (k ^ 2 + 6 * k + 7) * X ^ (k + 3)) * invPoch 2 (k - 1) *
            (invPoch 2 (k - 3) * invOneSub (k - 1) * invOneSub k) := by
          rw [h14]; ring
      _ = _ := by
          rw [hk_left, ← hk_rel, he1, he2]
          generalize invPoch 2 (k - 1) = a
          generalize invPoch 3 (k - 2) = b
          ring
  rw [hsplitA, hsucc2, hk2, hsplitB]
  generalize (sumFrom 2 fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) = s4
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      invOneSub k) = s5
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
      invPoch 3 (k - 2)) = s6
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) = s7
  ring

lemma jizang_lemma_9_4 :
    sumFrom 1 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
    X ^ 9 + X ^ 19 * invOneSub 2 + X ^ 23 * invOneSub 2 ^ 2 +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      invOneSub k) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
      invPoch 3 (k - 2)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
  rw [jizang_lemma_9_4_a, jizang_lemma_9_4_b, jizang_lemma_9_4_c]
  generalize (sumFrom 2 fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) = s1
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) = s2
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) = s3
  generalize (sumFrom 2 fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) = s4
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      invOneSub k) = s5
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
      invPoch 3 (k - 2)) = s6
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) = s7
  ring

lemma invOneSub_eq_geom {r : ℕ} (hr : 1 ≤ r) :
    invOneSub r = seriesSum fun i => X ^ (i * r) := by
  have hv : VanishAbove (fun i => (X : PS) ^ (i * r)) := fun k n hnk => by
    rw [PowerSeries.coeff_X_pow]
    have hle : k ≤ k * r := Nat.le_mul_of_pos_right k hr
    rw [if_neg (by omega)]
  have h1 : (1 - X ^ r) * seriesSum (fun i => (X : PS) ^ (i * r)) = 1 := by
    rw [sub_mul, one_mul, mul_seriesSum _ hv]
    have hshift : seriesSum (fun i => (X : PS) ^ r * X ^ (i * r)) =
        seriesSum (fun i => (X : PS) ^ ((i + 1) * r)) := by
      congr 1; funext i; rw [← pow_add]; congr 1; ring
    rw [hshift, seriesSum_succ hv, zero_mul, pow_zero]
    ring
  calc invOneSub r
      = invOneSub r * ((1 - X ^ r) * seriesSum (fun i => X ^ (i * r))) := by rw [h1, mul_one]
    _ = (invOneSub r * (1 - X ^ r)) * seriesSum (fun i => X ^ (i * r)) := by ring
    _ = seriesSum (fun i => X ^ (i * r)) := by rw [invOneSub_mul_one_sub_X_pow hr, one_mul]

lemma one_sub_mul_geom (t m : ℕ) :
    (1 - X ^ t) * (∑ j ∈ Finset.range m, (X : PS) ^ (t * j)) = 1 - X ^ (t * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_add,
      show t * (m + 1) = t * m + t by ring]
    ring

lemma one_sub_mul_invOneSub_2_3_nonneg {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    0 ≤ ((1 - X ^ r) * invOneSub 2 * invOneSub 3).coeff d := by
  let b : ℕ := if r % 2 = 0 then 0 else 1
  let a : ℕ := (r - 3 * b) / 2
  have hdecomp : 2 * a + 3 * b = r := by
    dsimp [a, b]
    split_ifs <;> omega
  have hid : (1 - X ^ r) * invOneSub 2 * invOneSub 3 =
      (∑ j ∈ Finset.range a, (X : PS) ^ (2 * j)) * invOneSub 3 +
      X ^ (2 * a) * (∑ j ∈ Finset.range b, (X : PS) ^ (3 * j)) * invOneSub 2 := by
    have hsplit : (1 : PS) - X ^ r = (1 - X ^ (2 * a)) + X ^ (2 * a) * (1 - X ^ (3 * b)) := by
      rw [mul_sub, mul_one, ← pow_add, hdecomp]; ring
    have ha : (1 - X ^ (2 * a)) * invOneSub 2 = ∑ j ∈ Finset.range a, (X : PS) ^ (2 * j) := by
      rw [← one_sub_mul_geom 2 a]
      calc ((1 - X ^ 2) * ∑ j ∈ Finset.range a, (X : PS) ^ (2 * j)) * invOneSub 2
          = ((1 - X ^ 2) * invOneSub 2) * ∑ j ∈ Finset.range a, (X : PS) ^ (2 * j) := by ring
        _ = _ := by rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 2), one_mul]
    have hb : (1 - X ^ (3 * b)) * invOneSub 3 = ∑ j ∈ Finset.range b, (X : PS) ^ (3 * j) := by
      rw [← one_sub_mul_geom 3 b]
      calc ((1 - X ^ 3) * ∑ j ∈ Finset.range b, (X : PS) ^ (3 * j)) * invOneSub 3
          = ((1 - X ^ 3) * invOneSub 3) * ∑ j ∈ Finset.range b, (X : PS) ^ (3 * j) := by ring
        _ = _ := by rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 3), one_mul]
    calc (1 - X ^ r) * invOneSub 2 * invOneSub 3
        = ((1 - X ^ (2 * a)) + X ^ (2 * a) * (1 - X ^ (3 * b))) * invOneSub 2 * invOneSub 3 := by
          rw [hsplit]
      _ = ((1 - X ^ (2 * a)) * invOneSub 2) * invOneSub 3 +
          X ^ (2 * a) * ((1 - X ^ (3 * b)) * invOneSub 3) * invOneSub 2 := by ring
      _ = _ := by rw [ha, hb]
  rw [hid, map_add]
  refine add_nonneg ?_ ?_
  · apply coeff_nonneg_mul _ (invOneSub_nonneg 3) d
    intro k
    rw [map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
  · apply coeff_nonneg_mul _ (invOneSub_nonneg 2) d
    intro k
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [map_sum]
      apply Finset.sum_nonneg
      intro j _
      rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
    · rfl

lemma jizang_thm_9_1_nonneg_diff_A {k : ℕ} (hk : 3 ≤ k) (d : ℕ) :
    0 ≤ (X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      (invOneSub (k - 1) - X ^ 2 * invOneSub k)).coeff d := by
  have hk_split : invPoch 2 (k - 1) = invOneSub 2 * invOneSub 3 * invPoch 4 (k - 3) := by
    rw [show k - 1 = 2 + (k - 3) by omega, invPoch_add 2 2 (k - 3), show 2 + 2 = 4 by rfl]
    simp [invPoch, Finset.prod_range_succ, mul_assoc]
  have hgeom : invOneSub (k - 1) - X ^ 2 * invOneSub k =
      seriesSum fun i => X ^ (i * (k - 1)) * (1 - X ^ (i + 2)) := by
    rw [invOneSub_eq_geom (by omega : 1 ≤ k - 1), invOneSub_eq_geom (by omega : 1 ≤ k)]
    have hv : VanishAbove (fun i => (X : PS) ^ (i * k)) := fun i n hni => by
      rw [PowerSeries.coeff_X_pow]
      have hle : i ≤ i * k := Nat.le_mul_of_pos_right i (by omega)
      rw [if_neg (by omega)]
    rw [mul_seriesSum _ hv, ← seriesSum_sub]
    congr 1; funext i
    have hexp : (X : PS) ^ (i * (k - 1)) * X ^ (i + 2) = X ^ 2 * X ^ (i * k) := by
      rw [← pow_add, ← pow_add]; congr 1
      zify [show 1 ≤ k by omega]; ring
    rw [mul_sub, mul_one, hexp]
  have hv_i : VanishAbove (fun i =>
      X ^ (i * (k - 1)) * ((1 - X ^ (i + 2)) * invOneSub 2 * invOneSub 3)) := fun i n hni => by
    rw [PowerSeries.coeff_X_pow_mul']
    have hle : i ≤ i * (k - 1) := Nat.le_mul_of_pos_right i (by omega)
    rw [if_neg (by omega)]
  have heq : X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      (invOneSub (k - 1) - X ^ 2 * invOneSub k) =
      X ^ (k ^ 2 + 6 * k + 5) * invPoch 4 (k - 3) * invPoch 2 (k - 3) *
      seriesSum (fun i => X ^ (i * (k - 1)) * ((1 - X ^ (i + 2)) * invOneSub 2 * invOneSub 3)) := by
    have hv_g : VanishAbove (fun i => X ^ (i * (k - 1)) * (1 - X ^ (i + 2))) := fun i n hni => by
      rw [PowerSeries.coeff_X_pow_mul']
      have hle : i ≤ i * (k - 1) := Nat.le_mul_of_pos_right i (by omega)
      rw [if_neg (by omega)]
    rw [hk_split, hgeom]
    calc X ^ (k ^ 2 + 6 * k + 5) * (invOneSub 2 * invOneSub 3 * invPoch 4 (k - 3)) *
          invPoch 2 (k - 3) * seriesSum (fun i => X ^ (i * (k - 1)) * (1 - X ^ (i + 2)))
        = X ^ (k ^ 2 + 6 * k + 5) * invPoch 4 (k - 3) * invPoch 2 (k - 3) *
            ((invOneSub 2 * invOneSub 3) *
              seriesSum (fun i => X ^ (i * (k - 1)) * (1 - X ^ (i + 2)))) := by ring
      _ = _ := by
          rw [mul_seriesSum _ hv_g]
          congr 1; congr 1; funext i; ring
  rw [heq]
  apply coeff_nonneg_mul _ _ d
  · intro m
    apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k - 3)) m
    intro r
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 4 (k - 3)) r
  · intro m
    apply seriesSum_nonneg
    intro i t
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact one_sub_mul_invOneSub_2_3_nonneg (by omega : 2 ≤ i + 2) _
    · rfl

lemma jizang_thm_9_1_nonneg_diff_B {k : ℕ} (hk : 3 ≤ k) (d : ℕ) :
    0 ≤ (X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) * invOneSub (k + 1) *
      (invOneSub k - X ^ 8 * invOneSub (k + 1))).coeff d := by
  have h2 : invPoch 2 (k - 2) = invOneSub 2 * invPoch 3 (k - 3) := by
    have h := invPoch_succ' 2 (k - 3)
    rw [show k - 3 + 1 = k - 2 by omega, show 2 + 1 = 3 by rfl] at h
    exact h
  have h3 : invPoch 3 (k - 2) = invOneSub 3 * invPoch 4 (k - 3) := by
    have h := invPoch_succ' 3 (k - 3)
    rw [show k - 3 + 1 = k - 2 by omega, show 3 + 1 = 4 by rfl] at h
    exact h
  have hgeom : invOneSub k - X ^ 8 * invOneSub (k + 1) =
      seriesSum fun i => X ^ (i * k) * (1 - X ^ (i + 8)) := by
    rw [invOneSub_eq_geom (by omega : 1 ≤ k), invOneSub_eq_geom (by omega : 1 ≤ k + 1)]
    have hv : VanishAbove (fun i => (X : PS) ^ (i * (k + 1))) := fun i n hni => by
      rw [PowerSeries.coeff_X_pow]
      have hle : i ≤ i * (k + 1) := Nat.le_mul_of_pos_right i (by omega)
      rw [if_neg (by omega)]
    rw [mul_seriesSum _ hv, ← seriesSum_sub]
    congr 1; funext i
    have hexp : (X : PS) ^ (i * k) * X ^ (i + 8) = X ^ 8 * X ^ (i * (k + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [mul_sub, mul_one, hexp]
  have hv_g : VanishAbove (fun i => X ^ (i * k) * (1 - X ^ (i + 8))) := fun i n hni => by
    rw [PowerSeries.coeff_X_pow_mul']
    have hle : i ≤ i * k := Nat.le_mul_of_pos_right i (by omega)
    rw [if_neg (by omega)]
  have heq : X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) * invOneSub (k + 1) *
      (invOneSub k - X ^ 8 * invOneSub (k + 1)) =
      X ^ (k ^ 2 + 9 * k + 8) * invPoch 3 (k - 3) * invPoch 4 (k - 3) * invOneSub (k + 1) *
      seriesSum (fun i => X ^ (i * k) * ((1 - X ^ (i + 8)) * invOneSub 2 * invOneSub 3)) := by
    rw [h2, h3, hgeom]
    calc X ^ (k ^ 2 + 9 * k + 8) * (invOneSub 2 * invPoch 3 (k - 3)) *
          (invOneSub 3 * invPoch 4 (k - 3)) * invOneSub (k + 1) *
          seriesSum (fun i => X ^ (i * k) * (1 - X ^ (i + 8)))
        = X ^ (k ^ 2 + 9 * k + 8) * invPoch 3 (k - 3) * invPoch 4 (k - 3) * invOneSub (k + 1) *
            ((invOneSub 2 * invOneSub 3) * seriesSum (fun i => X ^ (i * k) * (1 - X ^ (i + 8)))) := by
          ring
      _ = _ := by
          rw [mul_seriesSum _ hv_g]
          congr 1; congr 1; funext i; ring
  rw [heq]
  apply coeff_nonneg_mul _ _ d
  · intro m
    apply coeff_nonneg_mul _ (invOneSub_nonneg (k + 1)) m
    intro r
    apply coeff_nonneg_mul _ (invPoch_nonneg 4 (k - 3)) r
    intro s
    apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
      (invPoch_nonneg 3 (k - 3)) s
  · intro m
    apply seriesSum_nonneg
    intro i t
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact one_sub_mul_invOneSub_2_3_nonneg (by omega : 2 ≤ i + 8) _
    · rfl

private lemma jizang_thm_9_1_h91 :
    M_series 0 - M_series 1 =
    1 - 2 * X + X ^ 3 + X ^ 4 - X ^ 7 + X ^ 10 * invOneSub 2 - X ^ 11 * invOneSub 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) +
    sumFrom 2 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) -
    sumFrom 1 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
  have h63 := jizang_thm_6_3 (m := 1) (le_refl 1)
  have hip21 : invPoch 2 1 = invOneSub 2 := by simp [invPoch]
  simp only [Nat.sub_self, pow_zero, pow_one, invPoch_zero, mul_one, sub_self,
    mul_zero, zero_mul, hip21] at h63
  rw [show 2 * 1 + 1 = 3 by rfl, show 2 * 1 + 2 = 4 by rfl, show 3 * 1 + 4 = 7 by rfl,
    show 3 * 1 + 7 = 10 by rfl, show 5 * 1 + 6 = 11 by rfl] at h63
  have hsA : (sumFrom 3 fun k => X ^ (k * (k + 1) + 2 * k + 1 - 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + 1 - 4)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) := by
    apply sumFrom_congr; intro k hk
    rw [show k * (k + 1) + 2 * k + 1 - 1 = k ^ 2 + 3 * k by
        have : 1 ≤ k * (k + 1) + 2 * k + 1 := by omega
        zify [this]; ring,
      show k + 1 - 4 = k - 3 by omega]
  have hsB : (sumFrom 2 fun k => X ^ (k * (k + 1) + 3 * k + 2 * 1 - 2) * invPoch 3 (k - 2) *
      invPoch 2 (k + 1 - 2)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) := by
    apply sumFrom_congr; intro k hk
    rw [show k * (k + 1) + 3 * k + 2 * 1 - 2 = k ^ 2 + 4 * k by
        have : 2 ≤ k * (k + 1) + 3 * k + 2 * 1 := by omega
        zify [this]; ring,
      show k + 1 - 2 = k - 1 by omega]
  have hsC : (sumFrom 1 fun k => X ^ (k * (k + 1) + 4 * k + 3 * 1) * invPoch 2 (k - 1) *
      invPoch 2 (k + 1 - 2)) =
      sumFrom 1 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
    apply sumFrom_congr; intro k hk
    rw [show k * (k + 1) + 4 * k + 3 * 1 = k ^ 2 + 5 * k + 3 by ring,
      show k + 1 - 2 = k - 1 by omega]
  have hsD : sumFrom 2 (fun _ : ℕ => (0 : PS)) = 0 := by
    unfold sumFrom; ext n; simp [coeff_seriesSum]
  rw [h63, hsA, hsB, hsC, hsD, add_zero]
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) = sA
  generalize (sumFrom 2 fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) = sB
  generalize (sumFrom 1 fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) = sC
  ring

private lemma jizang_thm_9_1_918 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 2)) -
    sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) = 0 := by
  have hsh : sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 2)) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 2) ^ 2 + 6 * (j + 2) + 5 = (j + 3) ^ 2 + 4 * (j + 3) by ring,
      show j + 2 - 1 = j + 3 - 2 by omega, show j + 2 - 2 = j + 3 - 3 by omega, mul_assoc, mul_assoc]
    congr 1; exact mul_comm _ _
  rw [hsh, sub_self]

private lemma jizang_thm_9_1_919 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k - 1) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) -
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) =
    X ^ 20 * invOneSub 2 := by
  have hsh : sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k - 1) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 3) ^ 2 + 4 * (j + 3) - 1 = (j + 2) ^ 2 + 6 * (j + 2) + 4 by
        have : 1 ≤ (j + 3) ^ 2 + 4 * (j + 3) := by omega
        zify [this]; ring,
      show j + 3 - 2 = j + 2 - 1 by omega, show j + 3 - 3 = j + 2 - 2 by omega]
  have hv : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 6 * (j + 2) + 4) * invPoch 2 (j + 2 - 1) * invPoch 2 (j + 2 - 2)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 6 * (k + 2) + 4 := by omega
      rw [if_neg (by omega)]
  have hsucc := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 6 * k + 4) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) 2 hv
  have hk2 : X ^ (2 ^ 2 + 6 * 2 + 4) * invPoch 2 (2 - 1) * invPoch 2 (2 - 2) =
      X ^ 20 * invOneSub 2 := by
    rw [show 2 ^ 2 + 6 * 2 + 4 = 20 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      show (2 : ℕ) - 2 = 0 by rfl, invPoch_zero, mul_one]
    simp [invPoch]
  rw [hsh, hsucc, hk2, add_sub_cancel_right]

private lemma jizang_thm_9_1_920 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 3) * invPoch 2 (k - 3)) -
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) =
    X ^ 18 + X ^ 28 * invOneSub 2 ^ 2 := by
  have hsh : sumFrom 3 (fun k => X ^ (k ^ 2 + 3 * k) * invPoch 2 (k - 3) * invPoch 2 (k - 3)) =
      sumFrom 1 (fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 3) ^ 2 + 3 * (j + 3) = (j + 1) ^ 2 + 7 * (j + 1) + 10 by ring,
      show j + 3 - 3 = j + 1 - 1 by omega]
  have hv1 : VanishAbove (fun j =>
      X ^ ((j + 1) ^ 2 + 7 * (j + 1) + 10) * invPoch 2 (j + 1 - 1) * invPoch 2 (j + 1 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 1) ^ 2 + 7 * (k + 1) + 10 := by omega
      rw [if_neg (by omega)]
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 7 * (j + 2) + 10) * invPoch 2 (j + 2 - 1) * invPoch 2 (j + 2 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 7 * (k + 2) + 10 := by omega
      rw [if_neg (by omega)]
  have hsucc1 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) 1 hv1
  have hsucc2 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) 2 hv2
  have hk1 : X ^ (1 ^ 2 + 7 * 1 + 10) * invPoch 2 (1 - 1) * invPoch 2 (1 - 1) = X ^ 18 := by
    simp
  have hk2 : X ^ (2 ^ 2 + 7 * 2 + 10) * invPoch 2 (2 - 1) * invPoch 2 (2 - 1) =
      X ^ 28 * invOneSub 2 ^ 2 := by
    rw [show 2 ^ 2 + 7 * 2 + 10 = 28 by rfl, show (2 : ℕ) - 1 = 1 by rfl]
    simp [invPoch, sq, mul_assoc]
  rw [hsh, hsucc1, hsucc2, hk1, hk2]
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 7 * k + 10) * invPoch 2 (k - 1) * invPoch 2 (k - 1)) = s
  ring

private lemma jizang_thm_9_1_921 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) -
    sumFrom 2 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) =
    - X ^ 17 * invOneSub 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) := by
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 5 * (j + 2) + 3) * invPoch 2 (j + 2 - 1) * invPoch 3 (j + 2 - 2)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 5 * (k + 2) + 3 := by omega
      rw [if_neg (by omega)]
  have hsucc2 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) 2 hv2
  have hk2 : X ^ (2 ^ 2 + 5 * 2 + 3) * invPoch 2 (2 - 1) * invPoch 3 (2 - 2) =
      X ^ 17 * invOneSub 2 := by
    rw [show 2 ^ 2 + 5 * 2 + 3 = 17 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      show (2 : ℕ) - 2 = 0 by rfl, invPoch_zero, mul_one]
    simp [invPoch]
  have hdiff : sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1)) -
      sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) := by
    rw [sumFrom_sub]
    apply sumFrom_congr; intro k hk
    have he : (X : PS) ^ (k ^ 2 + 5 * k + 3) = X ^ (k ^ 2 + 5 * k) * X ^ 3 := by
      rw [← pow_add]
    have hp : (1 - X ^ 3) * invPoch 3 (k - 2) = invPoch 4 (k - 3) := by
      have h := one_sub_mul_invPoch_left (by omega : 1 ≤ 3) (k - 3)
      rw [show k - 3 + 1 = k - 2 by omega, show 3 + 1 = 4 by rfl] at h
      exact h
    calc X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 1) -
          X ^ (k ^ 2 + 5 * k + 3) * invPoch 2 (k - 1) * invPoch 3 (k - 2)
        = X ^ (k ^ 2 + 5 * k) * ((1 - X ^ 3) * invPoch 3 (k - 2)) * invPoch 2 (k - 1) := by
          rw [he]; ring
      _ = _ := by rw [hp]
  rw [hsucc2, hk2, show ∀ A B C : PS, A - (B + C) = - B + (A - C) from fun A B C => by ring, hdiff,
    neg_mul]

private lemma jizang_thm_9_1_922 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) -
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)) =
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 2) * invOneSub 2 * invPoch 4 (k - 3) *
      invPoch 2 (k - 3)) := by
  rw [sumFrom_sub, sumFrom_add]
  apply sumFrom_congr; intro k hk
  have he5 : (X : PS) ^ (k ^ 2 + 5 * k + 5) = X ^ (k ^ 2 + 5 * k) * X ^ 5 := by rw [← pow_add]
  have he2 : (X : PS) ^ (k ^ 2 + 5 * k + 2) = X ^ (k ^ 2 + 5 * k) * X ^ 2 := by rw [← pow_add]
  have hp2 : (1 - X ^ 2) * invPoch 2 (k - 1) = invPoch 3 (k - 2) := by
    have h := one_sub_mul_invPoch_left (by omega : 1 ≤ 2) (k - 2)
    rw [show k - 2 + 1 = k - 1 by omega, show 2 + 1 = 3 by rfl] at h
    exact h
  have hp3 : (1 - X ^ 3) * invPoch 2 (k - 1) = invOneSub 2 * invPoch 4 (k - 3) := by
    have hk_split : invPoch 2 (k - 1) = invOneSub 2 * invOneSub 3 * invPoch 4 (k - 3) := by
      rw [show k - 1 = 2 + (k - 3) by omega, invPoch_add 2 2 (k - 3), show 2 + 2 = 4 by rfl]
      simp [invPoch, Finset.prod_range_succ, mul_assoc]
    calc (1 - X ^ 3) * invPoch 2 (k - 1)
        = invOneSub 2 * ((1 - X ^ 3) * invOneSub 3) * invPoch 4 (k - 3) := by
          rw [hk_split]; ring
      _ = invOneSub 2 * invPoch 4 (k - 3) := by
          rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 3), mul_one]
  calc X ^ (k ^ 2 + 5 * k) * invPoch 2 (k - 1) * invPoch 2 (k - 3) -
        X ^ (k ^ 2 + 5 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3)
      = X ^ (k ^ 2 + 5 * k) * ((1 - X ^ 2) * invPoch 2 (k - 1)) * invPoch 2 (k - 3) +
        (X ^ (k ^ 2 + 5 * k) * X ^ 2) * ((1 - X ^ 3) * invPoch 2 (k - 1)) *
          invPoch 2 (k - 3) := by rw [he5]; ring
    _ = _ := by rw [hp2, hp3, ← he2, ← mul_assoc]

private lemma jizang_thm_9_1_923 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) -
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      invOneSub k) =
    X ^ 21 * invOneSub 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      (invOneSub (k - 1) - X ^ 2 * invOneSub k)) := by
  have hsh : sumFrom 3 (fun k => X ^ (k ^ 2 + 4 * k) * invPoch 2 (k - 2) * invPoch 2 (k - 3)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 3) ^ 2 + 4 * (j + 3) = (j + 2) ^ 2 + 6 * (j + 2) + 5 by ring,
      show j + 3 - 2 = j + 2 - 1 by omega, show j + 3 - 3 = j + 2 - 2 by omega]
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 6 * (j + 2) + 5) * invPoch 2 (j + 2 - 1) * invPoch 2 (j + 2 - 2)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 6 * (k + 2) + 5 := by omega
      rw [if_neg (by omega)]
  have hsucc2 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 2)) 2 hv2
  have hk2 : X ^ (2 ^ 2 + 6 * 2 + 5) * invPoch 2 (2 - 1) * invPoch 2 (2 - 2) =
      X ^ 21 * invOneSub 2 := by
    rw [show 2 ^ 2 + 6 * 2 + 5 = 21 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
      show (2 : ℕ) - 2 = 0 by rfl, invPoch_zero, mul_one]
    simp [invPoch]
  have hdiff : sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) *
        invPoch 2 (k - 2)) -
      sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 7) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
        invOneSub k) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
        (invOneSub (k - 1) - X ^ 2 * invOneSub k)) := by
    rw [sumFrom_sub]
    apply sumFrom_congr; intro k hk
    have hsub : invPoch 2 (k - 2) = invPoch 2 (k - 3) * invOneSub (k - 1) := by
      have h := invPoch_succ 2 (k - 3)
      rw [show k - 3 + 1 = k - 2 by omega, show 2 + (k - 3) = k - 1 by omega] at h
      exact h
    have he : (X : PS) ^ (k ^ 2 + 6 * k + 7) = X ^ (k ^ 2 + 6 * k + 5) * X ^ 2 := by
      rw [← pow_add]
    rw [hsub, he]
    ring
  rw [hsh, hsucc2, hk2, add_sub_assoc, hdiff]

private lemma jizang_thm_9_1_924 :
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 1)) -
    sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
      invPoch 3 (k - 2)) =
    X ^ 24 * invOneSub 2 * invOneSub 3 - X ^ 38 * invOneSub 3 ^ 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
      invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1))) := by
  have hv3 : VanishAbove (fun j =>
      X ^ ((j + 3) ^ 2 + 5 * (j + 3)) * invPoch 3 (j + 3 - 3) * invPoch 2 (j + 3 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 3) ^ 2 + 5 * (k + 3) := by omega
      rw [if_neg (by omega)]
  have hsucc3 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 1)) 3 hv3
  have hk3 : X ^ (3 ^ 2 + 5 * 3) * invPoch 3 (3 - 3) * invPoch 2 (3 - 1) =
      X ^ 24 * invOneSub 2 * invOneSub 3 := by
    rw [show 3 ^ 2 + 5 * 3 = 24 by rfl, show (3 : ℕ) - 3 = 0 by rfl,
      show (3 : ℕ) - 1 = 2 by rfl, invPoch_zero, mul_one]
    simp [invPoch, Finset.prod_range_succ, mul_assoc]
  have hsh1 : sumFrom 4 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 3) * invPoch 2 (k - 1)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * invPoch 3 (k - 2) * invPoch 2 k) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 4) ^ 2 + 5 * (j + 4) = (j + 3) ^ 2 + 7 * (j + 3) + 6 by ring,
      show j + 4 - 3 = j + 3 - 2 by omega, show j + 4 - 1 = j + 3 by omega]
  have hstep : sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * invPoch 3 (k - 2) * invPoch 2 k) -
      sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) *
        invPoch 3 (k - 2)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 k * invPoch 3 (k - 2)) -
      sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 8) * invPoch 2 (k - 3) * invOneSub k *
        invPoch 3 (k - 2)) := by
    rw [sumFrom_sub, sumFrom_sub]
    apply sumFrom_congr; intro k hk
    have hk_inv : invPoch 2 k = invPoch 2 (k - 1) * invOneSub (k + 1) := by
      have h := invPoch_succ 2 (k - 1)
      rw [show k - 1 + 1 = k by omega, show 2 + (k - 1) = k + 1 by omega] at h
      exact h
    have hk_prev : (1 - X ^ (k - 1)) * invPoch 2 (k - 1) = invPoch 2 (k - 3) * invOneSub k := by
      have hk_succ : invPoch 2 (k - 1) = invPoch 2 (k - 2) * invOneSub k := by
        have h := invPoch_succ 2 (k - 2)
        rw [show k - 2 + 1 = k - 1 by omega, show 2 + (k - 2) = k by omega] at h
        exact h
      have h_drop : (1 - X ^ (k - 1)) * invPoch 2 (k - 2) = invPoch 2 (k - 3) := by
        have h := one_sub_mul_invPoch_right (by omega : 1 ≤ 2) (k - 3)
        rw [show 2 + (k - 3) = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at h
        exact h
      calc (1 - X ^ (k - 1)) * invPoch 2 (k - 1)
          = ((1 - X ^ (k - 1)) * invPoch 2 (k - 2)) * invOneSub k := by
            rw [hk_succ]; ring
        _ = invPoch 2 (k - 3) * invOneSub k := by rw [h_drop]
    have hdiff_id : invOneSub (k + 1) - (1 + X ^ 2) =
        X ^ (2 * k + 2) * invOneSub (k + 1) - X ^ 2 * (1 - X ^ (k - 1)) := by
      have hmul : (1 - X ^ (k + 1)) * (invOneSub (k + 1) - (1 + X ^ 2)) =
          (1 - X ^ (k + 1)) * (X ^ (2 * k + 2) * invOneSub (k + 1) - X ^ 2 * (1 - X ^ (k - 1))) := by
        have hpow2 : (X : PS) ^ (k + 1) = X ^ 2 * X ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow3 : (X : PS) ^ (2 * k + 2) = X ^ (k + 1) * X ^ (k + 1) := by
          rw [← pow_add]; congr 1; ring
        have h1 : (1 - X ^ (k + 1)) * (invOneSub (k + 1) - (1 + X ^ 2)) =
            1 - (1 - X ^ (k + 1)) * (1 + X ^ 2) := by
          rw [mul_sub, one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ k + 1)]
        have h2 : (1 - X ^ (k + 1)) *
            (X ^ (2 * k + 2) * invOneSub (k + 1) - X ^ 2 * (1 - X ^ (k - 1))) =
            X ^ (2 * k + 2) - (1 - X ^ (k + 1)) * X ^ 2 * (1 - X ^ (k - 1)) := by
          calc (1 - X ^ (k + 1)) *
                (X ^ (2 * k + 2) * invOneSub (k + 1) - X ^ 2 * (1 - X ^ (k - 1)))
              = X ^ (2 * k + 2) * ((1 - X ^ (k + 1)) * invOneSub (k + 1)) -
                (1 - X ^ (k + 1)) * X ^ 2 * (1 - X ^ (k - 1)) := by ring
            _ = _ := by rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ k + 1), mul_one]
        rw [h1, h2, hpow3, hpow2]
        generalize (X : PS) ^ (k - 1) = u
        ring
      calc invOneSub (k + 1) - (1 + X ^ 2)
          = invOneSub (k + 1) * ((1 - X ^ (k + 1)) * (invOneSub (k + 1) - (1 + X ^ 2))) := by
            rw [← mul_assoc, invOneSub_mul_one_sub_X_pow (by omega : 1 ≤ k + 1), one_mul]
        _ = invOneSub (k + 1) * ((1 - X ^ (k + 1)) *
              (X ^ (2 * k + 2) * invOneSub (k + 1) - X ^ 2 * (1 - X ^ (k - 1)))) := by
            rw [hmul]
        _ = _ := by
            rw [← mul_assoc, invOneSub_mul_one_sub_X_pow (by omega : 1 ≤ k + 1), one_mul]
    have he1 : (X : PS) ^ (k ^ 2 + 7 * k + 6) * X ^ (2 * k + 2) = X ^ (k ^ 2 + 9 * k + 8) := by
      rw [← pow_add]; congr 1; ring
    have he2 : (X : PS) ^ (k ^ 2 + 7 * k + 6) * X ^ 2 = X ^ (k ^ 2 + 7 * k + 8) := by
      rw [← pow_add]
    calc X ^ (k ^ 2 + 7 * k + 6) * invPoch 3 (k - 2) * invPoch 2 k -
          X ^ (k ^ 2 + 7 * k + 6) * (1 + X ^ 2) * invPoch 2 (k - 1) * invPoch 3 (k - 2)
        = X ^ (k ^ 2 + 7 * k + 6) * invPoch 2 (k - 1) * invPoch 3 (k - 2) *
            (invOneSub (k + 1) - (1 + X ^ 2)) := by
          rw [hk_inv]; ring
      _ = (X ^ (k ^ 2 + 7 * k + 6) * X ^ (2 * k + 2)) *
            (invPoch 2 (k - 1) * invOneSub (k + 1)) * invPoch 3 (k - 2) -
          (X ^ (k ^ 2 + 7 * k + 6) * X ^ 2) * ((1 - X ^ (k - 1)) * invPoch 2 (k - 1)) *
            invPoch 3 (k - 2) := by
          rw [hdiff_id]; ring
      _ = _ := by
          rw [he1, ← hk_inv, he2, hk_prev, ← mul_assoc (X ^ (k ^ 2 + 7 * k + 8))]
  have hsh2 : sumFrom 3 (fun k => X ^ (k ^ 2 + 7 * k + 8) * invPoch 2 (k - 3) * invOneSub k *
        invPoch 3 (k - 2)) =
      sumFrom 2 (fun k => X ^ (k ^ 2 + 9 * k + 16) * invPoch 2 (k - 2) * invOneSub (k + 1) *
        invPoch 3 (k - 1)) := by
    unfold sumFrom
    refine congrArg seriesSum (funext fun j => ?_)
    dsimp only
    rw [show (j + 3) ^ 2 + 7 * (j + 3) + 8 = (j + 2) ^ 2 + 9 * (j + 2) + 16 by ring,
      show j + 3 - 3 = j + 2 - 2 by omega, show j + 3 = j + 2 + 1 by omega,
      show j + 3 - 2 = j + 2 - 1 by omega]
  have hv2 : VanishAbove (fun j =>
      X ^ ((j + 2) ^ 2 + 9 * (j + 2) + 16) * invPoch 2 (j + 2 - 2) * invOneSub (j + 2 + 1) *
        invPoch 3 (j + 2 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 2) ^ 2 + 9 * (k + 2) + 16 := by omega
      rw [if_neg (by omega)]
  have hsucc2 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 9 * k + 16) * invPoch 2 (k - 2) * invOneSub (k + 1) *
      invPoch 3 (k - 1)) 2 hv2
  have hfin : sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 k * invPoch 3 (k - 2)) -
      sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 16) * invPoch 2 (k - 2) * invOneSub (k + 1) *
        invPoch 3 (k - 1)) =
      sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
        invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1))) := by
    rw [sumFrom_sub]
    apply sumFrom_congr; intro k hk
    have h2 : invPoch 2 k = invPoch 2 (k - 2) * invOneSub k * invOneSub (k + 1) := by
      have h1' := invPoch_succ 2 (k - 1)
      rw [show k - 1 + 1 = k by omega, show 2 + (k - 1) = k + 1 by omega] at h1'
      have h2' := invPoch_succ 2 (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 2 + (k - 2) = k by omega] at h2'
      rw [h1', h2']
    have h3 : invPoch 3 (k - 1) = invPoch 3 (k - 2) * invOneSub (k + 1) := by
      have h := invPoch_succ 3 (k - 2)
      rw [show k - 2 + 1 = k - 1 by omega, show 3 + (k - 2) = k + 1 by omega] at h
      exact h
    have he : (X : PS) ^ (k ^ 2 + 9 * k + 16) = X ^ (k ^ 2 + 9 * k + 8) * X ^ 8 := by
      rw [← pow_add]
    rw [h2, h3, he]
    ring
  have hk2 : X ^ (2 ^ 2 + 9 * 2 + 16) * invPoch 2 (2 - 2) * invOneSub (2 + 1) *
      invPoch 3 (2 - 1) = X ^ 38 * invOneSub 3 ^ 2 := by
    rw [show 2 ^ 2 + 9 * 2 + 16 = 38 by rfl, show (2 : ℕ) - 2 = 0 by rfl,
      show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) - 1 = 1 by rfl, invPoch_zero, mul_one]
    simp [invPoch, sq, mul_assoc]
  rw [hsucc3, hk3, hsh1, add_sub_assoc, hstep, hsh2, hsucc2, hk2]
  rw [show ∀ A B C : PS, A - (B + C) = - B + (A - C) from fun A B C => by ring, hfin]
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
      invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1))) = s
  ring

private lemma jizang_thm_9_1_alg
    {c1 c2 u0 t1 t2 t3 t4 t5 t6 t7 u1 u2 u3 u4 u5 u6 u7 r1 r2 r3 r4 r5 r6 r7 : PS}
    (h1 : t5 - u4 = r1)
    (h2 : t2 - u3 = r2)
    (h3 : t1 - u7 = r3)
    (h4 : t6 - u1 = r4)
    (h5 : t4 - u2 = r5)
    (h6 : t3 - u5 = r6)
    (h7 : t7 - u6 = r7) :
    c1 + (t1 + t2 + t3 + t4) + (c2 + t5 + t6 + t7) -
      (u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7) =
    c1 + c2 - u0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 := by
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  ring

lemma jizang_thm_9_1 :
    M_series 0 - M_series 1 =
    1 - 2 * X + X ^ 3 + X ^ 4 - X ^ 7 - X ^ 9 + X ^ 18 +
    X ^ 10 * invOneSub 2 - X ^ 11 * invOneSub 2 + X ^ 12 * invOneSub 2 -
    X ^ 17 * invOneSub 2 - X ^ 19 * invOneSub 2 + X ^ 20 * invOneSub 2 +
    X ^ 21 * invOneSub 2 - X ^ 23 * invOneSub 2 ^ 2 +
    X ^ 24 * invOneSub 2 * invOneSub 3 + X ^ 28 * invOneSub 2 ^ 2 -
    X ^ 38 * invOneSub 3 ^ 2 +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 2) * invOneSub 2 * invPoch 4 (k - 3) *
      invPoch 2 (k - 3)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      (invOneSub (k - 1) - X ^ 2 * invOneSub k)) +
    sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
      invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1))) := by
  rw [jizang_thm_9_1_h91, jizang_lemma_9_2, jizang_lemma_9_3, jizang_lemma_9_4]
  have halg := jizang_thm_9_1_alg
    (c1 := 1 - 2 * X + X ^ 3 + X ^ 4 - X ^ 7 + X ^ 10 * invOneSub 2 - X ^ 11 * invOneSub 2)
    (c2 := X ^ 12 * invOneSub 2)
    (u0 := X ^ 9 + X ^ 19 * invOneSub 2 + X ^ 23 * invOneSub 2 ^ 2)
    jizang_thm_9_1_918 jizang_thm_9_1_919 jizang_thm_9_1_920
    jizang_thm_9_1_921 jizang_thm_9_1_922 jizang_thm_9_1_923 jizang_thm_9_1_924
  rw [halg]
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) = s1
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 3)) = s2
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 5 * k + 2) * invOneSub 2 * invPoch 4 (k - 3) * invPoch 2 (k - 3)) = s3
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) * (invOneSub (k - 1) - X ^ 2 * invOneSub k)) = s4
  generalize (sumFrom 3 fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) * invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1))) = s5
  ring

private lemma coeff_X_pow_mul_invOneSub_le (e r N : ℕ) :
    (X ^ e * invOneSub r).coeff N ≤ 1 := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [coeff_invOneSub]
    split_ifs <;> omega
  · omega

private lemma coeff_invOneSub_sq_le {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (invOneSub r ^ 2).coeff m ≤ (m / r + 1 : ℤ) := by
  rw [sq, PowerSeries.coeff_mul]
  let T : Finset (ℕ × ℕ) := (Finset.range (m / r + 1)).image (fun k => (r * k, m - r * k))
  have hr0 : r ≠ 0 := by omega
  have hterm : ∀ p ∈ HasAntidiagonal.antidiagonal m,
      (invOneSub r).coeff p.1 * (invOneSub r).coeff p.2 ≤ if p ∈ T then (1 : ℤ) else 0 := by
    intro p hp
    have hsum : p.1 + p.2 = m := HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hdvd : r ∣ p.1
    · rcases hdvd with ⟨k, hk⟩
      have hkm : r * k ≤ m := by omega
      have hdiv : k ≤ m / r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hkm)
      have hpT : p ∈ T := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by
        ext <;> simp [hk, show p.2 = m - r * k by omega]⟩
      rw [if_pos hpT]
      have hc1 : (invOneSub r).coeff p.1 ≤ 1 := by rw [coeff_invOneSub]; split_ifs <;> omega
      have hc2 : (invOneSub r).coeff p.2 ≤ 1 := by rw [coeff_invOneSub]; split_ifs <;> omega
      have hnn2 : 0 ≤ (invOneSub r).coeff p.2 := invOneSub_nonneg r p.2
      nlinarith
    · rw [coeff_invOneSub, if_neg hr0, if_neg hdvd, zero_mul]
      split_ifs <;> omega
  have hsum_le : (invOneSub r * invOneSub r).coeff m ≤
      ∑ p ∈ HasAntidiagonal.antidiagonal m, (if p ∈ T then (1 : ℤ) else 0) := by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_le_sum hterm
  rw [PowerSeries.coeff_mul] at hsum_le
  have hcard : ∑ p ∈ HasAntidiagonal.antidiagonal m, (if p ∈ T then (1 : ℤ) else 0) =
      ((HasAntidiagonal.antidiagonal m ∩ T).card : ℤ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle1 : (HasAntidiagonal.antidiagonal m ∩ T).card ≤ T.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hle2 : T.card ≤ (Finset.range (m / r + 1)).card := Finset.card_image_le
  have hle3 : (Finset.range (m / r + 1)).card = m / r + 1 := Finset.card_range _
  omega

private lemma coeff_invPoch_two_three_ge (m : ℕ) :
    (((m - 3) / 12 * ((m - 3) / 8) : ℕ) : ℤ) ≤ (invPoch 2 3).coeff m := by
  by_cases hm3 : m < 3
  · rw [show (m - 3) / 12 = 0 by omega, zero_mul, Nat.cast_zero]
    exact invPoch_nonneg 2 3 m
  · have hprod : invPoch 2 3 = (invOneSub 2 * invOneSub 3) * invOneSub 4 := by
      simp [invPoch, Finset.prod_range_succ, mul_assoc]
    rw [hprod, PowerSeries.coeff_mul]
    let B : Finset ℕ := Finset.range ((m - 3) / 8)
    let A : Finset ℕ := Finset.range ((m - 3) / 12)
    let phi : ℕ → ℕ × ℕ := fun c => (m - 4 * c, 4 * c)
    have hBsub : B.image phi ⊆ HasAntidiagonal.antidiagonal m := by
      rw [Finset.image_subset_iff]
      intro c hc
      have hc' : c < (m - 3) / 8 := Finset.mem_range.mp hc
      have h8 := Nat.mul_div_le (m - 3) 8
      have h8c : 8 * (c + 1) ≤ m - 3 := le_trans (Nat.mul_le_mul_left 8 hc') h8
      have h4c : 4 * c ≤ m := by omega
      dsimp [phi]
      exact HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    have hnn_outer : ∀ p ∈ HasAntidiagonal.antidiagonal m,
        0 ≤ (invOneSub 2 * invOneSub 3).coeff p.1 * (invOneSub 4).coeff p.2 :=
      fun p _ => mul_nonneg (coeff_nonneg_mul (invOneSub_nonneg 2) (invOneSub_nonneg 3) p.1)
        (invOneSub_nonneg 4 p.2)
    have hstep1 : ∑ c ∈ B, (invOneSub 2 * invOneSub 3).coeff (m - 4 * c) ≤
        ∑ p ∈ HasAntidiagonal.antidiagonal m,
          (invOneSub 2 * invOneSub 3).coeff p.1 * (invOneSub 4).coeff p.2 := by
      have hinj : Set.InjOn phi B := fun c1 _ c2 _ h => by
        have := congrArg Prod.snd h
        dsimp [phi] at this
        omega
      have himg : ∑ p ∈ B.image phi,
            (invOneSub 2 * invOneSub 3).coeff p.1 * (invOneSub 4).coeff p.2 =
          ∑ c ∈ B, (invOneSub 2 * invOneSub 3).coeff (m - 4 * c) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [phi]
        rw [coeff_invOneSub]
        simp [dvd_mul_right]
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun p hp _ => hnn_outer p hp)
    have hstep2 : ∀ c ∈ B, (((m - 3) / 12 : ℕ) : ℤ) ≤
        (invOneSub 2 * invOneSub 3).coeff (m - 4 * c) := by
      intro c hc
      have hc' : c < (m - 3) / 8 := Finset.mem_range.mp hc
      have h8 := Nat.mul_div_le (m - 3) 8
      have h12 := Nat.mul_div_le (m - 3) 12
      have h8c : 8 * (c + 1) ≤ m - 3 := le_trans (Nat.mul_le_mul_left 8 hc') h8
      let k : ℕ := m - 4 * c
      let psi : ℕ → ℕ × ℕ := fun d => (k - 3 * (2 * d + k % 2), 3 * (2 * d + k % 2))
      have hAsub : A.image psi ⊆ HasAntidiagonal.antidiagonal k := by
        rw [Finset.image_subset_iff]
        intro d hd
        have hd' : d < (m - 3) / 12 := Finset.mem_range.mp hd
        have h12d : 12 * (d + 1) ≤ m - 3 := le_trans (Nat.mul_le_mul_left 12 hd') h12
        have hle : 3 * (2 * d + k % 2) ≤ k := by omega
        dsimp [psi]
        exact HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      have hnn_inner : ∀ q ∈ HasAntidiagonal.antidiagonal k,
          0 ≤ (invOneSub 2).coeff q.1 * (invOneSub 3).coeff q.2 :=
        fun q _ => mul_nonneg (invOneSub_nonneg 2 q.1) (invOneSub_nonneg 3 q.2)
      have hinj2 : Set.InjOn psi A := fun d1 _ d2 _ h => by
        have := congrArg Prod.snd h
        dsimp [psi] at this
        omega
      have himg2 : ∑ q ∈ A.image psi, (invOneSub 2).coeff q.1 * (invOneSub 3).coeff q.2 =
          ∑ _d ∈ A, (1 : ℤ) := by
        rw [Finset.sum_image hinj2]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' : d < (m - 3) / 12 := Finset.mem_range.mp hd
        dsimp [psi]
        have hdvd2 : 2 ∣ k - 3 * (2 * d + k % 2) := ⟨(k - 3 * (2 * d + k % 2)) / 2, by omega⟩
        have hdvd3 : 3 ∣ 3 * (2 * d + k % 2) := dvd_mul_right 3 _
        rw [coeff_invOneSub, coeff_invOneSub]
        simp [hdvd2, hdvd3]
      have hsum_A : ∑ _d ∈ A, (1 : ℤ) = (((m - 3) / 12 : ℕ) : ℤ) := by
        simp [A]
      rw [← hsum_A, ← himg2]
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun q hq _ => hnn_inner q hq)
    have hstep3 : (((m - 3) / 12 * ((m - 3) / 8) : ℕ) : ℤ) ≤
        ∑ c ∈ B, (invOneSub 2 * invOneSub 3).coeff (m - 4 * c) := by
      have hconst : ∑ _c ∈ B, (((m - 3) / 12 : ℕ) : ℤ) =
          (((m - 3) / 12 * ((m - 3) / 8) : ℕ) : ℤ) := by
        simp [B, mul_comm]
      rw [← hconst]
      exact Finset.sum_le_sum hstep2
    exact le_trans hstep3 hstep1

private lemma coeff_nonneg_diff_9_1_tail (N : ℕ) :
    0 ≤ (sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
      (invOneSub (k - 1) - X ^ 2 * invOneSub k))).coeff N ∧
    0 ≤ (sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
      invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1)))).coeff N :=
  ⟨sumFrom_nonneg 3 _ (fun _ hk => jizang_thm_9_1_nonneg_diff_A hk) N,
   sumFrom_nonneg 3 _ (fun _ hk => jizang_thm_9_1_nonneg_diff_B hk) N⟩

private lemma M0_sub_M1_nonneg_ge_161 {N : ℕ} (hN : 161 ≤ N) :
    0 ≤ (M_series 0 - M_series 1).coeff N := by
  have hv3 : VanishAbove (fun j =>
      X ^ ((j + 3) ^ 2 + 5 * (j + 3)) * invPoch 4 (j + 3 - 3) * invPoch 2 (j + 3 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 3) ^ 2 + 5 * (k + 3) := by omega
      rw [if_neg (by omega)]
  have hv4 : VanishAbove (fun j =>
      X ^ ((j + 4) ^ 2 + 5 * (j + 4)) * invPoch 4 (j + 4 - 3) * invPoch 2 (j + 4 - 1)) :=
    fun k d hdk => by
      dsimp only; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      have hle : k ≤ (k + 4) ^ 2 + 5 * (k + 4) := by omega
      rw [if_neg (by omega)]
  have hs1_3 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) 3 hv3
  have hs1_4 := sumFrom_succ
    (f := fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) 4 hv4
  have hk3 : X ^ (3 ^ 2 + 5 * 3) * invPoch 4 (3 - 3) * invPoch 2 (3 - 1) =
      X ^ 24 * invPoch 2 2 := by
    rw [show 3 ^ 2 + 5 * 3 = 24 by rfl, show (3 : ℕ) - 3 = 0 by rfl,
      show (3 : ℕ) - 1 = 2 by rfl, invPoch_zero, mul_one]
  have hk4 : X ^ (4 ^ 2 + 5 * 4) * invPoch 4 (4 - 3) * invPoch 2 (4 - 1) =
      X ^ 36 * invPoch 2 3 + X ^ 40 * invOneSub 4 * invPoch 2 3 := by
    have h41 : invPoch 4 1 = invOneSub 4 := by simp [invPoch]
    rw [show 4 ^ 2 + 5 * 4 = 36 by rfl, show (4 : ℕ) - 3 = 1 by rfl,
      show (4 : ℕ) - 1 = 3 by rfl, h41]
    nth_rw 1 [invOneSub_eq_one_add (by omega : 1 ≤ 4)]
    have he40 : (X : PS) ^ 36 * X ^ 4 = X ^ 40 := by rw [← pow_add]
    rw [mul_add, mul_one, add_mul]
    rw [show X ^ 36 * (X ^ 4 * invOneSub 4) * invPoch 2 3 =
        (X ^ 36 * X ^ 4) * invOneSub 4 * invPoch 2 3 by
      generalize invOneSub 4 = a; generalize invPoch 2 3 = b; ring, he40]
  have hs1_split : sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) =
      X ^ 24 * invPoch 2 2 + X ^ 36 * invPoch 2 3 + X ^ 40 * invOneSub 4 * invPoch 2 3 +
      sumFrom 5 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1)) := by
    rw [hs1_3, hs1_4, hk3, hk4]; ring
  rw [jizang_thm_9_1, hs1_split]
  have hpoly0 : (1 - 2 * X + X ^ 3 + X ^ 4 - X ^ 7 - X ^ 9 + X ^ 18 : PS).coeff N = 0 := by
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, two_mul,
      PowerSeries.coeff_X]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have hnn_xp : ∀ e r : ℕ, 0 ≤ (X ^ e * invOneSub r).coeff N := fun e r => by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact invOneSub_nonneg r _
    · rfl
  have hnn_10 := hnn_xp 10 2
  have hnn_12 := hnn_xp 12 2
  have hnn_20 := hnn_xp 20 2
  have hnn_21 := hnn_xp 21 2
  have hnn_24a : 0 ≤ (X ^ 24 * invOneSub 2 * invOneSub 3).coeff N := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact coeff_nonneg_mul (invOneSub_nonneg 2) (invOneSub_nonneg 3) _
    · rfl
  have hnn_28 : 0 ≤ (X ^ 28 * invOneSub 2 ^ 2).coeff N := by
    rw [PowerSeries.coeff_X_pow_mul', sq]
    split_ifs
    · exact coeff_nonneg_mul (invOneSub_nonneg 2) (invOneSub_nonneg 2) _
    · rfl
  have hnn_24b : 0 ≤ (X ^ 24 * invPoch 2 2).coeff N := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact invPoch_nonneg 2 2 _
    · rfl
  have hnn_40 : 0 ≤ (X ^ 40 * invOneSub 4 * invPoch 2 3).coeff N := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact coeff_nonneg_mul (invOneSub_nonneg 4) (invPoch_nonneg 2 3) _
    · rfl
  have hnn_s1_tail : 0 ≤ (sumFrom 5 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) *
      invPoch 2 (k - 1))).coeff N :=
    sumFrom_nonneg 5 _ (fun k _ d => by
      apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k - 1)) d
      intro r
      apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
        (invPoch_nonneg 4 (k - 3)) r) N
  have hnn_s2 : 0 ≤ (sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) *
      invPoch 2 (k - 3))).coeff N :=
    sumFrom_nonneg 3 _ (fun k _ d => by
      apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k - 3)) d
      intro r
      apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
        (invPoch_nonneg 3 (k - 2)) r) N
  have hnn_s3 : 0 ≤ (sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 2) * invOneSub 2 * invPoch 4 (k - 3) *
      invPoch 2 (k - 3))).coeff N :=
    sumFrom_nonneg 3 _ (fun k _ d => by
      apply coeff_nonneg_mul _ (invPoch_nonneg 2 (k - 3)) d
      intro r
      apply coeff_nonneg_mul _ (invPoch_nonneg 4 (k - 3)) r
      intro s
      apply coeff_nonneg_mul (fun t => by rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num)
        (invOneSub_nonneg 2) s) N
  have hnn_s45 := coeff_nonneg_diff_9_1_tail N
  have hcore :
      (X ^ 36 * invPoch 2 3).coeff N - (X ^ 11 * invOneSub 2).coeff N -
      (X ^ 17 * invOneSub 2).coeff N - (X ^ 19 * invOneSub 2).coeff N -
      (X ^ 23 * invOneSub 2 ^ 2).coeff N - (X ^ 38 * invOneSub 3 ^ 2).coeff N ≤
      (1 - 2 * X + X ^ 3 + X ^ 4 - X ^ 7 - X ^ 9 + X ^ 18 +
        X ^ 10 * invOneSub 2 - X ^ 11 * invOneSub 2 + X ^ 12 * invOneSub 2 -
        X ^ 17 * invOneSub 2 - X ^ 19 * invOneSub 2 + X ^ 20 * invOneSub 2 +
        X ^ 21 * invOneSub 2 - X ^ 23 * invOneSub 2 ^ 2 +
        X ^ 24 * invOneSub 2 * invOneSub 3 + X ^ 28 * invOneSub 2 ^ 2 -
        X ^ 38 * invOneSub 3 ^ 2 +
        (X ^ 24 * invPoch 2 2 + X ^ 36 * invPoch 2 3 + X ^ 40 * invOneSub 4 * invPoch 2 3 +
          sumFrom 5 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 4 (k - 3) * invPoch 2 (k - 1))) +
        sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k) * invPoch 3 (k - 2) * invPoch 2 (k - 3)) +
        sumFrom 3 (fun k => X ^ (k ^ 2 + 5 * k + 2) * invOneSub 2 * invPoch 4 (k - 3) *
          invPoch 2 (k - 3)) +
        sumFrom 3 (fun k => X ^ (k ^ 2 + 6 * k + 5) * invPoch 2 (k - 1) * invPoch 2 (k - 3) *
          (invOneSub (k - 1) - X ^ 2 * invOneSub k)) +
        sumFrom 3 (fun k => X ^ (k ^ 2 + 9 * k + 8) * invPoch 2 (k - 2) * invPoch 3 (k - 2) *
          invOneSub (k + 1) * (invOneSub k - X ^ 8 * invOneSub (k + 1)))).coeff N := by
    simp only [map_add, map_sub] at hpoly0 ⊢
    linarith [hnn_s45.1, hnn_s45.2]
  have hneg11 : (X ^ 11 * invOneSub 2).coeff N ≤ 1 := coeff_X_pow_mul_invOneSub_le 11 2 N
  have hneg17 : (X ^ 17 * invOneSub 2).coeff N ≤ 1 := coeff_X_pow_mul_invOneSub_le 17 2 N
  have hneg19 : (X ^ 19 * invOneSub 2).coeff N ≤ 1 := coeff_X_pow_mul_invOneSub_le 19 2 N
  have hneg23 : (X ^ 23 * invOneSub 2 ^ 2).coeff N ≤ (N / 2 + 1 : ℤ) := by
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    have h := coeff_invOneSub_sq_le (by omega : 1 ≤ 2) (N - 23)
    have hdiv : (N - 23) / 2 ≤ N / 2 := Nat.div_le_div_right (by omega)
    omega
  have hneg38 : (X ^ 38 * invOneSub 3 ^ 2).coeff N ≤ (N / 3 + 1 : ℤ) := by
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    have h := coeff_invOneSub_sq_le (by omega : 1 ≤ 3) (N - 38)
    have hdiv : (N - 38) / 3 ≤ N / 3 := Nat.div_le_div_right (by omega)
    omega
  have hpos36 : (((N - 39) / 12 * ((N - 39) / 8) : ℕ) : ℤ) ≤ (X ^ 36 * invPoch 2 3).coeff N := by
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    simpa [show N - 36 - 3 = N - 39 by omega] using coeff_invPoch_two_three_ge (N - 36)
  have harith : 5 + N / 2 + N / 3 ≤ ((N - 39) / 12) * ((N - 39) / 8) := by
    let a : ℕ := (N - 39) / 12
    let b : ℕ := (N - 39) / 8
    have ha10 : 10 ≤ a := by dsimp [a]; omega
    have hb15 : 15 ≤ b := by dsimp [b]; omega
    have hNup : N ≤ 12 * a + 50 := by dsimp [a]; omega
    have h23 : 5 + N / 2 + N / 3 ≤ 10 * a + 46 := by omega
    have hprod : 10 * a + 46 ≤ b * a := by nlinarith
    calc 5 + N / 2 + N / 3 ≤ 10 * a + 46 := h23
      _ ≤ b * a := hprod
      _ = a * b := Nat.mul_comm b a
  have harithZ : (5 + (N / 2 : ℤ) + (N / 3 : ℤ)) ≤
      (((N - 39) / 12 * ((N - 39) / 8) : ℕ) : ℤ) := by
    exact_mod_cast harith
  linarith

/-! ### Part 7c: Finite certificates (n = 0, N <= 160) via Euler pentagonal theorem -/

private def euler160Sparse : List (ℕ × ℤ) :=
  [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (12, -1), (15, -1), (22, 1), (26, 1),
    (35, -1), (40, -1), (51, 1), (57, 1), (70, -1), (77, -1), (92, 1), (100, 1),
    (117, -1), (126, -1), (145, 1), (155, 1)]

private def euler160Full : List (ℤ × ℕ × ℤ) :=
  [(-10, 155, 1), (-9, 126, -1), (-8, 100, 1), (-7, 77, -1), (-6, 57, 1),
    (-5, 40, -1), (-4, 26, 1), (-3, 15, -1), (-2, 7, 1), (-1, 2, -1), (0, 0, 1),
    (1, 1, -1), (2, 5, 1), (3, 12, -1), (4, 22, 1), (5, 35, -1), (6, 51, 1),
    (7, 70, -1), (8, 92, 1), (9, 117, -1), (10, 145, 1)]

private def f0160List : List ℤ :=
  [1, -3, 1, 3, 0, -1, -3, 0, 0, 1, 3, 0, 0, 0, -1, -3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0,
    -1, -3, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0]

private def k0Sparse : List (ℕ × ℤ) :=
  [(0, 1), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 5), (7, 6), (8, 6), (9, 6),
    (10, 6), (11, 6), (12, 5), (13, 5), (14, 4), (15, 3), (16, 2), (17, 1), (18, 1)]

private def pk178List : List ℤ :=
  [1, -1, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 1, 1, 4, 5, 9, 7, 11, 12, 14, 16, 20, 22,
    27, 30, 37, 41, 52, 60, 76, 88, 110, 128, 156, 179, 215, 246, 292, 332, 392, 448, 526,
    602, 705, 809, 946, 1084, 1264, 1449, 1683, 1927, 2230, 2550, 2941, 3357, 3861, 4400,
    5048, 5743, 6573, 7472, 8531, 9685, 11038, 12516, 14240, 16126, 18316, 20718, 23494,
    26544, 30051, 33915, 38337, 43215, 48782, 54923, 61913, 69629, 78384, 88059, 99004,
    111102, 124758, 139859, 156866, 175668, 196809, 220180, 246406, 275402, 307876,
    343780, 383927, 428298, 477846, 532588, 593629, 661049, 736129, 819026, 911220,
    1012979, 1126013, 1250724, 1389105, 1541699, 1710848, 1897292, 2103746, 2331204,
    2582831, 2859927, 3166182, 3503271, 3875505, 4285010, 4736834, 5233639, 5781345,
    6383286, 7046360, 7774733, 8576484, 9456735, 10424966, 11487455, 12655315, 13936228,
    15343215, 16885628, 18578725, 20433882, 22468957, 24697719, 27141127, 29815755,
    32746200, 35952398, 39463172, 43302478, 47504075, 52096651, 57119794, 62607791,
    68607003, 75158335, 82316132, 90129065, 98660790, 107969183, 118128739, 129208183,
    141294704, 154469717, 168835275, 184487712, 201546378, 213839785, 227196611,
    235476255, 238129675, 234736243, 224654389, 213663413, 195323417, 175303641,
    153437224, 129578423, 103532123, 81410248, 57295320, 37256497, 21738798, 11077200,
    5791545]

private def r0List : List ℤ :=
  [1, -1, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, -1, 1]

private def p160List : List ℤ :=
  [1, -2, 0, 1, 1, 0, 0, -1, 0, -1, 1, -1, 2, -1, 2, -1, 2, -2, 3, -3, 3, -2, 3, -3, 6,
    -4, 6, -2, 7, -4, 11, -5, 12, -3, 13, -4, 20, -6, 22, -1, 27, -3, 37, -1, 44, 6, 52,
    9, 72, 13, 85, 29, 105, 38, 137, 55, 167, 84, 206, 113, 268, 149, 327, 215, 408, 278,
    519, 366, 644, 492, 800, 634, 1014, 817, 1254, 1073, 1560, 1363, 1960, 1739, 2430,
    2230, 3012, 2819, 3765, 3553, 4651, 4504, 5760, 5638, 7152, 7056, 8822, 8845, 10879,
    11007, 13446, 13670, 16531, 17001, 20320, 21016, 24990, 25957, 30626, 32047, 37495,
    39413, 45926, 48398, 56075, 59411, 68414, 72696, 83435, 88845, 101524, 108485, 123408,
    132155, 149933, 160767, 181793, 195423, 220214, 237050, 266545, 287205, 322110,
    347632, 388846, 420065, 469035, 506989, 564933, 611322, 679768, 736011, 817228,
    885177, 981236, 1063520, 1176979, 1276148, 1410552, 1529652, 1688483, 1831797,
    2019279, 2191005, 2412743, 2618063, 2879803, 3125457, 3434098, 3727176, 4091570,
    4440499, 4870053, 5285655, 5791545]

private def q0NatList : List ℕ :=
  [0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 0, 0, 1, 1, 4, 5, 7, 9, 11, 12, 14, 16, 21, 21, 27,
    30, 37, 41, 52, 60, 76, 88, 110, 128, 156, 179, 215, 246, 292, 332, 392, 448, 526, 602,
    705, 809, 946, 1084, 1264, 1449, 1683, 1927, 2230, 2550, 2941, 3357, 3861, 4400, 5048,
    5743, 6573, 7472, 8531, 9685, 11038, 12516, 14240, 16126, 18316, 20718, 23494, 26544,
    30051, 33915, 38337, 43215, 48782, 54923, 61913, 69629, 78384, 88059, 99004, 111102,
    124758, 139859, 156866, 175668, 196809, 220180, 246406, 275402, 307876, 343780, 383927,
    428298, 477846, 532588, 593629, 661049, 736129, 819026, 911220, 1012979, 1126013,
    1250724, 1389105, 1541699, 1710848, 1897292, 2103746, 2331204, 2582831, 2859927,
    3166182, 3503271, 3875505, 4285010, 4736834, 5233639, 5781345, 6383286, 7046360,
    7774733, 8576484, 9456735, 10424966, 11487455, 12655315, 13936228, 15343215, 16885628,
    18578725, 20433882, 22468957, 24697719, 27141127, 29815755, 32746200, 35952398,
    39463172, 43302478, 47504075, 52096651, 57119794, 62607791, 68607003, 75158335,
    82316132, 90129065, 98660790, 107969183, 118128739, 129208183, 141294704, 154469717,
    168835275, 184487712, 201546378, 213839785, 227196611, 235476255, 238129675,
    234736243, 224654389, 213663413, 195323417, 175303641, 153437224, 129578423,
    103532123, 81410248, 57295320, 37256497, 21738798, 11077200, 5791545]

private def f0TruncCoeff (n : ℕ) : ℤ :=
  (List.range 18).foldl (fun acc j =>
    let sgn : ℤ := if j % 2 = 0 then 1 else -1
    let e0 : ℕ := j * (j - 1) / 2 + j
    let e1 : ℕ := e0 + (j + 1)
    let t0 : ℤ := (if n == e0 then sgn else 0) - (if n == e0 + (j + 1) then sgn else 0)
    let t1 : ℤ := (if n == e1 then sgn else 0) - (if n == e1 + (j + 1) then sgn else 0)
    acc + (t0 - t1)) 0

private lemma euler160_pent_ok :
    ((List.range 21).all fun j =>
      let k : ℤ := (j : ℤ) - 10
      euler160Full.any fun p =>
        p.1 == k && 2 * (p.2.1 : ℤ) == k * (3 * k - 1) &&
        ((k.negOnePow : ℤˣ) : ℤ) == p.2.2 &&
        coeffMulSparse [1] euler160Sparse p.2.1 == p.2.2) = true := by
  decide

private lemma euler160_zero_ok :
    ((List.range 161).all fun m =>
      coeffMulSparse [1] euler160Sparse m == 0 ||
      euler160Full.any fun p => 2 * (m : ℤ) == p.1 * (3 * p.1 - 1)) = true := by
  decide

set_option maxRecDepth 8192 in
private lemma f0_cert_ok :
    (List.range 161).all (fun n => f0TruncCoeff n == f0160List.getD n 0) = true := by
  decide

set_option maxRecDepth 8192 in
private lemma t1_cert_ok :
    (List.range 161).all (fun n => coeffMulSparse p160List euler160Sparse n == f0160List.getD n 0) =
    true := by
  decide

set_option maxRecDepth 8192 in
private lemma t2_cert_ok :
    (List.range 179).all (fun n => coeffMulSparse p160List k0Sparse n == pk178List.getD n 0) =
    true := by
  decide

set_option maxRecDepth 8192 in
private lemma t3_cert_ok :
    (List.range 179).all
      (fun n => (r0List.getD n 0 + Int.ofNat (q0NatList.getD n 0)) == pk178List.getD n 0) =
    true := by
  decide

private lemma coeff_polyOfIntList_mul_sparse_lt {a : List ℤ} {b : List (ℕ × ℤ)} {c : List ℤ}
    {N : ℕ}
    (hcheck : (List.range N).all (fun n => coeffMulSparse a b n == c.getD n 0) = true)
    {n : ℕ} (hn : n < N) :
    (polyOfIntList a * polyOfSparse b).coeff n = c.getD n 0 := by
  rw [coeff_polyOfIntList_mul_sparse]
  exact eq_of_beq (List.all_eq_true.mp hcheck n (List.mem_range.mpr hn))

private lemma pochInf_one_eq_pentagonal :
    pochInf 1 = PowerSeries.pentagonalSeries ℤ := by
  ext n
  have hev := (Filter.eventually_atTop).mp (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ n)
  rcases hev with ⟨s0, hs0⟩
  let M : ℕ := max (s0.sup id + 1) (n + 2)
  have hsub : s0 ⊆ Finset.range M := fun x hx => Finset.mem_range.mpr (by
    have hle := Finset.le_sup (f := id) hx
    dsimp at hle
    omega)
  have hM := hs0 (Finset.range M) hsub
  have hq : (∏ i ∈ Finset.range M, (1 - (X : PS) ^ (i + 1))) = qPoch 1 M := by
    unfold qPoch
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_comm 1 i]
  rw [coeff_pochInf_eq 1 n M (by omega), ← hq, hM]

private lemma coeff_pochInf_one_eq_euler160 {n : ℕ} (hn : n ≤ 160) :
    (pochInf 1).coeff n = (polyOfSparse euler160Sparse).coeff n := by
  have hsp : (polyOfSparse euler160Sparse).coeff n = coeffMulSparse [1] euler160Sparse n := by
    rw [← coeff_polyOfIntList_mul_sparse, show polyOfIntList [1] = 1 by simp [polyOfIntList],
      one_mul]
  rw [pochInf_one_eq_pentagonal, hsp]
  by_cases hmem : n ∈ Set.range pentagonal
  · rcases hmem with ⟨k, hk⟩
    subst hk
    have h2 := two_mul_natCast_pentagonal k
    have hklo : -10 ≤ k := by by_contra!; nlinarith
    have hkhi : k ≤ 10 := by by_contra!; nlinarith
    let j : ℕ := (k + 10).toNat
    have hj : j < 21 := by omega
    have hkj : (j : ℤ) - 10 = k := by omega
    have hall := List.all_eq_true.mp euler160_pent_ok j (List.mem_range.mpr hj)
    dsimp only at hall
    rw [hkj] at hall
    rcases List.any_eq_true.mp hall with ⟨p, _, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩
    have hpn : p.2.1 = pentagonal k := by omega
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal ℤ k, Int.cast_id, hp3, ← hp4, hpn]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hmem]
    have hall := List.all_eq_true.mp euler160_zero_ok n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with hzero | hany
    · exact hzero.symm
    · rcases List.any_eq_true.mp hany with ⟨p, _, hp⟩
      rw [beq_iff_eq] at hp
      have h2 := two_mul_natCast_pentagonal p.1
      have heq : n = pentagonal p.1 := by omega
      exact False.elim (hmem ⟨p.1, heq.symm⟩)

private lemma list_foldl_add_range (g : ℕ → ℤ) (m : ℕ) (acc0 : ℤ) :
    (List.range m).foldl (fun acc j => acc + g j) acc0 = acc0 + ∑ j ∈ Finset.range m, g j := by
  induction m generalizing acc0 with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    ring

private lemma coeff_neg_one_pow_X_pow_one_sub (j e n : ℕ) :
    ((-1 : PS) ^ j * X ^ e * (1 - X ^ (j + 1))).coeff n =
    (if n = e then (if j % 2 = 0 then (1 : ℤ) else -1) else 0) -
    (if n = e + (j + 1) then (if j % 2 = 0 then (1 : ℤ) else -1) else 0) := by
  have hc : (-1 : PS) ^ j = C (if j % 2 = 0 then (1 : ℤ) else -1) := by
    have hz : (-1 : ℤ) ^ j = if j % 2 = 0 then 1 else -1 := by
      induction j with
      | zero => simp
      | succ k ih => rw [pow_succ, ih]; split_ifs <;> omega
    rw [← hz, ← map_one C, ← map_neg C, ← map_pow C]
  have hid : C (if j % 2 = 0 then (1 : ℤ) else -1) * X ^ e * (1 - X ^ (j + 1)) =
      C (if j % 2 = 0 then (1 : ℤ) else -1) * X ^ e -
      C (if j % 2 = 0 then (1 : ℤ) else -1) * X ^ (e + (j + 1)) := by
    rw [mul_sub, mul_one, mul_assoc, ← pow_add]
  rw [hc, hid, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma coeff_F0_eq_f0160List {n : ℕ} (hn : n ≤ 160) :
    (pochInf 1 * (M_series 0 - M_series 1)).coeff n = (polyOfIntList f0160List).coeff n := by
  rw [mul_sub, map_sub, pochInf_mul_M_series 0, pochInf_mul_M_series 1, coeff_polyOfIntList,
    coeff_seriesSum, coeff_seriesSum]
  have hf0_van : ∀ m j : ℕ, (n + 1 ≤ j ∨ 18 ≤ j) →
      ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n = 0 := by
    intro m j hj
    rw [coeff_neg_one_pow_X_pow_one_sub]
    have hege : n < j * (j - 1) / 2 + (j + 1) * m + j := by
      rcases hj with h1 | h18
      · have hle : j ≤ j * (j - 1) / 2 + (j + 1) * m + j := Nat.le_add_left j _
        omega
      · have hm0 : 0 ≤ (j + 1) * m := Nat.zero_le _
        have hm : 18 * 17 ≤ j * (j - 1) := Nat.mul_le_mul h18 (by omega)
        have hd : 153 ≤ j * (j - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
    rw [if_neg (by omega), if_neg (by omega), sub_zero]
  have hsum_eq : ∀ m : ℕ,
      (∑ j ∈ Finset.range (n + 1),
        ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n) =
      (∑ j ∈ Finset.range 18,
        ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n) := by
    intro m
    have hL : ∑ j ∈ Finset.range (n + 1),
          ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n =
        ∑ j ∈ Finset.range 161,
          ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n :=
      Finset.sum_subset (fun x hx => Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun j _ hj => by
          rw [Finset.mem_range] at hj
          exact hf0_van m j (Or.inl (by omega)))
    have hR : ∑ j ∈ Finset.range 18,
          ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n =
        ∑ j ∈ Finset.range 161,
          ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * m + j) * (1 - X ^ (j + 1))).coeff n :=
      Finset.sum_subset (fun x hx => Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega))
        (fun j _ hj => by
          rw [Finset.mem_range] at hj
          exact hf0_van m j (Or.inr (by omega)))
    exact hL.trans hR.symm
  rw [hsum_eq 0, hsum_eq 1, ← Finset.sum_sub_distrib]
  have hterm : ∑ j ∈ Finset.range 18,
        (((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * 0 + j) * (1 - X ^ (j + 1))).coeff n -
          ((-1 : PS) ^ j * X ^ (j * (j - 1) / 2 + (j + 1) * 1 + j) * (1 - X ^ (j + 1))).coeff n) =
      f0TruncCoeff n := by
    unfold f0TruncCoeff
    rw [list_foldl_add_range (fun j =>
      let sgn : ℤ := if j % 2 = 0 then 1 else -1
      let e0 : ℕ := j * (j - 1) / 2 + j
      let e1 : ℕ := e0 + (j + 1)
      let t0 : ℤ := (if n == e0 then sgn else 0) - (if n == e0 + (j + 1) then sgn else 0)
      let t1 : ℤ := (if n == e1 then sgn else 0) - (if n == e1 + (j + 1) then sgn else 0)
      t0 - t1) 18 0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_neg_one_pow_X_pow_one_sub, coeff_neg_one_pow_X_pow_one_sub]
    have h0 : j * (j - 1) / 2 + (j + 1) * 0 + j = j * (j - 1) / 2 + j := by ring
    have h1 : j * (j - 1) / 2 + (j + 1) * 1 + j = j * (j - 1) / 2 + j + (j + 1) := by ring
    rw [h0, h1]
    simp only [beq_iff_eq]
  rw [hterm]
  exact eq_of_beq (List.all_eq_true.mp f0_cert_ok n (List.mem_range.mpr (by omega)))

private lemma coeff_M0_sub_M1_eq_p160 {n : ℕ} (hn : n ≤ 160) :
    (M_series 0 - M_series 1).coeff n = (polyOfIntList p160List).coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hL : (pochInf 1 * (M_series 0 - M_series 1)).coeff n =
        (M_series 0 - M_series 1).coeff n +
        ∑ p ∈ (HasAntidiagonal.antidiagonal n).erase (0, n),
          (polyOfSparse euler160Sparse).coeff p.1 * (polyOfIntList p160List).coeff p.2 := by
      rw [PowerSeries.coeff_mul]
      have h0n : (0, n) ∈ HasAntidiagonal.antidiagonal n := HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0n]
      have hc0 : (pochInf 1).coeff 0 = 1 := by
        rw [coeff_pochInf_eq 1 0 1 (by omega)]
        simp [qPoch]
      rw [hc0, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, n) := (Finset.mem_erase.mp hp).1
      have hsum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp2lt : p.2 < n := by
        by_contra hge
        have hp10 : p.1 = 0 := by omega
        have hp2n : p.2 = n := by omega
        exact hne (Prod.ext hp10 hp2n)
      rw [coeff_pochInf_one_eq_euler160 (by omega : p.1 ≤ 160), ih p.2 hp2lt (by omega)]
    have hR : (polyOfIntList f0160List).coeff n =
        (polyOfIntList p160List).coeff n +
        ∑ p ∈ (HasAntidiagonal.antidiagonal n).erase (0, n),
          (polyOfSparse euler160Sparse).coeff p.1 * (polyOfIntList p160List).coeff p.2 := by
      rw [coeff_polyOfIntList, ← coeff_polyOfIntList_mul_sparse_lt t1_cert_ok (by omega : n < 161),
        mul_comm, PowerSeries.coeff_mul]
      have h0n : (0, n) ∈ HasAntidiagonal.antidiagonal n := HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0n]
      have he0 : (polyOfSparse euler160Sparse).coeff 0 = 1 := by
        rw [← coeff_pochInf_one_eq_euler160 (by omega : 0 ≤ 160),
          coeff_pochInf_eq 1 0 1 (by omega)]
        simp [qPoch]
      rw [he0, one_mul]
    have hF := coeff_F0_eq_f0160List hn
    omega

set_option maxRecDepth 4096 in
private lemma p160_mul_k0_eq :
    polyOfIntList p160List * polyOfSparse k0Sparse =
    (1 - X) * (1 - X ^ 6) ^ 2 * (1 - X ^ 12) + polyOfNatList q0NatList := by
  have ht2 : polyOfIntList p160List * polyOfSparse k0Sparse = polyOfIntList pk178List :=
    polyOfIntList_mul_sparse_eq_int (degB := 18) (N := 179) (by decide) (by decide) (by decide)
      t2_cert_ok
  have ht3 : polyOfIntList r0List + polyOfNatList q0NatList = polyOfIntList pk178List := by
    ext n
    rw [map_add, coeff_polyOfIntList, coeff_polyOfNatList, coeff_polyOfIntList]
    by_cases hn : n < 179
    · exact eq_of_beq (List.all_eq_true.mp t3_cert_ok n (List.mem_range.mpr hn))
    · have hr0 : r0List.getD n 0 = 0 := List.getD_eq_default r0List 0 (by
        have hlen : r0List.length ≤ n := by
          have : r0List.length = 26 := by decide
          omega
        exact hlen)
      have hq0 : q0NatList.getD n 0 = 0 := List.getD_eq_default q0NatList 0 (by
        have hlen : q0NatList.length ≤ n := by
          have : q0NatList.length = 179 := by decide
          omega
        exact hlen)
      have hpk : pk178List.getD n 0 = 0 := List.getD_eq_default pk178List 0 (by
        have hlen : pk178List.length ≤ n := by
          have : pk178List.length = 179 := by decide
          omega
        exact hlen)
      rw [hr0, hq0, hpk]; rfl
  have hr0_poly : polyOfIntList r0List = (1 - X) * (1 - X ^ 6) ^ 2 * (1 - X ^ 12) := by
    simp [polyOfIntList, r0List]
    ring
  rw [ht2, ← ht3, hr0_poly]

private lemma invPochInf_one_mul_p160_eq :
    invPochInf 1 * polyOfIntList p160List =
    (1 - X) * invPochInf 4 + invPochInf 4 * polyOfNatList q0NatList * invOneSub 6 ^ 2 * invOneSub 12 := by
  have hp14 : invPochInf 1 = invPochInf 4 * invOneSub 1 * invOneSub 2 * invOneSub 3 := by
    rw [← invPoch_mul_invPochInf (a := 1) (by omega) 3]
    simp only [invPoch, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      add_zero]
    ring
  have hk0_rel : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * polyOfSparse k0Sparse =
      (1 - X ^ 6) ^ 2 * (1 - X ^ 12) := by
    simp [polyOfSparse, k0Sparse]
    ring
  have hinv612 : ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invOneSub 6 ^ 2 * invOneSub 12) = 1 := by
    have h6 : (1 - X ^ 6) ^ 2 * invOneSub 6 ^ 2 = 1 := by
      rw [← mul_pow, one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 6), one_pow]
    have h12 : (1 - X ^ 12) * invOneSub 12 = 1 :=
      one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 12)
    calc ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invOneSub 6 ^ 2 * invOneSub 12)
        = ((1 - X ^ 6) ^ 2 * invOneSub 6 ^ 2) * ((1 - X ^ 12) * invOneSub 12) := by ring
      _ = 1 := by rw [h6, h12, one_mul]
  have hmul_id : ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invPochInf 1 * polyOfIntList p160List) =
      ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) *
        ((1 - X) * invPochInf 4 +
          invPochInf 4 * polyOfNatList q0NatList * invOneSub 6 ^ 2 * invOneSub 12) := by
    calc ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invPochInf 1 * polyOfIntList p160List)
        = ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * polyOfSparse k0Sparse) *
            ((invPochInf 4 * invOneSub 1 * invOneSub 2 * invOneSub 3) *
              polyOfIntList p160List) := by rw [hk0_rel, hp14]
      _ = invPochInf 4 * ((1 - X) * invOneSub 1) * ((1 - X ^ 2) * invOneSub 2) *
            ((1 - X ^ 3) * invOneSub 3) * (polyOfIntList p160List * polyOfSparse k0Sparse) := by
          ring
      _ = invPochInf 4 * ((1 - X) * (1 - X ^ 6) ^ 2 * (1 - X ^ 12) + polyOfNatList q0NatList) := by
          nth_rw 1 [← pow_one (X : PS)]
          rw [one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 1),
            one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 2),
            one_sub_X_pow_mul_invOneSub (by omega : 1 ≤ 3), p160_mul_k0_eq]
          ring
      _ = ((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * ((1 - X) * invPochInf 4) +
            (((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invOneSub 6 ^ 2 * invOneSub 12)) *
              (invPochInf 4 * polyOfNatList q0NatList) := by
          rw [hinv612]; ring
      _ = _ := by ring
  calc invPochInf 1 * polyOfIntList p160List
      = ((invOneSub 6 ^ 2 * invOneSub 12) * ((1 - X ^ 6) ^ 2 * (1 - X ^ 12))) *
          (invPochInf 1 * polyOfIntList p160List) := by
        rw [mul_comm (invOneSub 6 ^ 2 * invOneSub 12), hinv612, one_mul]
    _ = (invOneSub 6 ^ 2 * invOneSub 12) *
          (((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) * (invPochInf 1 * polyOfIntList p160List)) := by ring
    _ = (invOneSub 6 ^ 2 * invOneSub 12) *
          (((1 - X ^ 6) ^ 2 * (1 - X ^ 12)) *
            ((1 - X) * invPochInf 4 +
              invPochInf 4 * polyOfNatList q0NatList * invOneSub 6 ^ 2 * invOneSub 12)) := by
        rw [hmul_id]
    _ = ((invOneSub 6 ^ 2 * invOneSub 12) * ((1 - X ^ 6) ^ 2 * (1 - X ^ 12))) *
          ((1 - X) * invPochInf 4 +
            invPochInf 4 * polyOfNatList q0NatList * invOneSub 6 ^ 2 * invOneSub 12) := by ring
    _ = _ := by rw [mul_comm (invOneSub 6 ^ 2 * invOneSub 12), hinv612, one_mul]

/-! ### Part 7d: Monotonicity of invPochInf 4 and final assembly (n = 0) -/

private lemma coeff_invPoch_eq_card (a m B n : ℕ) (ha : 1 ≤ a) (hn : n < B) :
    (invPoch a m).coeff n =
    (((Finset.univ : Finset (Fin m → Fin B)).filter
      (fun f => ∑ i : Fin m, (a + i.1) * (f i).1 = n)).card : ℤ) := by
  induction m generalizing n with
  | zero =>
    rw [invPoch_zero, PowerSeries.coeff_one]
    split_ifs with hn0
    · subst hn0
      have hfilt : (Finset.univ : Finset (Fin 0 → Fin B)).filter
          (fun f => ∑ i : Fin 0, (a + i.1) * (f i).1 = 0) = Finset.univ := by
        ext f; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
        Nat.cast_one]
    · have hfilt : (Finset.univ : Finset (Fin 0 → Fin B)).filter
          (fun f => ∑ i : Fin 0, (a + i.1) * (f i).1 = n) = ∅ := by
        ext f; simp [Ne.symm hn0]
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
  | succ m ih =>
    rw [invPoch_succ, PowerSeries.coeff_mul]
    let S_c : Finset ℕ := (Finset.range B).filter (fun c => (a + m) * c ≤ n)
    let phi : ℕ → ℕ × ℕ := fun c => (n - (a + m) * c, (a + m) * c)
    have ham : 1 ≤ a + m := by omega
    have ham0 : a + m ≠ 0 := by omega
    have hsub : S_c.image phi ⊆ HasAntidiagonal.antidiagonal n := by
      rw [Finset.image_subset_iff]
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      dsimp [phi]
      exact HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    have hzero_out : ∀ p ∈ HasAntidiagonal.antidiagonal n \ S_c.image phi,
        (invPoch a m).coeff p.1 * (invOneSub (a + m)).coeff p.2 = 0 := by
      intro p hp
      have hpA := (Finset.mem_sdiff.mp hp).1
      have hpnot := (Finset.mem_sdiff.mp hp).2
      have hsum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hpA
      by_cases hdvd : a + m ∣ p.2
      · rcases hdvd with ⟨c, hc⟩
        have hcle : (a + m) * c ≤ n := by omega
        have hcB : c < B := by
          have : c ≤ (a + m) * c := Nat.le_mul_of_pos_left c ham
          omega
        have hcS : c ∈ S_c := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcB, hcle⟩
        have hpeq : phi c = p := by
          ext <;> simp [phi, hc, show p.1 = n - (a + m) * c by omega]
        exact False.elim (hpnot (Finset.mem_image.mpr ⟨c, hcS, hpeq⟩))
      · rw [coeff_invOneSub, if_neg ham0, if_neg hdvd, mul_zero]
    have hinj : Set.InjOn phi S_c := fun c1 _ c2 _ h => by
      have := congrArg Prod.snd h
      dsimp [phi] at this
      exact mul_left_cancel₀ ham0 this
    have hLHS : ∑ p ∈ HasAntidiagonal.antidiagonal n,
          (invPoch a m).coeff p.1 * (invOneSub (a + m)).coeff p.2 =
        ∑ c ∈ S_c, (invPoch a m).coeff (n - (a + m) * c) := by
      rw [← Finset.sum_subset_zero_on_sdiff hsub hzero_out (fun _ _ => rfl), Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [phi]
      rw [coeff_invOneSub, if_neg ham0, if_pos (dvd_mul_right _ _), mul_one]
    have hfib : ((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
          (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).card =
        ∑ c ∈ Finset.univ (α := Fin B),
          (((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
            (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).filter
            (fun g => g (Fin.last m) = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ (g (Fin.last m)))
    have hRHS_card : ∀ c : Fin B,
        ((((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
          (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).filter
          (fun g => g (Fin.last m) = c)).card : ℤ) =
        if (a + m) * c.1 ≤ n then (invPoch a m).coeff (n - (a + m) * c.1) else 0 := by
      intro c
      by_cases hcle : (a + m) * c.1 ≤ n
      · rw [if_pos hcle, ih (n - (a + m) * c.1) (by omega)]
        congr 1
        refine Finset.card_bij
          (fun g _ => fun j : Fin m => g (Fin.castSucc j)) ?_ ?_ ?_
        · intro g hg
          rcases Finset.mem_filter.mp hg with ⟨hg1, hgc⟩
          have hsum := (Finset.mem_filter.mp hg1).2
          rw [Fin.sum_univ_castSucc] at hsum
          simp only [Fin.val_castSucc, Fin.val_last, hgc] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro g1 hg1 g2 hg2 hfun
          have h1c := (Finset.mem_filter.mp hg1).2
          have h2c := (Finset.mem_filter.mp hg2).2
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact congrArg Fin.val (h1c.trans h2c.symm)
          · intro j
            exact congrArg Fin.val (congrFun hfun j)
        · intro f hf
          have hsumf := (Finset.mem_filter.mp hf).2
          refine ⟨Fin.snoc f c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, by simp⟩, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
            omega
          · ext j
            simp [Fin.snoc_castSucc]
      · rw [if_neg hcle]
        have hemp : ((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
            (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).filter
            (fun g => g (Fin.last m) = c) = ∅ := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hsum hgc
          rw [Fin.sum_univ_castSucc, Fin.val_last, hgc] at hsum
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
    rw [hLHS, hfib, Nat.cast_sum]
    have hRHS_sum : (∑ c : Fin B,
          ((((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
            (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).filter
            (fun g => g (Fin.last m) = c)).card : ℤ)) =
        ∑ c ∈ Finset.range B,
          if (a + m) * c ≤ n then (invPoch a m).coeff (n - (a + m) * c) else 0 := by
      have h1 : (∑ c : Fin B,
            ((((Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
              (fun g => ∑ i : Fin (m + 1), (a + i.1) * (g i).1 = n)).filter
              (fun g => g (Fin.last m) = c)).card : ℤ)) =
          ∑ c : Fin B,
            if (a + m) * c.1 ≤ n then (invPoch a m).coeff (n - (a + m) * c.1) else 0 :=
        Finset.sum_congr rfl fun c _ => hRHS_card c
      rw [h1, Fin.sum_univ_eq_sum_range (fun c =>
        if (a + m) * c ≤ n then (invPoch a m).coeff (n - (a + m) * c) else 0) B]
    rw [hRHS_sum, ← Finset.sum_filter]

private lemma coeff_one_sub_mul_invPochInf_4_nonneg {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ ((1 - X) * invPochInf 4).coeff N := by
  rw [sub_mul, one_mul, map_sub, ← pow_one (X : PS), PowerSeries.coeff_X_pow_mul',
    if_pos (by omega), sub_nonneg]
  by_cases hN4 : N ≤ 4
  · have hzero : (invPochInf 4).coeff (N - 1) = 0 := by
      rw [coeff_invPochInf_eq 4 (N - 1) 1 (by omega)]
      simp only [invPoch, Finset.range_one, Finset.prod_singleton, add_zero, coeff_invOneSub,
        OfNat.ofNat_ne_zero, ↓reduceIte]
      have hndvd : ¬ 4 ∣ N - 1 := fun hd => by
        have h1 : 1 ≤ N - 1 := by omega
        have := Nat.le_of_dvd h1 hd
        omega
      rw [if_neg hndvd]
    rw [hzero]
    exact invPochInf_nonneg 4 N
  · have h5N : 5 ≤ N := by omega
    rw [coeff_invPochInf_eq 4 (N - 1) (N + 1) (by omega),
      coeff_invPochInf_eq 4 N (N + 1) (by omega),
      coeff_invPoch_eq_card 4 (N + 1) (N + 1) (N - 1) (by omega) (by omega),
      coeff_invPoch_eq_card 4 (N + 1) (N + 1) N (by omega) (by omega)]
    refine Int.ofNat_le.mpr ?_
    let S1 : Finset (Fin (N + 1) → Fin (N + 1)) :=
      Finset.univ.filter (fun f => ∑ i : Fin (N + 1), (4 + i.1) * (f i).1 = N - 1)
    let S2 : Finset (Fin (N + 1) → Fin (N + 1)) :=
      Finset.univ.filter (fun f => ∑ i : Fin (N + 1), (4 + i.1) * (f i).1 = N)
    let posIdx : (Fin (N + 1) → Fin (N + 1)) → Finset (Fin (N + 1)) :=
      fun f => Finset.univ.filter (fun i => 0 < (f i).1)
    let stepUp : (Fin (N + 1) → Fin (N + 1)) → Fin (N + 1) → Fin (N + 1) := fun f =>
      if hne : (posIdx f).Nonempty then
        let i0 := (posIdx f).max' hne
        if hi1 : i0.1 + 1 < N + 1 then
          let i1 : Fin (N + 1) := ⟨i0.1 + 1, hi1⟩
          fun i =>
            if i = i0 then ⟨(f i0).1 - 1, by omega⟩
            else if i = i1 then ⟨((f i1).1 + 1) % (N + 1), Nat.mod_lt _ (by omega)⟩
            else f i
        else f
      else f
    have hstep : ∀ f ∈ S1, ∃ hne : (posIdx f).Nonempty,
        let i0 := (posIdx f).max' hne
        ∃ hi1 : i0.1 + 1 < N + 1,
          let i1 : Fin (N + 1) := ⟨i0.1 + 1, hi1⟩
          0 < (f i0).1 ∧ (f i1).1 = 0 ∧ (∀ j, i1 < j → (f j).1 = 0) ∧
          (stepUp f i0).1 = (f i0).1 - 1 ∧
          (stepUp f i1).1 = 1 ∧
          (∀ j, j ≠ i0 → j ≠ i1 → stepUp f j = f j) ∧
          (posIdx (stepUp f)).Nonempty ∧
          (∃ hne' : (posIdx (stepUp f)).Nonempty, (posIdx (stepUp f)).max' hne' = i1) ∧
          stepUp f ∈ S2 := by
      intro f hf
      have hsum := (Finset.mem_filter.mp hf).2
      have hne : (posIdx f).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall0 : ∀ i : Fin (N + 1), (f i).1 = 0 := fun i => by
          have : i ∉ posIdx f := hemp ▸ Finset.notMem_empty i
          simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at this
          exact this
        have hzero : ∑ i : Fin (N + 1), (4 + i.1) * (f i).1 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hall0 i, mul_zero]
        omega
      let i0 := (posIdx f).max' hne
      have hi0_mem : i0 ∈ posIdx f := Finset.max'_mem _ hne
      have hi0_pos : 0 < (f i0).1 := (Finset.mem_filter.mp hi0_mem).2
      have hterm0 : (4 + i0.1) * (f i0).1 ≤ N - 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun i : Fin (N + 1) => (4 + i.1) * (f i).1)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
      have h4i0 : 4 + i0.1 ≤ N - 1 := le_trans (Nat.le_mul_of_pos_right _ hi0_pos) hterm0
      have hi1 : i0.1 + 1 < N + 1 := by omega
      let i1 : Fin (N + 1) := ⟨i0.1 + 1, hi1⟩
      have hi0lt1 : i0 < i1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hgt0 : ∀ j : Fin (N + 1), i0 < j → (f j).1 = 0 := fun j hj => by
        by_contra hne0
        have hjmem : j ∈ posIdx f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩
        have hjle := Finset.le_max' (posIdx f) j hjmem
        exact not_lt_of_ge hjle hj
      have hfi1 : (f i1).1 = 0 := hgt0 i1 hi0lt1
      have hgt1 : ∀ j, i1 < j → (f j).1 = 0 := fun j hj => hgt0 j (lt_trans hi0lt1 hj)
      have hne_i : i1 ≠ i0 := ne_of_gt hi0lt1
      have hval_i0 : (stepUp f i0).1 = (f i0).1 - 1 := by
        dsimp only [stepUp, i0]
        rw [dif_pos hne, dif_pos hi1, if_pos rfl]
      have hval_i1 : (stepUp f i1).1 = 1 := by
        dsimp only [stepUp, i0, i1]
        rw [dif_pos hne, dif_pos hi1, if_neg hne_i, if_pos rfl]
        dsimp only
        rw [hfi1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
      have hval_other : ∀ j, j ≠ i0 → j ≠ i1 → stepUp f j = f j := fun j hj0 hj1 => by
        dsimp only [stepUp, i0, i1]
        rw [dif_pos hne, dif_pos hi1, if_neg hj0, if_neg hj1]
      have hne' : (posIdx (stepUp f)).Nonempty :=
        ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval_i1]; omega⟩⟩
      have hmax' : (posIdx (stepUp f)).max' hne' = i1 := by
        apply le_antisymm
        · apply Finset.max'_le
          intro j hj
          have hjpos : 0 < (stepUp f j).1 := (Finset.mem_filter.mp hj).2
          by_contra hlt
          have hgt : i1 < j := lt_of_not_ge hlt
          have hj0 : j ≠ i0 := ne_of_gt (lt_trans hi0lt1 hgt)
          have hj1 : j ≠ i1 := ne_of_gt hgt
          rw [hval_other j hj0 hj1] at hjpos
          have hf0 := hgt1 j hgt
          omega
        · exact Finset.le_max' _ i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hval_i1]; omega⟩)
      have hpt : ∀ i : Fin (N + 1),
          (4 + i.1) * (stepUp f i).1 + (if i = i0 then 4 + i0.1 else 0) =
          (4 + i.1) * (f i).1 + (if i = i1 then 4 + i1.1 else 0) := by
        intro i
        by_cases hi_0 : i = i0
        · subst hi_0
          rw [hval_i0, if_pos rfl, if_neg hne_i.symm, add_zero]
          have h1 : (4 + i0.1) * ((f i0).1 - 1) + (4 + i0.1) = (4 + i0.1) * (f i0).1 := by
            cases hfx : (f i0).1 with
            | zero => omega
            | succ r => rw [Nat.add_sub_cancel, Nat.mul_succ]
          exact h1
        · by_cases hi_1 : i = i1
          · subst hi_1
            rw [hval_i1, hfi1, if_neg hne_i, if_pos rfl]
            ring
          · rw [hval_other i hi_0 hi_1, if_neg hi_0, if_neg hi_1]
      have hsum_step : ∑ i : Fin (N + 1), (4 + i.1) * (stepUp f i).1 = N := by
        have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
        have hi1val : i1.1 = i0.1 + 1 := rfl
        omega
      refine ⟨hne, hi1, hi0_pos, hfi1, hgt1, hval_i0, hval_i1, hval_other, hne',
        ⟨hne', hmax'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_step⟩⟩
    refine Finset.card_le_card_of_injOn stepUp
      (fun f hf => by
        have ⟨_, _, _, _, _, _, _, _, _, _, hmemS2⟩ := hstep f hf
        exact hmemS2)
      fun f1 hf1 f2 hf2 heq => ?_
    rcases hstep f1 hf1 with ⟨hne1, hi1_1, hpos1, hfi1_1, _, hstep1_0, _, hother1, _,
      ⟨hne1', hmax1'⟩, _⟩
    rcases hstep f2 hf2 with ⟨hne2, hi1_2, hpos2, hfi1_2, _, hstep2_0, _, hother2, _,
      ⟨hne2', hmax2'⟩, _⟩
    have hi1_eq : (⟨((posIdx f1).max' hne1).1 + 1, hi1_1⟩ : Fin (N + 1)) =
        ⟨((posIdx f2).max' hne2).1 + 1, hi1_2⟩ := by
      have hm1 := hmax1'
      have hm2 := hmax2'
      rw [← hm1, ← hm2]
      simp only [heq]
    have hi0_eq : (posIdx f1).max' hne1 = (posIdx f2).max' hne2 := by
      ext
      have := congrArg Fin.val hi1_eq
      dsimp at this
      omega
    ext i
    by_cases hi0 : i = (posIdx f1).max' hne1
    · subst hi0
      have heqi : (stepUp f1 ((posIdx f1).max' hne1)).1 =
          (stepUp f2 ((posIdx f2).max' hne2)).1 := by
        rw [heq, hi0_eq]
      rw [hstep1_0, hstep2_0] at heqi
      rw [← hi0_eq] at heqi hpos2
      omega
    · by_cases hi1 : i = ⟨((posIdx f1).max' hne1).1 + 1, hi1_1⟩
      · subst hi1
        have h2' := hfi1_2
        rw [← hi1_eq] at h2'
        omega
      · have hi0' : i ≠ (posIdx f2).max' hne2 := fun h => hi0 (h.trans hi0_eq.symm)
        have hi1' : i ≠ ⟨((posIdx f2).max' hne2).1 + 1, hi1_2⟩ := fun h => hi1 (h.trans hi1_eq.symm)
        have h1 := hother1 i hi0 hi1
        have h2 := hother2 i hi0' hi1'
        rw [← h1, ← h2, heq]

set_option maxRecDepth 4096 in
lemma solve_zero (N : ℕ) (hN : 2 ≤ N) : 0 ≤ (H_series 0 - H_series 1).coeff N := by
  have hsplit : H_series 0 - H_series 1 =
      invPochInf 1 * polyOfIntList p160List +
      invPochInf 1 * (M_series 0 - M_series 1 - polyOfIntList p160List) := by
    rw [H_series_eq_invPochInf_mul_M 0, H_series_eq_invPochInf_mul_M 1]
    ring
  rw [hsplit, invPochInf_one_mul_p160_eq, map_add, map_add]
  refine add_nonneg (add_nonneg (coeff_one_sub_mul_invPochInf_4_nonneg hN) ?_) ?_
  · apply coeff_nonneg_mul _ (invOneSub_nonneg 12) N
    intro d
    apply coeff_nonneg_mul _ _ d
    · intro k
      exact coeff_nonneg_mul (invPochInf_nonneg 4) (polyOfNatList_nonneg q0NatList) k
    · intro k
      rw [sq]
      exact coeff_nonneg_mul (invOneSub_nonneg 6) (invOneSub_nonneg 6) k
  · apply coeff_nonneg_mul (invPochInf_nonneg 1) _ N
    intro d
    rw [map_sub]
    by_cases hd : d ≤ 160
    · rw [coeff_M0_sub_M1_eq_p160 hd, sub_self]
    · have hp0 : (polyOfIntList p160List).coeff d = 0 := by
        rw [coeff_polyOfIntList]
        exact List.getD_eq_default p160List 0 (by
          have hlen : p160List.length = 161 := by decide
          omega)
      rw [hp0, sub_zero]
      exact M0_sub_M1_nonneg_ge_161 (by omega)

end OMA.Mo134137

theorem OMA.solution : type_of% @OMA.S_mo_134137.main := by
  intro N hN n
  have hle : (OMA.Mo134137.H_series (n + 1)).coeff N ≤ (OMA.Mo134137.H_series n).coeff N := by
    have hdiff : 0 ≤ (OMA.Mo134137.H_series n - OMA.Mo134137.H_series (n + 1)).coeff N := by
      rcases n with _ | _ | n
      · exact OMA.Mo134137.solve_zero N hN
      · exact OMA.Mo134137.solve_one N
      · exact OMA.Mo134137.solve_ge_two (m := n + 3) (by omega) N
    rw [map_sub] at hdiff
    omega
  rw [← OMA.Mo134137.h_eq_coeff_H N n, ← OMA.Mo134137.h_eq_coeff_H N (n + 1)] at hle
  exact Int.ofNat_le.mp hle
