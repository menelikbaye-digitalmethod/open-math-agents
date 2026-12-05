import OMAStatements.S_mo_489209
import Mathlib

namespace OMA.P_mo_489209

open OMA.S_mo_489209 Finset Filter

private lemma binomGe_eq_binomLe (k l : ℕ) (p : ℝ) :
    binomGe (k + l) k p = binomLe (k + l) l (1 - p) := by
  unfold binomGe binomLe
  refine Finset.sum_bij (fun j _ => k + l - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    refine ⟨k + l - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Nat.choose_symm hj.2, sub_sub_cancel, show k + l - (k + l - j) = j by omega]
    ring

private lemma binomLe_add_binomLe_sub (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (p : ℝ) :
    binomLe (k + l - 1) (k - 1) p + binomLe (k + l - 1) (l - 1) (1 - p) = 1 := by
  have hge : binomLe (k + l - 1) (l - 1) (1 - p) =
      ∑ j ∈ Finset.Ico k (k + l), (Nat.choose (k + l - 1) j : ℝ) * p ^ j * (1 - p) ^ (k + l - 1 - j) := by
    unfold binomLe
    refine Finset.sum_bij (fun m _ => k + l - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨k + l - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      simp only [Finset.mem_range] at hm
      rw [Nat.choose_symm (by omega), sub_sub_cancel, show k + l - 1 - (k + l - 1 - m) = m by omega]
      ring
  rw [hge]
  unfold binomLe
  rw [show k - 1 + 1 = k by omega]
  have hunion : Finset.range k ∪ Finset.Ico k (k + l) = Finset.range (k + l) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + l)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_Ico] at hx2
    omega
  rw [← Finset.sum_union hdisj, hunion]
  have hadd := add_pow p (1 - p) (k + l - 1)
  rw [add_sub_cancel, one_pow, show k + l - 1 + 1 = k + l by omega] at hadd
  conv_rhs => rw [hadd]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma binomLe_step (M r : ℕ) (hr : r ≤ M) (p : ℝ) :
    binomLe M r p - binomLe (M + 1) r p =
      (Nat.choose M r : ℝ) * p ^ (r + 1) * (1 - p) ^ (M - r) := by
  let q : ℝ := 1 - p
  have hpq : p + q = 1 := add_sub_cancel p 1
  have h1 : p * binomLe M r p =
      (Nat.choose M r : ℝ) * p ^ (r + 1) * q ^ (M - r) +
      ∑ j ∈ Finset.range r, (Nat.choose M j : ℝ) * p ^ (j + 1) * q ^ (M - j) := by
    unfold binomLe
    rw [Finset.mul_sum, Finset.sum_range_succ, add_comm]
    congr 1
    · change p * ((Nat.choose M r : ℝ) * p ^ r * q ^ (M - r)) =
        (Nat.choose M r : ℝ) * p ^ (r + 1) * q ^ (M - r)
      rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      change p * ((Nat.choose M j : ℝ) * p ^ j * q ^ (M - j)) = _
      rw [pow_succ]; ring
  have h2 : q * binomLe M r p =
      q ^ (M + 1) + ∑ j ∈ Finset.range r, (Nat.choose M (j + 1) : ℝ) * p ^ (j + 1) * q ^ (M - j) := by
    unfold binomLe
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    rw [add_comm]
    congr 1
    · change q * (1 - p) ^ M = q ^ (M + 1)
      rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hexp : M - (j + 1) + 1 = M - j := by omega
      have hqpow : q * q ^ (M - (j + 1)) = q ^ (M - j) := by rw [← pow_succ', hexp]
      calc
        q * ((Nat.choose M (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M - (j + 1)))
          = (Nat.choose M (j + 1) : ℝ) * p ^ (j + 1) * (q * q ^ (M - (j + 1))) := by ring
        _ = (Nat.choose M (j + 1) : ℝ) * p ^ (j + 1) * q ^ (M - j) := by rw [hqpow]
  have h3 : binomLe (M + 1) r p =
      q ^ (M + 1) + ∑ j ∈ Finset.range r, (Nat.choose (M + 1) (j + 1) : ℝ) * p ^ (j + 1) * q ^ (M - j) := by
    unfold binomLe
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j < r := Finset.mem_range.mp hj
    have hexp : M + 1 - (j + 1) = M - j := by omega
    rw [hexp]
  have hsum : ∑ j ∈ Finset.range r, (Nat.choose (M + 1) (j + 1) : ℝ) * p ^ (j + 1) * q ^ (M - j) =
      ∑ j ∈ Finset.range r, (Nat.choose M j : ℝ) * p ^ (j + 1) * q ^ (M - j) +
      ∑ j ∈ Finset.range r, (Nat.choose M (j + 1) : ℝ) * p ^ (j + 1) * q ^ (M - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have htot : binomLe M r p = p * binomLe M r p + q * binomLe M r p := by
    calc binomLe M r p = (p + q) * binomLe M r p := by rw [hpq, one_mul]
      _ = _ := add_mul p q _
  linarith

private lemma binomLe_tendsto_zero (a r : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun N : ℕ => binomLe (a + N) r p) atTop (nhds 0) := by
  unfold binomLe
  have hterm : ∀ j ∈ Finset.range (r + 1),
      Tendsto (fun N : ℕ => (Nat.choose (a + N) j : ℝ) * p ^ j * (1 - p) ^ (a + N - j))
        atTop (nhds 0) := by
    intro j hj
    have hq0 : 0 < 1 - p := sub_pos.mpr hp1
    have hq1 : 1 - p < 1 := by linarith
    have hlim : Tendsto (fun N : ℕ => (p ^ j / (1 - p) ^ j) *
        (((N + a : ℕ) : ℝ) ^ j * (1 - p) ^ (N + a))) atTop (nhds 0) := by
      have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one j hq0.le hq1).comp
        (tendsto_add_atTop_nat a)
      simpa using (tendsto_const_nhds (x := p ^ j / (1 - p) ^ j)).mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with N
      positivity
    · filter_upwards [eventually_ge_atTop j] with N hNj
      have hch : (Nat.choose (a + N) j : ℝ) ≤ ((N + a : ℕ) : ℝ) ^ j := by
        rw [Nat.add_comm a N]
        exact_mod_cast Nat.choose_le_pow (N + a) j
      have hpow : (1 - p) ^ (N + a) = (1 - p) ^ (a + N - j) * (1 - p) ^ j := by
        rw [← pow_add, show a + N - j + j = N + a by omega]
      have hdiv : (p ^ j / (1 - p) ^ j) * (((N + a : ℕ) : ℝ) ^ j * (1 - p) ^ (N + a)) =
          ((N + a : ℕ) : ℝ) ^ j * p ^ j * (1 - p) ^ (a + N - j) := by
        rw [hpow]
        have hqpow : (1 - p) ^ j ≠ 0 := (pow_pos hq0 j).ne'
        field_simp
      rw [hdiv]
      gcongr
  simpa using tendsto_finsetSum _ hterm

private lemma binomLe_sum_step (a r : ℕ) (hr : r ≤ a) (p : ℝ) (N : ℕ) :
    binomLe a r p - binomLe (a + N) r p =
      ∑ i ∈ Finset.range N, (Nat.choose (a + i) r : ℝ) * p ^ (r + 1) * (1 - p) ^ (a + i - r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← binomLe_step (a + N) r (by omega) p, Nat.add_assoc]
    ring

private lemma mul_choose_sub (m r : ℕ) (hm : r < m) :
    m * Nat.choose (m - 1) r = Nat.choose m r * (m - r) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq m' r
  have h2 := Nat.choose_succ_right_eq (m' + 1) r
  omega

private lemma choose_symm_mul (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    k * Nat.choose (k + l - 1) (l - 1) = l * Nat.choose (k + l - 1) (k - 1) := by
  have hsymm : Nat.choose (k + l - 1) (l - 1) = Nat.choose (k + l - 1) k := by
    rw [← Nat.choose_symm (by omega), show k + l - 1 - (l - 1) = k by omega]
  rw [hsymm]
  have h2 := Nat.choose_succ_right_eq (k + l - 1) (k - 1)
  rw [show k - 1 + 1 = k by omega, show k + l - 1 - (k - 1) = l by omega] at h2
  linarith

end OMA.P_mo_489209

open OMA.S_mo_489209 OMA.P_mo_489209 Finset Filter

theorem OMA.solution : type_of% @OMA.S_mo_489209.main := by
  intro k l p hl1 hlk hp0 hp1 heq
  set n : ℕ := k + l
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := by linarith
  have hk1 : 1 ≤ k := by omega
  have hGe := binomGe_eq_binomLe k l p
  have hGePos : 0 < binomGe (k + l) k p := by
    rw [hGe]
    unfold binomLe
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨l, Finset.mem_range.mpr (by omega), ?_⟩
    have hcp : 0 < Nat.choose (k + l) l := Nat.choose_pos (by omega)
    positivity
  have heq_mul : p ^ 2 * (l : ℝ) * binomLe n l q = q ^ 2 * (k : ℝ) * binomLe n k p := by
    have hlpos : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden1 : q ^ 2 ≠ 0 := (pow_pos hq0 2).ne'
    have hden2 : (l : ℝ) * binomGe n k p ≠ 0 := mul_ne_zero hlpos hGePos.ne'
    change p ^ 2 / q ^ 2 = ((k : ℝ) * binomLe n k p) / ((l : ℝ) * binomGe n k p) at heq
    rw [div_eq_div_iff hden1 hden2] at heq
    rw [← hGe]
    linarith
  let A : ℕ → ℝ := fun i => (Nat.choose (n + i - 1) (l - 1) : ℝ) * p ^ (k + i) * q ^ (l - 1)
  let B : ℕ → ℝ := fun i => (Nat.choose (n + i - 1) (k - 1) : ℝ) * p ^ (k - 1) * q ^ (i + l)
  have hApos : ∀ i : ℕ, 0 < A i := fun i => by
    have hc : 0 < Nat.choose (n + i - 1) (l - 1) := Nat.choose_pos (by omega)
    positivity
  have hBpos : ∀ i : ℕ, 0 < B i := fun i => by
    have hc : 0 < Nat.choose (n + i - 1) (k - 1) := Nat.choose_pos (by omega)
    positivity
  have hW_A : ∀ N : ℕ,
      (p ^ 2 * q ^ 2) * ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * A i =
        p ^ 2 * (l : ℝ) * (binomLe n l q - binomLe (n + N) l q) := by
    intro N
    rw [binomLe_sum_step n l (by omega) q N, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_sub_cancel]
    have hmc : (n + i) * Nat.choose (n + i - 1) (l - 1) = Nat.choose (n + i) l * l := by
      have h1 := Nat.add_one_mul_choose_eq (n + i - 1) (l - 1)
      rw [show n + i - 1 + 1 = n + i by omega, show l - 1 + 1 = l by omega] at h1
      exact h1
    have hmcR : ((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (l - 1) : ℝ) =
        (Nat.choose (n + i) l : ℝ) * (l : ℝ) := by exact_mod_cast hmc
    have hp_exp : p ^ 2 * p ^ (k + i) = p ^ (n + i - l) * p ^ 2 := by
      rw [show n + i - l = k + i by omega]
      ring
    have hq_exp : q ^ 2 * q ^ (l - 1) = q ^ (l + 1) := by
      rw [← pow_add, show 2 + (l - 1) = l + 1 by omega]
    dsimp only [A]
    calc
      p ^ 2 * q ^ 2 * (((n + i : ℕ) : ℝ) * ((Nat.choose (n + i - 1) (l - 1) : ℝ) * p ^ (k + i) * q ^ (l - 1)))
        = (((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (l - 1) : ℝ)) * (p ^ 2 * p ^ (k + i)) * (q ^ 2 * q ^ (l - 1)) := by ring
      _ = ((Nat.choose (n + i) l : ℝ) * (l : ℝ)) * (p ^ (n + i - l) * p ^ 2) * q ^ (l + 1) := by rw [hmcR, hp_exp, hq_exp]
      _ = p ^ 2 * (l : ℝ) * ((Nat.choose (n + i) l : ℝ) * q ^ (l + 1) * p ^ (n + i - l)) := by ring
  have hW_B : ∀ N : ℕ,
      (p ^ 2 * q ^ 2) * ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * B i =
        q ^ 2 * (k : ℝ) * (binomLe n k p - binomLe (n + N) k p) := by
    intro N
    rw [binomLe_sum_step n k (by omega) p N, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p ^ 2 * q ^ 2 * (((n + i : ℕ) : ℝ) * B i) =
      q ^ 2 * (k : ℝ) * ((Nat.choose (n + i) k : ℝ) * p ^ (k + 1) * q ^ (n + i - k))
    have hmc : (n + i) * Nat.choose (n + i - 1) (k - 1) = Nat.choose (n + i) k * k := by
      have h1 := Nat.add_one_mul_choose_eq (n + i - 1) (k - 1)
      rw [show n + i - 1 + 1 = n + i by omega, show k - 1 + 1 = k by omega] at h1
      exact h1
    have hmcR : ((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (k - 1) : ℝ) =
        (Nat.choose (n + i) k : ℝ) * (k : ℝ) := by exact_mod_cast hmc
    have hp_exp : p ^ 2 * p ^ (k - 1) = p ^ (k + 1) := by
      rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
    have hq_exp : q ^ (i + l) = q ^ (n + i - k) := by
      rw [show n + i - k = i + l by omega]
    dsimp only [B]
    calc
      p ^ 2 * q ^ 2 * (((n + i : ℕ) : ℝ) * ((Nat.choose (n + i - 1) (k - 1) : ℝ) * p ^ (k - 1) * q ^ (i + l)))
        = (((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (k - 1) : ℝ)) * (p ^ 2 * p ^ (k - 1)) * (q ^ 2 * q ^ (i + l)) := by ring
      _ = ((Nat.choose (n + i) k : ℝ) * (k : ℝ)) * p ^ (k + 1) * (q ^ 2 * q ^ (n + i - k)) := by rw [hmcR, hp_exp, hq_exp]
      _ = q ^ 2 * (k : ℝ) * ((Nat.choose (n + i) k : ℝ) * p ^ (k + 1) * q ^ (n + i - k)) := by ring
  have hW_lim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i)) atTop (nhds 0) := by
    have hL : Tendsto (fun N : ℕ => p ^ 2 * (l : ℝ) * (binomLe n l q - binomLe (n + N) l q))
        atTop (nhds (p ^ 2 * (l : ℝ) * binomLe n l q)) := by
      simpa using (tendsto_const_nhds.sub (binomLe_tendsto_zero n l q hq0 hq1)).const_mul (p ^ 2 * (l : ℝ))
    have hR : Tendsto (fun N : ℕ => q ^ 2 * (k : ℝ) * (binomLe n k p - binomLe (n + N) k p))
        atTop (nhds (q ^ 2 * (k : ℝ) * binomLe n k p)) := by
      simpa using (tendsto_const_nhds.sub (binomLe_tendsto_zero n k p hp0 hp1)).const_mul (q ^ 2 * (k : ℝ))
    have hdiff : Tendsto (fun N : ℕ =>
        (p ^ 2 * q ^ 2) * ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i)) atTop (nhds 0) := by
      have heq_fn : (fun N : ℕ => (p ^ 2 * q ^ 2) * ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i)) =
          (fun N : ℕ => p ^ 2 * (l : ℝ) * (binomLe n l q - binomLe (n + N) l q) -
            q ^ 2 * (k : ℝ) * (binomLe n k p - binomLe (n + N) k p)) := by
        ext N
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        rw [hW_A N, hW_B N]
        ring
      rw [heq_fn, ← sub_self (p ^ 2 * (l : ℝ) * binomLe n l q)]
      exact hL.sub (heq_mul ▸ hR)
    have hpq2 : p ^ 2 * q ^ 2 ≠ 0 := (mul_pos (pow_pos hp0 2) (pow_pos hq0 2)).ne'
    have heq' : (fun N : ℕ => ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i)) =
        fun N : ℕ => (p ^ 2 * q ^ 2)⁻¹ * ((p ^ 2 * q ^ 2) * ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i)) := by
      ext N; rw [inv_mul_cancel_left₀ hpq2]
    rw [heq', ← mul_zero (p ^ 2 * q ^ 2)⁻¹]
    exact hdiff.const_mul (p ^ 2 * q ^ 2)⁻¹
  by_contra hlt
  push Not at hlt
  have hcomp := binomLe_add_binomLe_sub k l hk1 hl1 p
  set δ : ℝ := p * binomLe (n - 1) (l - 1) q - q * binomLe (n - 1) (k - 1) p
  have hδ : 0 < δ := by
    have h1 : binomLe (n - 1) (l - 1) q = 1 - binomLe (n - 1) (k - 1) p := by linarith
    change 0 < p * binomLe (n - 1) (l - 1) q - q * binomLe (n - 1) (k - 1) p
    rw [h1]
    have : p * (1 - binomLe (n - 1) (k - 1) p) - q * binomLe (n - 1) (k - 1) p =
        p - binomLe (n - 1) (k - 1) p := by dsimp [q]; ring
    linarith
  have hS_A : ∀ N : ℕ,
      (p * q) * ∑ i ∈ Finset.range N, A i =
        p * (binomLe (n - 1) (l - 1) q - binomLe (n - 1 + N) (l - 1) q) := by
    intro N
    rw [binomLe_sum_step (n - 1) (l - 1) (by omega) q N, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p * q * A i = p * ((Nat.choose (n - 1 + i) (l - 1) : ℝ) * q ^ (l - 1 + 1) * (1 - q) ^ (n - 1 + i - (l - 1)))
    rw [sub_sub_cancel]
    have hexp1 : n - 1 + i = n + i - 1 := by omega
    have hexp2 : n + i - 1 - (l - 1) = k + i := by omega
    have hexp3 : l - 1 + 1 = l := by omega
    rw [hexp1, hexp2, hexp3]
    dsimp only [A]
    have hq_exp : q * q ^ (l - 1) = q ^ l := by rw [← pow_succ', show l - 1 + 1 = l by omega]
    calc
      p * q * ((Nat.choose (n + i - 1) (l - 1) : ℝ) * p ^ (k + i) * q ^ (l - 1))
        = (Nat.choose (n + i - 1) (l - 1) : ℝ) * (p * p ^ (k + i)) * (q * q ^ (l - 1)) := by ring
      _ = (Nat.choose (n + i - 1) (l - 1) : ℝ) * (p * p ^ (k + i)) * q ^ l := by rw [hq_exp]
      _ = p * ((Nat.choose (n + i - 1) (l - 1) : ℝ) * q ^ l * p ^ (k + i)) := by ring
  have hS_B : ∀ N : ℕ,
      (p * q) * ∑ i ∈ Finset.range N, B i =
        q * (binomLe (n - 1) (k - 1) p - binomLe (n - 1 + N) (k - 1) p) := by
    intro N
    rw [binomLe_sum_step (n - 1) (k - 1) (by omega) p N, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p * q * B i = q * ((Nat.choose (n - 1 + i) (k - 1) : ℝ) * p ^ (k - 1 + 1) * q ^ (n - 1 + i - (k - 1)))
    have hexp1 : n - 1 + i = n + i - 1 := by omega
    have hexp2 : n + i - 1 - (k - 1) = i + l := by omega
    have hexp3 : k - 1 + 1 = k := by omega
    rw [hexp1, hexp2, hexp3]
    dsimp only [B]
    have hp_exp : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    calc
      p * q * ((Nat.choose (n + i - 1) (k - 1) : ℝ) * p ^ (k - 1) * q ^ (i + l))
        = (Nat.choose (n + i - 1) (k - 1) : ℝ) * (p * p ^ (k - 1)) * (q * q ^ (i + l)) := by ring
      _ = (Nat.choose (n + i - 1) (k - 1) : ℝ) * p ^ k * (q * q ^ (i + l)) := by rw [hp_exp]
      _ = q * ((Nat.choose (n + i - 1) (k - 1) : ℝ) * p ^ k * q ^ (i + l)) := by ring
  have hS_lim : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (A i - B i)) atTop (nhds (δ / (p * q))) := by
    have hL : Tendsto (fun N : ℕ => p * (binomLe (n - 1) (l - 1) q - binomLe (n - 1 + N) (l - 1) q))
        atTop (nhds (p * binomLe (n - 1) (l - 1) q)) := by
      simpa using (tendsto_const_nhds.sub (binomLe_tendsto_zero (n - 1) (l - 1) q hq0 hq1)).const_mul p
    have hR : Tendsto (fun N : ℕ => q * (binomLe (n - 1) (k - 1) p - binomLe (n - 1 + N) (k - 1) p))
        atTop (nhds (q * binomLe (n - 1) (k - 1) p)) := by
      simpa using (tendsto_const_nhds.sub (binomLe_tendsto_zero (n - 1) (k - 1) p hp0 hp1)).const_mul q
    have hdiff : Tendsto (fun N : ℕ => (p * q) * ∑ i ∈ Finset.range N, (A i - B i))
        atTop (nhds δ) := by
      have heq_fn : (fun N : ℕ => (p * q) * ∑ i ∈ Finset.range N, (A i - B i)) =
          (fun N : ℕ => p * (binomLe (n - 1) (l - 1) q - binomLe (n - 1 + N) (l - 1) q) -
            q * (binomLe (n - 1) (k - 1) p - binomLe (n - 1 + N) (k - 1) p)) := by
        ext N
        simp_rw [Finset.sum_sub_distrib, mul_sub]
        rw [hS_A N, hS_B N]
        ring
      rw [heq_fn]
      exact hL.sub hR
    have hpq : p * q ≠ 0 := (mul_pos hp0 hq0).ne'
    have heq' : (fun N : ℕ => ∑ i ∈ Finset.range N, (A i - B i)) =
        fun N : ℕ => (p * q)⁻¹ * ((p * q) * ∑ i ∈ Finset.range N, (A i - B i)) := by
      ext N; rw [inv_mul_cancel_left₀ hpq]
    rw [heq', div_eq_inv_mul]
    exact hdiff.const_mul (p * q)⁻¹
  have hstep_A : ∀ i : ℕ, A (i + 1) * ((k + i + 1 : ℕ) : ℝ) = A i * ((n + i : ℕ) : ℝ) * p := by
    intro i
    have hmc := mul_choose_sub (n + i) (l - 1) (by omega)
    rw [show n + i - (l - 1) = k + i + 1 by omega] at hmc
    have hmcR : ((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (l - 1) : ℝ) =
        (Nat.choose (n + i) (l - 1) : ℝ) * ((k + i + 1 : ℕ) : ℝ) := by exact_mod_cast hmc
    dsimp only [A]
    rw [show n + (i + 1) - 1 = n + i by omega, show k + (i + 1) = (k + i) + 1 by omega, pow_succ]
    calc
      (Nat.choose (n + i) (l - 1) : ℝ) * (p ^ (k + i) * p) * q ^ (l - 1) * ((k + i + 1 : ℕ) : ℝ)
        = ((Nat.choose (n + i) (l - 1) : ℝ) * ((k + i + 1 : ℕ) : ℝ)) * p ^ (k + i) * q ^ (l - 1) * p := by ring
      _ = (((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (l - 1) : ℝ)) * p ^ (k + i) * q ^ (l - 1) * p := by rw [hmcR]
      _ = _ := by ring
  have hstep_B : ∀ i : ℕ, B (i + 1) * ((l + i + 1 : ℕ) : ℝ) = B i * ((n + i : ℕ) : ℝ) * q := by
    intro i
    have hmc := mul_choose_sub (n + i) (k - 1) (by omega)
    rw [show n + i - (k - 1) = l + i + 1 by omega] at hmc
    have hmcR : ((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (k - 1) : ℝ) =
        (Nat.choose (n + i) (k - 1) : ℝ) * ((l + i + 1 : ℕ) : ℝ) := by exact_mod_cast hmc
    dsimp only [B]
    rw [show n + (i + 1) - 1 = n + i by omega, show i + 1 + l = (i + l) + 1 by omega, pow_succ]
    calc
      (Nat.choose (n + i) (k - 1) : ℝ) * p ^ (k - 1) * (q ^ (i + l) * q) * ((l + i + 1 : ℕ) : ℝ)
        = ((Nat.choose (n + i) (k - 1) : ℝ) * ((l + i + 1 : ℕ) : ℝ)) * p ^ (k - 1) * q ^ (i + l) * q := by ring
      _ = (((n + i : ℕ) : ℝ) * (Nat.choose (n + i - 1) (k - 1) : ℝ)) * p ^ (k - 1) * q ^ (i + l) * q := by rw [hmcR]
      _ = _ := by ring
  have hup : ∀ i : ℕ, B i ≤ A i → B (i + 1) ≤ A (i + 1) := by
    intro i hBA
    by_contra hltAB
    push Not at hltAB
    have hcross : A (i + 1) * B i < B (i + 1) * A i :=
      (mul_lt_mul_of_pos_right hltAB (hBpos i)).trans_le
        (mul_le_mul_of_nonneg_left hBA (hBpos (i + 1)).le)
    have hid : A (i + 1) * B i * ((k + i + 1 : ℕ) : ℝ) * q =
        B (i + 1) * A i * ((l + i + 1 : ℕ) : ℝ) * p := by
      calc
        A (i + 1) * B i * ((k + i + 1 : ℕ) : ℝ) * q
          = (A (i + 1) * ((k + i + 1 : ℕ) : ℝ)) * B i * q := by ring
        _ = (A i * ((n + i : ℕ) : ℝ) * p) * B i * q := by rw [hstep_A]
        _ = A i * (B i * ((n + i : ℕ) : ℝ) * q) * p := by ring
        _ = A i * (B (i + 1) * ((l + i + 1 : ℕ) : ℝ)) * p := by rw [hstep_B]
        _ = _ := by ring
    have hmul_c : A (i + 1) * B i * (((k + i + 1 : ℕ) : ℝ) * q) <
        B (i + 1) * A i * (((k + i + 1 : ℕ) : ℝ) * q) :=
      mul_lt_mul_of_pos_right hcross (mul_pos (by positivity) hq0)
    have hratio : ((l + i + 1 : ℕ) : ℝ) * p < ((k + i + 1 : ℕ) : ℝ) * q := by
      have hposBA : 0 ≤ B (i + 1) * A i := (mul_pos (hBpos (i + 1)) (hApos i)).le
      have hlt_prod : B (i + 1) * A i * (((l + i + 1 : ℕ) : ℝ) * p) <
          B (i + 1) * A i * (((k + i + 1 : ℕ) : ℝ) * q) := by
        linarith [hid, hmul_c]
      exact lt_of_mul_lt_mul_left hlt_prod hposBA
    have hmono : ∀ m ≤ i, ((l + m : ℕ) : ℝ) * p < ((k + m : ℕ) : ℝ) * q := by
      intro m hm
      have hklm : ((l + m : ℕ) : ℝ) * ((k + i + 1 : ℕ) : ℝ) <
          ((l + i + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) := by
        have hnat : (l + m) * (k + i + 1) < (l + i + 1) * (k + m) := by
          zify
          nlinarith only [show (l : ℤ) < k by omega, show (m : ℤ) ≤ i by omega]
        exact_mod_cast hnat
      have hpos_k : (0 : ℝ) < ((k + i + 1 : ℕ) : ℝ) := by positivity
      have hpos_km : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by positivity
      have h1 : ((l + m : ℕ) : ℝ) * p * ((k + i + 1 : ℕ) : ℝ) <
          ((l + i + 1 : ℕ) : ℝ) * p * ((k + m : ℕ) : ℝ) := by
        have := mul_lt_mul_of_pos_right hklm hp0
        linarith
      have h2 : ((l + i + 1 : ℕ) : ℝ) * p * ((k + m : ℕ) : ℝ) <
          ((k + i + 1 : ℕ) : ℝ) * q * ((k + m : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hratio hpos_km
      have h12 : (((l + m : ℕ) : ℝ) * p) * ((k + i + 1 : ℕ) : ℝ) <
          (((k + m : ℕ) : ℝ) * q) * ((k + i + 1 : ℕ) : ℝ) := by linarith
      exact lt_of_mul_lt_mul_right h12 hpos_k.le
    have hAB_j : ∀ j ≤ i, A j < B j := by
      intro j
      induction j with
      | zero =>
        intro _
        have hsym := choose_symm_mul k l hk1 hl1
        have hsymR : (k : ℝ) * (Nat.choose (k + l - 1) (l - 1) : ℝ) =
            (l : ℝ) * (Nat.choose (k + l - 1) (k - 1) : ℝ) := by exact_mod_cast hsym
        have h0eq : A 0 * ((k : ℝ) * q) = B 0 * ((l : ℝ) * p) := by
          dsimp only [A, B]
          simp only [Nat.add_zero, Nat.zero_add]
          have hq_l : q ^ (l - 1) * q = q ^ l := by rw [← pow_succ, show l - 1 + 1 = l by omega]
          have hp_k : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
          calc
            (Nat.choose (n - 1) (l - 1) : ℝ) * p ^ k * q ^ (l - 1) * ((k : ℝ) * q)
              = ((k : ℝ) * (Nat.choose (k + l - 1) (l - 1) : ℝ)) * p ^ k * (q ^ (l - 1) * q) := by ring
            _ = ((l : ℝ) * (Nat.choose (k + l - 1) (k - 1) : ℝ)) * p ^ k * q ^ l := by
              rw [hsymR, hq_l]
            _ = (Nat.choose (n - 1) (k - 1) : ℝ) * (p ^ (k - 1) * p) * q ^ l * (l : ℝ) := by
              rw [hp_k]; change _ = (Nat.choose (k + l - 1) (k - 1) : ℝ) * p ^ k * q ^ l * (l : ℝ); ring
            _ = (Nat.choose (n - 1) (k - 1) : ℝ) * p ^ (k - 1) * q ^ l * ((l : ℝ) * p) := by ring
        have h0ratio := hmono 0 (Nat.zero_le i)
        simp only [Nat.add_zero] at h0ratio
        have hkposR : (0 : ℝ) < (k : ℝ) * q := mul_pos (by positivity) hq0
        have hlt_0 : A 0 * ((k : ℝ) * q) < B 0 * ((k : ℝ) * q) :=
          h0eq.symm ▸ mul_lt_mul_of_pos_left h0ratio (hBpos 0)
        exact lt_of_mul_lt_mul_right hlt_0 hkposR.le
      | succ j ihj =>
        intro hj
        have hAjBj := ihj (by omega)
        have hm := hmono (j + 1) hj
        have hA_j1 := hstep_A j
        have hB_j1 := hstep_B j
        have hpos_kl : (0 : ℝ) < ((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ) := by positivity
        have hLHS : A (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ)) =
            A j * ((n + j : ℕ) : ℝ) * (p * ((l + (j + 1) : ℕ) : ℝ)) := by
          rw [show l + (j + 1) = l + j + 1 by omega]
          calc
            A (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ))
              = (A (j + 1) * ((k + j + 1 : ℕ) : ℝ)) * ((l + j + 1 : ℕ) : ℝ) := by ring
            _ = (A j * ((n + j : ℕ) : ℝ) * p) * ((l + j + 1 : ℕ) : ℝ) := by rw [hA_j1]
            _ = A j * ((n + j : ℕ) : ℝ) * (p * ((l + j + 1 : ℕ) : ℝ)) := by ring
        have hRHS : B (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ)) =
            B j * ((n + j : ℕ) : ℝ) * (q * ((k + (j + 1) : ℕ) : ℝ)) := by
          rw [show k + (j + 1) = k + j + 1 by omega]
          calc
            B (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ))
              = (B (j + 1) * ((l + j + 1 : ℕ) : ℝ)) * ((k + j + 1 : ℕ) : ℝ) := by ring
            _ = (B j * ((n + j : ℕ) : ℝ) * q) * ((k + j + 1 : ℕ) : ℝ) := by rw [hB_j1]
            _ = B j * ((n + j : ℕ) : ℝ) * (q * ((k + j + 1 : ℕ) : ℝ)) := by ring
        have h1 : A j * ((n + j : ℕ) : ℝ) < B j * ((n + j : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hAjBj (by positivity)
        have h2 : p * ((l + (j + 1) : ℕ) : ℝ) < q * ((k + (j + 1) : ℕ) : ℝ) := by linarith
        have h3 := mul_lt_mul'' h1 h2 (mul_pos (hApos j) (by positivity)).le
          (mul_pos hp0 (by positivity)).le
        have hfinal : A (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ)) <
            B (j + 1) * (((k + j + 1 : ℕ) : ℝ) * ((l + j + 1 : ℕ) : ℝ)) :=
          hLHS.symm ▸ hRHS.symm ▸ h3
        exact lt_of_mul_lt_mul_right hfinal hpos_kl.le
    exact (hAB_j i le_rfl).not_ge hBA
  have hex : ∃ i : ℕ, B i ≤ A i := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∀ N : ℕ, ∑ i ∈ Finset.range N, (A i - B i) ≤ 0 := fun N =>
      Finset.sum_nonpos fun i _ => sub_nonpos.mpr (hnone i).le
    have hlim_le : δ / (p * q) ≤ 0 := le_of_tendsto hS_lim (Eventually.of_forall hle0)
    have hpos : 0 < δ / (p * q) := div_pos hδ (mul_pos hp0 hq0)
    linarith
  classical
  let i0 := Nat.find hex
  have hi0_ge : ∀ i : ℕ, i0 ≤ i → B i ≤ A i := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction m with
    | zero => simpa using Nat.find_spec hex
    | succ m ihm => exact hup (i0 + m) (ihm (by omega))
  have hi0_lt : ∀ i : ℕ, i < i0 → A i < B i := fun i hi =>
    lt_of_not_ge (Nat.find_min hex hi)
  have hnonneg : ∀ N : ℕ, 0 ≤ ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i) -
      ((n + i0 : ℕ) : ℝ) * ∑ i ∈ Finset.range N, (A i - B i) := by
    intro N
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have heq_term : ((n + i : ℕ) : ℝ) * (A i - B i) - ((n + i0 : ℕ) : ℝ) * (A i - B i) =
        ((i : ℝ) - (i0 : ℝ)) * (A i - B i) := by push_cast; ring
    rw [heq_term]
    by_cases hi : i < i0
    · have h1 : (i : ℝ) - (i0 : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hi.le)
      have h2 : A i - B i ≤ 0 := sub_nonpos.mpr (hi0_lt i hi).le
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hge : i0 ≤ i := Nat.le_of_not_lt hi
      have h1 : 0 ≤ (i : ℝ) - (i0 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hge)
      have h2 : 0 ≤ A i - B i := sub_nonneg.mpr (hi0_ge i hge)
      exact mul_nonneg h1 h2
  have hlim_contr : Tendsto (fun N : ℕ =>
      ∑ i ∈ Finset.range N, ((n + i : ℕ) : ℝ) * (A i - B i) -
        ((n + i0 : ℕ) : ℝ) * ∑ i ∈ Finset.range N, (A i - B i))
      atTop (nhds (0 - ((n + i0 : ℕ) : ℝ) * (δ / (p * q)))) :=
    hW_lim.sub (hS_lim.const_mul _)
  have hle_lim : 0 ≤ 0 - ((n + i0 : ℕ) : ℝ) * (δ / (p * q)) :=
    ge_of_tendsto hlim_contr (Eventually.of_forall hnonneg)
  have hpos_prod : 0 < ((n + i0 : ℕ) : ℝ) * (δ / (p * q)) :=
    mul_pos (by positivity) (div_pos hδ (mul_pos hp0 hq0))
  linarith
