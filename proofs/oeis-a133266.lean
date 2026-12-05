import OMAStatements.S_oeis_a133266

namespace Proof_S_oeis_a133266

open Finset
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

/- Weighted divisor sums and the bounds for their total mass. -/

private lemma divisor_swap (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Icc 1 n, ∑ a ∈ t.divisorsAntidiagonal, f a.1 a.2) =
      ∑ d ∈ Icc 1 n, ∑ j ∈ Icc 1 (n / d), f d j := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.2.1, a.2.2⟩)
    (fun a _ => ⟨a.1 * a.2, (a.1, a.2)⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨t, d, j⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨ht₁, ht₂⟩, hmul, _⟩ := h
    have hd : 0 < d := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hmul
      omega
    have hj : 0 < j := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hmul
      omega
    refine ⟨⟨hd, ?_⟩, hj, (Nat.le_div_iff_mul_le hd).2 ?_⟩
    · calc
        d = d * 1 := by simp
        _ ≤ d * j := Nat.mul_le_mul_left _ hj
        _ = t := hmul
        _ ≤ n := ht₂
    · simpa [Nat.mul_comm, hmul] using ht₂
  · intro ⟨d, j⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hd, _⟩, hj, hjn⟩ := h
    have hp : 0 < d * j := Nat.mul_pos hd hj
    exact ⟨⟨hp, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).1 hjn⟩,
      trivial, hp.ne'⟩
  · intro ⟨t, d, j⟩ h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    simp [h.2.1]
  · intros
    rfl
  · intros
    rfl

private lemma log_divisor_sum (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, vonMangoldt p.1) = Real.log n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) ArithmeticFunction.vonMangoldt_mul_zeta
  change (vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
    ArithmeticFunction.log n at h
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply] at h
  refine (sum_congr rfl fun p hp => ?_).trans h
  have hz : p.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
  simp [hz]


private noncomputable def weight (n : ℕ) : ℝ := vonMangoldt n / n

private noncomputable def total (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, weight d

private lemma psi_sum_le (n : ℕ) : (∑ d ∈ Icc 1 n, vonMangoldt d) ≤ 6 * n := by
  have h := Chebyshev.psi_le_const_mul_self (x := n) (by positivity)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h₂ := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    norm_num at h₂ ⊢
    linarith
  have hz : Icc 0 n = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hz, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma log_factorial_swap (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ d ∈ Icc 1 n, vonMangoldt d * (n / d : ℕ) := by
  have hsum : ∑ t ∈ Icc 1 n, Real.log t = Real.log (n.factorial : ℝ) := by
    rw [← Real.log_prod]
    · congr 1
      rw [← Nat.cast_prod]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), Nat.cast_mul, ih, Nat.cast_mul, mul_comm]
    · intro i hi
      exact_mod_cast (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega)
  rw [← hsum]
  simp_rw [← log_divisor_sum]
  rw [divisor_swap n (fun d _ => vonMangoldt d)]
  simp [nsmul_eq_mul, mul_comm]

private lemma total_bounds {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ total n ∧ total n ≤ Real.log n + 6 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor₁ (d : ℕ) : (n / d : ℕ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hfloor₂ (d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (n / d : ℕ) + 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hd)).2
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le.trans_eq (Nat.mul_comm _ _)
  have hlog₁ : (n : ℝ) * (Real.log n - 1) ≤ Real.log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hp : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  have hlog₂ : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have heq : (n : ℝ) * total n = ∑ d ∈ Icc 1 n, vonMangoldt d * ((n : ℝ) / d) := by
    rw [total, mul_sum]
    apply sum_congr rfl
    intro d hd
    unfold weight
    ring
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    calc
      (n : ℝ) * (Real.log n - 1) ≤ _ := hlog₁
      _ = ∑ d ∈ Icc 1 n, vonMangoldt d * (n / d : ℕ) := log_factorial_swap n
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfloor₁ i) vonMangoldt_nonneg
      _ = (n : ℝ) * total n := heq.symm
  · apply le_of_mul_le_mul_left _ hpos
    rw [heq]
    calc
      _ ≤ ∑ d ∈ Icc 1 n, vonMangoldt d * ((n / d : ℕ) + 1 : ℝ) :=
        sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hfloor₂ i (mem_Icc.mp hi).1) vonMangoldt_nonneg
      _ = Real.log (n.factorial : ℝ) + ∑ d ∈ Icc 1 n, vonMangoldt d := by
        simp only [mul_add, mul_one, sum_add_distrib, log_factorial_swap]
      _ ≤ _ := by linarith [psi_sum_le n]



/- The difference of two residue indicators has a bounded running sum. -/

private def rr (n : ℕ) : Fin 30 := ⟨n % 30, Nat.mod_lt _ (by decide)⟩

private noncomputable def signal (a b : Fin 30) (i : ℕ) : ℝ :=
  (if rr i = a then 1 else 0) - if rr i = b then 1 else 0

private noncomputable def prefixSignal (a b : Fin 30) (i : ℕ) : ℝ :=
  if a < rr i ∧ rr i ≤ b then 1 else 0

private lemma prefix_step {a b : Fin 30} (hab : a < b) (i : ℕ) :
    prefixSignal a b (i + 1) - prefixSignal a b i = signal a b i := by
  have haddr : (rr (i+1)).val = if (rr i).val = 29 then 0 else (rr i).val + 1 := by
    change (i+1) % 30 = if i % 30 = 29 then 0 else i % 30 + 1
    split_ifs <;> omega
  have hab' : a.val < b.val := hab
  have ha := a.isLt
  have hb := b.isLt
  unfold prefixSignal signal
  change ((if a.val < (rr (i+1)).val ∧ (rr (i+1)).val ≤ b.val then (1:ℝ) else 0) -
    (if a.val < (rr i).val ∧ (rr i).val ≤ b.val then 1 else 0)) = _
  simp only [Fin.ext_iff]
  rw [haddr]
  have hi := (rr i).isLt
  split_ifs <;> norm_num <;> omega

private lemma signal_sum {a b : Fin 30} (hab : a < b) (n : ℕ) :
    ∑ i ∈ range n, signal a b i = prefixSignal a b n := by
  simp_rw [← prefix_step hab]
  rw [sum_range_sub]
  simp [prefixSignal, rr]

private lemma osc {a b : Fin 30} (hab : a < b) (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hpos : ∀ i ≥ m, 0 ≤ f i)
    (hmono : ∀ i ≥ m, f (i+1) ≤ f i) :
    -(f m) * prefixSignal a b m ≤ ∑ i ∈ Ico m n, f i * signal a b i ∧
      (∑ i ∈ Ico m n, f i * signal a b i) ≤ f m * (1 - prefixSignal a b m) := by
  have hp (i : ℕ) : 0 ≤ prefixSignal a b i ∧ prefixSignal a b i ≤ 1 := by
    unfold prefixSignal
    split_ifs <;> norm_num
  rcases hmn.eq_or_lt with rfl | hlt
  · simp only [Ico_self, sum_empty]
    constructor
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos _ le_rfl)) (hp _).1
    · exact mul_nonneg (hpos _ le_rfl) (sub_nonneg.mpr (hp _).2)
  have hparts := Finset.sum_Ico_by_parts f (signal a b) hlt
  simp only [smul_eq_mul, signal_sum hab] at hparts
  rw [hparts]
  have htel : ∑ i ∈ Ico m (n - 1), (f i - f (i + 1)) = f m - f (n - 1) := by
    rw [sum_Ico_eq_sub _ (by omega), sum_range_sub', sum_range_sub']
    ring
  have hl : 0 ≤ ∑ i ∈ Ico m (n - 1), (f i - f (i+1)) * prefixSignal a b (i+1) :=
    sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hmono i (mem_Ico.mp hi).1)) (hp _).1
  have hu : (∑ i ∈ Ico m (n - 1), (f i - f (i+1)) * prefixSignal a b (i+1)) ≤
      f m - f (n - 1) := by
    rw [← htel]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right
      (sub_nonneg.mpr (hmono i (mem_Ico.mp hi).1)) (hp _).2
  have hn₁ := hpos (n-1) (by omega)
  have hx := mul_nonneg hn₁ (hp n).1
  have hy := mul_le_of_le_one_right hn₁ (hp n).2
  have hneg : (∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) * prefixSignal a b (i + 1)) =
      -(∑ i ∈ Ico m (n - 1), (f i - f (i+1)) * prefixSignal a b (i+1)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hneg]
  constructor <;> linarith

private noncomputable def residueSum (f : ℕ → ℝ) (a : Fin 30) (n : ℕ) :=
  ∑ i ∈ Icc 1 n, if rr i = a then f i else 0

private lemma diff_as_signal (f : ℕ → ℝ) (a b : Fin 30) (n : ℕ) :
    residueSum f a n - residueSum f b n = ∑ i ∈ Ico 1 (n+1), f i * signal a b i := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [residueSum, residueSum, he, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold signal; split_ifs <;> ring

private lemma abs_signal_sum {a b : Fin 30} (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hpos : ∀ i ≥ m, 0 ≤ f i) (hmono : ∀ i ≥ m, f (i+1) ≤ f i) :
    |∑ i ∈ Ico m n, f i * signal a b i| ≤ f m := by
  have haux : ∀ {a b : Fin 30}, a < b →
      |∑ i ∈ Ico m n, f i * signal a b i| ≤ f m := by
    intro a b hh
    obtain ⟨hl, hu⟩ := osc hh f hmn hpos hmono
    unfold prefixSignal at hl hu
    split_ifs at hl hu <;> simp at hl hu <;> rw [abs_le] <;> constructor <;>
      linarith [hpos m le_rfl]
  rcases lt_trichotomy a b with h | rfl | h
  · exact haux h
  · simp [signal, hpos m le_rfl]
  · have he : (∑ i ∈ Ico m n, f i * signal a b i) = -(∑ i ∈ Ico m n, f i * signal b a i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by unfold signal; ring
    rw [he, abs_neg]
    exact haux h

private noncomputable def harmon (a : Fin 30) (n : ℕ) :=
  residueSum (fun i => (1 : ℝ) / i) a n

private lemma Htail (a b : Fin 30) {m n : ℕ} (hmn : m ≤ n) :
    |(harmon a n - harmon b n) - (harmon a m - harmon b m)| ≤ 1 / ((m : ℝ) + 1) := by
  unfold harmon
  rw [diff_as_signal, diff_as_signal, ← sum_Ico_consecutive _ (by omega : 1 ≤ m + 1)
    (by omega : m + 1 ≤ n + 1), add_sub_cancel_left]
  rw [← Nat.cast_add_one]
  exact abs_signal_sum _ (by omega)
    (fun i hi => by positivity)
    (fun i hi => by
      apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega))
      exact_mod_cast Nat.le_succ i)

private lemma Hsmall (a : Fin 30) (ha : 0 < a.val) (n : ℕ) :
    0 ≤ harmon a n - harmon 29 n ∧ harmon a n - harmon 29 n ≤ 1 / (a.val : ℝ) := by
  rcases eq_or_lt_of_le (show a ≤ 29 from Nat.le_of_lt_succ a.isLt) with rfl | ha'
  · simp [sub_self]
  unfold harmon
  rw [diff_as_signal]
  by_cases hn : a.val ≤ n + 1
  · have he : (∑ i ∈ Ico 1 a.val, (1 : ℝ) / i * signal a 29 i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hil := (mem_Ico.mp hi).2
      have hr : (rr i).val = i := Nat.mod_eq_of_lt (by have := a.isLt; omega)
      have h₁ : rr i ≠ a := fun h => by have := congrArg Fin.val h; omega
      have h₂ : rr i ≠ 29 := fun h => by have := congrArg Fin.val h; change _ = 29 at this; have := a.isLt; omega
      simp [signal, h₁, h₂]
    rw [← sum_Ico_consecutive _ ha hn, he, zero_add]
    have hb : prefixSignal a 29 a.val = 0 := by
      have : rr a.val = a := by apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt
      simp [prefixSignal, this]
    have h := osc ha' (fun i => (1 : ℝ) / i) hn
      (fun i hi => by positivity)
      (fun i hi => by
        apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega))
        exact_mod_cast Nat.le_succ i)
    simpa [hb] using h
  · have he : (∑ i ∈ Ico 1 (n+1), (1 : ℝ) / i * signal a 29 i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hil := (mem_Ico.mp hi).2
      have hr : (rr i).val = i := Nat.mod_eq_of_lt (by have := a.isLt; omega)
      have h₁ : rr i ≠ a := fun h => by have := congrArg Fin.val h; omega
      have h₂ : rr i ≠ 29 := fun h => by have := congrArg Fin.val h; change _ = 29 at this; have := a.isLt; omega
      simp [signal, h₁, h₂]
    rw [he]
    constructor <;> positivity

private lemma Hone {n : ℕ} (hn : 28 ≤ n) : (28 : ℝ)/29 ≤ harmon 1 n - harmon 29 n := by
  have h : harmon 1 28 - harmon 29 28 = 1 := by
    norm_num [harmon, residueSum, rr, Finset.sum_Icc_succ_top, Fin.ext_iff, Fin.val_natCast]
  have ht := Htail 1 29 hn
  rw [h, abs_le] at ht
  norm_num at ht
  linarith

private lemma logsignal (a b : Fin 30) (ha : a ≠ 2) (hb : b ≠ 2) (n : ℕ) :
    |residueSum (fun i => Real.log i / i) a n -
      residueSum (fun i => Real.log i / i) b n| ≤ 1 := by
  rw [diff_as_signal]
  let f : ℕ → ℝ := fun i => Real.log i / i
  change |∑ i ∈ Ico 1 (n+1), f i * signal a b i| ≤ 1
  have hzero (i : ℕ) (hi : i ∈ Ico 1 3) : f i * signal a b i = 0 := by
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    interval_cases i
    · simp [f]
    · simp [signal, rr, Ne.symm ha, Ne.symm hb]
  by_cases hn : 3 ≤ n+1
  · rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 3) hn, sum_eq_zero hzero, zero_add]
    apply (abs_signal_sum f hn (fun i hi => by positivity) ?_).trans
    · apply div_le_one_of_le₀
      · have h := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
        norm_num [f] at *
        linarith
      · norm_num
    · intro i hi
      have h₁ : (3 : ℝ) ≤ i := by exact_mod_cast hi
      have h₂ : (i : ℝ) ≤ (↑(i + 1) : ℝ) := by exact_mod_cast Nat.le_succ i
      exact Real.log_div_self_antitoneOn (Real.exp_one_lt_three.le.trans h₁)
        (Real.exp_one_lt_three.le.trans (h₁.trans h₂)) h₂
  · rw [sum_eq_zero fun i hi => hzero i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1, by
        have := (mem_Ico.mp hi).2
        omega⟩), abs_zero]
    norm_num


private def residues : Finset (Fin 30) := {1, 7, 11, 13, 17, 19, 23, 29}

private def rdiv (a u : Fin 30) : Fin 30 := a * u ^ 3

private lemma rr_mul (d j : ℕ) : rr (d*j) = rr d * rr j := by
  apply Fin.ext
  exact Nat.mul_mod _ _ _

private lemma mul_unit : ∀ u v : Fin 30, u*v ∈ residues → u ∈ residues ∧ v ∈ residues := by
  decide

private lemma rdiv_spec : ∀ a ∈ residues, ∀ u ∈ residues, ∀ v : Fin 30,
    (u * v = a ↔ v = rdiv a u) := by decide

private lemma rdiv_maps : ∀ a ∈ residues, ∀ u ∈ residues,
    rdiv a u ∈ residues ∧ rdiv a (rdiv a u) = u := by decide

private noncomputable def W (a : Fin 30) (n : ℕ) := residueSum weight a n

private noncomputable def D (a : Fin 30) (n : ℕ) :=
  residueSum (fun i => Real.log i / i) a n

private lemma log_residue_swap {a : Fin 30} (ha : a ∈ residues) (n : ℕ) :
    D a n = ∑ d ∈ Icc 1 n, if rr d ∈ residues then
      weight d * harmon (rdiv a (rr d)) (n/d) else 0 := by
  unfold D residueSum
  calc
    _ = ∑ t ∈ Icc 1 n, ∑ b ∈ t.divisorsAntidiagonal,
        if rr (b.1*b.2) = a then weight b.1 * (1 / (b.2 : ℝ)) else 0 := by
      apply sum_congr rfl
      intro t ht
      dsimp only
      rw [← log_divisor_sum, sum_div]
      symm
      have hs := sum_ite_irrel (rr t = a) t.divisorsAntidiagonal
        (fun i => vonMangoldt i.1 / (t : ℝ)) (fun _ => 0)
      rw [sum_const_zero] at hs
      rw [← hs]
      apply sum_congr rfl
      intro b hb
      have hh := (Nat.mem_divisorsAntidiagonal.mp hb).1
      rw [hh]
      split_ifs
      · rw [← hh, Nat.cast_mul, weight, div_mul_eq_div_mul_one_div]
      · rfl
    _ = ∑ d ∈ Icc 1 n, ∑ j ∈ Icc 1 (n/d),
        if rr (d*j) = a then weight d * (1 / (j : ℝ)) else 0 :=
      divisor_swap n (fun d j => if rr (d*j) = a then weight d * (1 / (j : ℝ)) else 0)
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [harmon, residueSum, mul_sum]
      by_cases hu : rr d ∈ residues
      · rw [if_pos hu]
        apply sum_congr rfl
        intro j hj
        simp [rr_mul, rdiv_spec a ha (rr d) hu, mul_ite]
      · rw [if_neg hu]
        apply sum_eq_zero
        intro j hj
        rw [if_neg]
        intro hj'
        exact hu (mul_unit _ _ (by rwa [← rr_mul, hj'])).1

private noncomputable def approx (a : Fin 30) (n : ℕ) :=
  ∑ d ∈ Icc 1 n, if rr d ∈ residues then weight d * harmon (rdiv a (rr d)) n else 0

private lemma approx_by_residue {a : Fin 30} (ha : a ∈ residues) (n : ℕ) :
    approx a n = ∑ r ∈ residues, harmon r n * W (rdiv a r) n := by
  rw [approx, ← sum_filter, ← sum_fiberwise_eq_sum_filter _ residues rr]
  trans ∑ u ∈ residues, harmon (rdiv a u) n * W u n
  · apply sum_congr rfl
    intro u hu
    rw [W, residueSum, ← sum_filter, mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2, mul_comm]
  · refine sum_bij' (fun u _ => rdiv a u) (fun u _ => rdiv a u)
      (fun u hu => (rdiv_maps a ha u hu).1) (fun u hu => (rdiv_maps a ha u hu).1)
      (fun u hu => (rdiv_maps a ha u hu).2) (fun u hu => (rdiv_maps a ha u hu).2) ?_
    intro u hu
    rw [(rdiv_maps a ha u hu).2]

private lemma difference_error {a b : Fin 30} (ha : a ∈ residues) (hb : b ∈ residues)
    {n : ℕ} (hn : 0 < n) :
    |(approx a n - approx b n) - (D a n - D b n)| ≤ 6 := by
  rw [approx, approx, log_residue_swap ha, log_residue_swap hb]
  simp only [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hψ := psi_sum_le n
  refine le_trans (sum_le_sum (g := fun d => vonMangoldt d / n) fun d hd => ?_) ?_
  · by_cases hu : rr d ∈ residues
    · simp only [if_pos hu, ← mul_sub, abs_mul, abs_of_nonneg
        (show 0 ≤ weight d by unfold weight; positivity)]
      refine (mul_le_mul_of_nonneg_left
        (Htail (rdiv a (rr d)) (rdiv b (rr d)) (Nat.div_le_self n d))
        (by unfold weight; positivity)).trans ?_
      rw [weight, ← div_mul_eq_div_mul_one_div]
      have hdn : n < d * (n / d + 1) := Nat.lt_mul_div_succ n (mem_Icc.mp hd).1
      apply div_le_div_of_nonneg_left vonMangoldt_nonneg hpos
      exact_mod_cast hdn.le
    · simp [hu, div_nonneg vonMangoldt_nonneg hpos.le]
  · rw [← sum_div]
    apply (div_le_iff₀ hpos).2
    exact hψ

private lemma sum_W_perm {a : Fin 30} (ha : a ∈ residues) (n : ℕ) :
    (∑ r ∈ residues, W (rdiv a r) n) = ∑ r ∈ residues, W r n := by
  refine sum_bij' (fun u _ => rdiv a u) (fun u _ => rdiv a u)
    (fun u hu => (rdiv_maps a ha u hu).1) (fun u hu => (rdiv_maps a ha u hu).1)
    (fun u hu => (rdiv_maps a ha u hu).2) (fun u hu => (rdiv_maps a ha u hu).2)
    (fun _ _ => rfl)

private lemma residues_pos : ∀ r ∈ residues, 0 < (r : Fin 30).val := by decide
private lemma residues_ne_two : ∀ r ∈ residues, (r : Fin 30) ≠ 2 := by decide
private lemma rdiv_one : ∀ r ∈ residues, rdiv r 1 = r := by decide

private lemma coefficient_sum :
    (∑ r ∈ residues.erase 1, (1 : ℝ) / (r.val : ℝ)) ≤ 51 / 100 := by
  rw [show residues.erase 1 = ({7, 11, 13, 17, 19, 23, 29} : Finset (Fin 30)) by decide]
  rw [sum_insert (show (7 : Fin 30) ∉ ({11, 13, 17, 19, 23, 29} : Finset (Fin 30)) by decide),
    sum_insert (show (11 : Fin 30) ∉ ({13, 17, 19, 23, 29} : Finset (Fin 30)) by decide),
    sum_insert (show (13 : Fin 30) ∉ ({17, 19, 23, 29} : Finset (Fin 30)) by decide),
    sum_insert (show (17 : Fin 30) ∉ ({19, 23, 29} : Finset (Fin 30)) by decide),
    sum_insert (show (19 : Fin 30) ∉ ({23, 29} : Finset (Fin 30)) by decide),
    sum_insert (show (23 : Fin 30) ∉ ({29} : Finset (Fin 30)) by decide), sum_singleton]
  norm_num [Fin.val_natCast]

/- The harmonic coefficient of 1 dominates those of the other residues. -/
private lemma balance {n : ℕ} (hn : 28 ≤ n) {a b : Fin 30}
    (ha : a ∈ residues) (hb : b ∈ residues) : W a n - W b n ≤ 18 := by
  have hne : residues.Nonempty := ⟨1, by decide⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image residues (fun r => W r n) hne
  obtain ⟨v, hv, hmin⟩ := exists_min_image residues (fun r => W r n) hne
  let δ := W u n - W v n
  have hδ : 0 ≤ δ := sub_nonneg.mpr (hmax v hv)
  have hup : |approx u n - approx v n| ≤ 7 := by
    have he := difference_error hu hv (by omega : 0 < n)
    have hd := logsignal u v (residues_ne_two u hu) (residues_ne_two v hv) n
    change |D u n - D v n| ≤ 1 at hd
    rw [show approx u n - approx v n =
      ((approx u n - approx v n) - (D u n - D v n)) + (D u n - D v n) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  let C := fun r => harmon r n - harmon 29 n
  have heq : approx u n - approx v n =
      ∑ r ∈ residues, C r * (W (rdiv u r) n - W (rdiv v r) n) := by
    rw [approx_by_residue hu, approx_by_residue hv]
    simp only [C, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum,
      sum_W_perm hu, sum_W_perm hv]
    ring
  have hlow : (28 : ℝ) / 29 * δ - (51/100 : ℝ) * δ ≤ approx u n - approx v n := by
    rw [heq, ← sum_erase_add _ _ (show (1 : Fin 30) ∈ residues by decide),
      rdiv_one u hu, rdiv_one v hv]
    have hfirst : (28 : ℝ) / 29 * δ ≤ C 1 * δ :=
      mul_le_mul_of_nonneg_right (Hone hn) hδ
    have hrest : -(51/100 : ℝ) * δ ≤
        ∑ r ∈ residues.erase 1, C r * (W (rdiv u r) n - W (rdiv v r) n) := by
      refine le_trans ?_ (sum_le_sum (f := fun r => - ((1 : ℝ) / (r.val : ℝ)) * δ) fun r hr => ?_)
      · rw [← sum_mul, sum_neg_distrib]
        linarith [mul_le_mul_of_nonneg_right coefficient_sum hδ]
      · have hr' := mem_of_mem_erase hr
        obtain ⟨hc₀, hc₁⟩ := Hsmall r (residues_pos r hr') n
        change 0 ≤ C r at hc₀
        change C r ≤ 1 / (r.val : ℝ) at hc₁
        have hru := hmin _ (rdiv_maps u hu r hr').1
        have hrv := hmax _ (rdiv_maps v hv r hr').1
        calc
          _ ≤ -(C r) * δ := mul_le_mul_of_nonneg_right (neg_le_neg hc₁) hδ
          _ = C r * (-δ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [δ]; linarith) hc₀
    change _ ≤ _ + C 1 * δ
    linarith
  have hδle : δ ≤ 18 := by
    have hh := (le_abs_self _).trans hup
    linarith
  linarith [hmax a ha, hmin b hb]

private lemma sum_band (f : ℕ → ℝ) {x y : ℕ} (hxy : x ≤ y) (hx : 1 ≤ x) :
    (∑ i ∈ Icc 1 y, f i) - (∑ i ∈ Icc 1 x, f i) = ∑ i ∈ Ioc x y, f i := by
  have h := sum_sdiff (f := f) (Icc_subset_Icc_right hxy : Icc 1 x ⊆ Icc 1 y)
  have hs : Icc 1 y \ Icc 1 x = Ioc x y := by
    ext i
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    omega
  rw [hs] at h
  linarith

private lemma unit_iff : ∀ r : Fin 30, r ∈ residues ↔ r.val.Coprime 30 := by decide

private lemma prime_has_residue {p : ℕ} (hp : p.Prime) (hbig : 5 < p) : rr p ∈ residues := by
  rw [unit_iff]
  change (p % 30).Coprime 30
  change Nat.gcd (p % 30) 30 = 1
  rw [← Nat.gcd_rec 30 p, Nat.gcd_comm 30 p]
  change p.Coprime 30
  rw [hp.coprime_iff_not_dvd]
  intro hd
  rcases hp.dvd_mul.mp (show p ∣ 2 * (3 * 5) from hd) with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega

/- The logarithmic mass in a wide interval exceeds the contribution of the other
residue classes and composite prime powers if the chosen class lacks a prime. -/
private lemma large_window {k : ℕ} (hk : 2 ^ 1024 ≤ k) {a : Fin 30}
    (ha : a ∈ residues) :
    ∃ p : ℕ, p.Prime ∧ rr p = a ∧ 60 * k < p ∧ p ≤ 10 * k^2 := by
  let x := 60*k
  let y := k*k.sqrt
  have hkpos : 0 < k := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hk
  have hs : 2 ^ 512 ≤ k.sqrt :=
    Nat.le_sqrt.mpr ((pow_add (2 : ℕ) 512 512) ▸ hk)
  have hxy : x ≤ y := by
    apply (show 60*k ≤ k*k.sqrt from ?_)
    rw [mul_comm 60 k]
    apply Nat.mul_le_mul_left
    exact (show 60 ≤ (2:ℕ)^6 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 512)).trans hs)
  have hx : 28 ≤ x := by dsimp [x]; omega
  have hy : 28 ≤ y := hx.trans hxy
  have hyupper : y ≤ 10 * k^2 := by
    have hs' : k.sqrt ≤ k := Nat.sqrt_le_self k
    dsimp [y]
    nlinarith [Nat.mul_le_mul_left k hs']
  by_contra hnone
  have hno (i : ℕ) (hi : i ∈ Ioc x y) (hr : rr i = a) : ¬ i.Prime := by
    intro hp
    exact hnone ⟨i, hp, hr, (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hyupper⟩
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hsp : (0 : ℝ) < k.sqrt := by exact_mod_cast (show 0 < k.sqrt from Nat.sqrt_pos.mpr hkpos)
  have h60 : Real.log 60 ≤ 6 := by
    calc
      _ ≤ Real.log ((2 : ℝ)^6) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 6 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
  have hlogs : (512 : ℝ) * Real.log 2 ≤ Real.log (k.sqrt : ℝ) := by
    rw [← show Real.log ((2 : ℝ)^512) = (512 : ℝ) * Real.log 2 by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hs)
  have hgap : Real.log (y : ℝ) - Real.log (x : ℝ) > 320 := by
    dsimp [y, x]
    push_cast
    rw [Real.log_mul hkp.ne' hsp.ne', Real.log_mul (by norm_num : (60 : ℝ) ≠ 0) hkp.ne']
    linarith [Real.log_two_gt_d9]
  have hsq : (y : ℝ)^2 ≤ (k : ℝ)^3 := by
    have hh := Nat.mul_le_mul_left (k^2) (Nat.sqrt_le' k)
    exact_mod_cast (show y^2 ≤ k^3 by
      rw [show y^2 = k^2 * k.sqrt ^ 2 by dsimp [y]; ring, show k^3 = k^2 * k by ring]
      exact hh)
  have hrpow : (y : ℝ) ^ (2/3 : ℝ) ≤ k := by
    have h := Real.rpow_le_rpow (show 0 ≤ (y : ℝ)^2 by positivity) hsq
      (show (0 : ℝ) ≤ 1/3 by norm_num)
    rw [← Real.rpow_natCast (y : ℝ) 2, ← Real.rpow_natCast (k : ℝ) 3,
      ← Real.rpow_mul hypos.le, ← Real.rpow_mul hkp.le] at h
    norm_num at h
    exact h
  have hpowers : (∑ i ∈ Ioc 0 y with ¬i.Prime, vonMangoldt i) ≤ 12 * k := by
    have h := Chebyshev.psi_sub_theta_le (x := y) (by exact_mod_cast (show 1 ≤ y by omega))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
    refine h.trans ?_
    have hlog := Real.log_le_rpow_div hypos.le (show (0 : ℝ) < 1/6 by norm_num)
    calc
      _ ≤ 2 * (y : ℝ).sqrt * ((y : ℝ) ^ (1/6 : ℝ) / (1/6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 12 * (y : ℝ) ^ (2/3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (2/3 : ℝ) = 1/2 + 1/6 by norm_num, Real.rpow_add hypos]
        ring
      _ ≤ _ := by linarith
  have hpowweight : (∑ i ∈ Ioc x y with ¬i.Prime, weight i) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ Ioc x y with ¬i.Prime, vonMangoldt i / (x : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg hxpos
          (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hi).1).1.le)
      _ ≤ (∑ i ∈ Ioc 0 y with ¬i.Prime, vonMangoldt i) / (x : ℝ) := by
        rw [← sum_div]
        apply div_le_div_of_nonneg_right _ hxpos.le
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨⟨hlo, hhi⟩, hp⟩ := (show (x < i ∧ i ≤ y) ∧ ¬i.Prime by simpa using hi)
          simp [hhi, hp, show 0 < i by omega]
        · intros
          exact vonMangoldt_nonneg
      _ ≤ _ := by
        apply (div_le_iff₀ hxpos).2
        dsimp [x]
        push_cast
        linarith
  have hres (r : Fin 30) :
      W r y - W r x = ∑ i ∈ Ioc x y with rr i = r, weight i := by
    unfold W residueSum
    rw [sum_band _ hxy (by omega), sum_filter]
  have htarget : W a y - W a x ≤ 1 := by
    rw [hres]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hpowweight
    · intro i hi
      obtain ⟨hi, hr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, hno i hi hr⟩
    · intros
      unfold weight
      positivity
  have hbound (r : Fin 30) (hr : r ∈ residues) : W r y - W r x ≤ 37 := by
    linarith [balance hy hr ha, balance hx ha hr]
  have hunits : (∑ i ∈ Ioc x y with rr i ∈ residues, weight i) ≤ 296 := by
    rw [← sum_fiberwise_eq_sum_filter _ residues rr]
    simp_rw [← hres]
    calc
      _ ≤ ∑ _r ∈ residues, (37 : ℝ) := sum_le_sum hbound
      _ = 296 := by
        have hc : #residues = 8 := by decide
        norm_num [hc]
  have hall : total y - total x ≤ 297 := by
    unfold total
    rw [sum_band _ hxy (by omega)]
    calc
      _ ≤ ∑ i ∈ Ioc x y, ((if rr i ∈ residues then weight i else 0) +
          (if ¬i.Prime then weight i else 0)) := by
        apply sum_le_sum
        intro i hi
        have hnonneg : 0 ≤ weight i := by unfold weight; positivity
        by_cases hu : rr i ∈ residues
        · rw [if_pos hu]
          split_ifs <;> linarith
        · have hnp : ¬i.Prime := fun hp => hu (prime_has_residue hp (by
              have := (mem_Ioc.mp hi).1
              omega))
          simp [hu, hnp]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        linarith
  linarith [(total_bounds (n := y) (by omega)).1, (total_bounds (n := x) (by omega)).2]



/- Proth primality certificate proved by considering the order modulo a prime factor. -/
private lemma proth (p b k e a : ℕ) (hp : p = b * 2 ^ (k+1) + 1)
    (he : e = b * 2 ^ k) (hb : 0 < b) (hsmall : b < 2 ^ (k+1))
    (ha : (a : ZMod p) ^ e = -1) : p.Prime := by
  by_contra hnp
  have hpos : 1 < p := by
    rw [hp]
    have h : 0 < b * 2 ^ (k+1) := by positivity
    omega
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime hpos.ne'
  have hdiv : q ∣ p := Nat.minFac_dvd _
  have hqbig : 2 < q := by
    have hodd : p % 2 = 1 := by rw [hp, pow_succ, ← mul_assoc, Nat.add_mod]; simp
    have hne : q ≠ 2 := fun hh => by
      rw [hh, Nat.dvd_iff_mod_eq_zero, hodd] at hdiv
      omega
    have := hq.two_le
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hqbig⟩
  have haq : (a : ZMod q) ^ e = -1 := by
    simpa only [map_pow, map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom hdiv (ZMod q)) ha
  have hz : (a : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by rw [he]; positivity)] at haq
    exact one_ne_zero (by linear_combination haq)
  have hd : orderOf (a : ZMod q) ∣ b * 2 ^ (k+1) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ]
    have hh : b * (2 ^ k * 2) = e + e := by rw [he]; ring
    rw [hh, pow_add, haq]
    ring
  have hnd : ¬orderOf (a : ZMod q) ∣ e := fun h =>
    ZMod.neg_one_ne_one (haq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  have hieq : i = k+1 := by
    by_contra hi
    apply hnd
    rw [he, ← huv]
    exact Nat.mul_dvd_mul hu (Nat.pow_dvd_pow _ (by omega))
  have hdq : 2 ^ (k+1) ∣ q - 1 := by
    rw [← hieq]
    exact (dvd_of_mul_left_dvd (show u * 2 ^ i ∣ q - 1 by
      rw [huv]
      exact ZMod.orderOf_dvd_card_sub_one hz))
  have hle : 2 ^ (k+1) + 1 ≤ q := by
    have := Nat.le_of_dvd (show 0 < q - 1 by omega) hdq
    omega
  have hsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  rw [hp] at hsq
  nlinarith only [hle, hsmall, hsq, show 0 < 2 ^ (k+1) by positivity,
    Nat.mul_le_mul hle hle,
    Nat.mul_le_mul_right (2 ^ (k+1)) (show b + 1 ≤ 2 ^ (k+1) by omega)]


/- The prime certificates cover consecutive ranges of k up to the analytic bound. -/


set_option maxRecDepth 10000 in
section
set_option maxHeartbeats 3000000 in
section

private lemma cutoff_eq : (2 : ℕ)^1024 = 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216 := rfl

private lemma proth_factor_bound {b k : ℕ} (hb : b < 4194304) (hk : 22 ≤ k) : b < 2^k :=
  hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)

private lemma window_witness {L U k p : ℕ} {a : Fin 30} (hL : L ≤ k) (hU : k ≤ U)
    (hp : p.Prime) (ha : rr p = a) (hl : 60*U < p) (hh : p ≤ 10*L^2) :
    ∃ p : ℕ, p.Prime ∧ rr p = a ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  exact ⟨p, hp, ha, (Nat.mul_le_mul_left _ hU).trans_lt hl,
    hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))⟩

private lemma witness_1_0 : Nat.Prime 421 := by
  norm_num

private lemma witness_1_1 : Nat.Prime 631 := by
  norm_num

private lemma witness_1_2 : Nat.Prime 1201 := by
  norm_num

private lemma witness_1_3 : Nat.Prime 4261 := by
  norm_num

private lemma witness_1_4 : Nat.Prime 51721 := by
  norm_num

private lemma witness_1_5 : Nat.Prime 7447681 := by
  norm_num

private lemma witness_1_6 : Nat.Prime 154062028801 := by
  apply proth (b := 146925) (k := 19) (e := 77031014400) (a := 11)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_1_7 : Nat.Prime 65928740302844067841 := by
  apply proth (b := 3747615) (k := 43) (e := 32964370151422033920) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_1_8 : Nat.Prime 12068515421400830629421183262397562881 := by
  apply proth (b := 2380095) (k := 101) (e := 6034257710700415314710591631198781440) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_1_9 : Nat.Prime 404075364710378783570909128370167173525176563919751898699447147482316801 := by
  apply proth (b := 3836925) (k := 215) (e := 202037682355189391785454564185083586762588281959875949349723573741158400) (a := 13)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_1_10 : Nat.Prime 453386550892708296678244018229619608433446465917834400494812604582150199340265214865007295875418044721035494774404708638657796885645214351361 := by
  apply proth (b := 2495115) (k := 445) (e := 226693275446354148339122009114809804216723232958917200247406302291075099670132607432503647937709022360517747387202354319328898442822607175680) (a := 17)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_1_11 : Nat.Prime 569795320850683547151233605434784071703198939595787250199688330958686741913795346611267093747928927972078499914250634600521217875562588022744478278541310812382334213689100367401503857776058624784616173032425891834214425467001480263044464219690083596662487011984913648171362549761 := by
  apply proth (b := 2106555) (k := 904) (e := 284897660425341773575616802717392035851599469797893625099844165479343370956897673305633546873964463986039249957125317300260608937781294011372239139270655406191167106844550183700751928888029312392308086516212945917107212733500740131522232109845041798331243505992456824085681274880) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_1_12 : Nat.Prime 900983669201164208715111084593614000024993889738475552983166536322266786360379227375821023117064787506341273875388263604127155203312432523028085052248836777900229309199755371038671776362350717088773780892404577504698010273761262501030330888894265998403332672932453646240525291262355652975270735115792504508828352554863999115669400976578822267928864129861874124187794782709045252923589712708783568149145831696091489705118829816304031757495446082512042151370903803097786462885037721099300287777057039340436404747114250566654884725393000658346198972340633601 := by
  apply proth (b := 3006525) (k := 1821) (e := 450491834600582104357555542296807000012496944869237776491583268161133393180189613687910511558532393753170636937694131802063577601656216261514042526124418388950114654599877685519335888181175358544386890446202288752349005136880631250515165444447132999201666336466226823120262645631177826487635367557896252254414176277431999557834700488289411133964432064930937062093897391354522626461794856354391784074572915848045744852559414908152015878747723041256021075685451901548893231442518860549650143888528519670218202373557125283327442362696500329173099486170316800) (a := 11)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_1 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (1 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_1_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 10
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_1_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 20
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_1_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 71
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_1_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 862
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_1_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 124128
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_1_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 2567700480
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_1_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 1098812338380734464
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_1_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 201141923690013843823686387706626048
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_1_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 6734589411839646392848485472836119558752942731995864978324119124705280
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_1_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 7556442514878471611304066970493660140557441098630573341580210076369169989004420247750121597923634078683924912906745143977629948094086905856
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_1_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 9496588680844725785853893423913067861719982326596454169994805515978112365229922443521118229132148799534641665237510576675353631259376467045741304642355180206372236894818339456691730962934310413076936217207098197236907091116691337717407736994834726611041450199748560802856042496
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_1_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 15016394486686070145251851409893566667083231495641259216386108938704446439339653789597017051951079791772354564589804393402119253388540542050468084204147279631670488486662589517311196272705845284812896348206742958411633504562687708350505514814904433306722211215540894104008754854372594216254512251929875075147139209247733318594490016276313704465481068831031235403129913045150754215393161878479726135819097194934858161751980496938400529291590768041867369189515063384963107714750628684988338129617617322340606745785237509444248078756550010972436649539010560 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_1_12 (by decide) (by decide) (by decide)
private lemma witness_7_0 : Nat.Prime 487 := by
  norm_num

private lemma witness_7_1 : Nat.Prime 787 := by
  norm_num

private lemma witness_7_2 : Nat.Prime 1867 := by
  norm_num

private lemma witness_7_3 : Nat.Prime 10177 := by
  norm_num

private lemma witness_7_4 : Nat.Prime 288997 := by
  norm_num

private lemma witness_7_5 : Nat.Prime 230916097 := by
  apply proth (b := 7047) (k := 14) (e := 115458048) (a := 5)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_7_6 : Nat.Prime 148116577714177 := by
  apply proth (b := 2207109) (k := 25) (e := 74058288857088) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_7_7 : Nat.Prime 60929983057088196888231937 := by
  apply proth (b := 3303021) (k := 63) (e := 30464991528544098444115968) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_7_8 : Nat.Prime 10308472078937233669600710008130375728371247087617 := by
  apply proth (b := 3697983) (k := 140) (e := 5154236039468616834800355004065187864185623543808) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_7_9 : Nat.Prime 294928561705881461744345547438541575049919945590459060538899316955209641670128883956983231676417 := by
  apply proth (b := 2316531) (k := 295) (e := 147464280852940730872172773719270787524959972795229530269449658477604820835064441978491615838208) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_7_10 : Nat.Prime 241570920440189072004139120332203218969055634020954057608753584256479321137458147518549383769328703788370781224777103756360019766225277381448544279132669688766132472002085309821115386822657 := by
  apply proth (b := 3638541) (k := 603) (e := 120785460220094536002069560166101609484527817010477028804376792128239660568729073759274691884664351894185390612388551878180009883112638690724272139566334844383066236001042654910557693411328) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_7_11 : Nat.Prime 162004960343359492081966553400034019007824704597899321779430525094247812101878966267382699774619591099044384159895747446653424303023435778126222318562175490742154977086409368740502425722802035168045769242232784692576949529083233011302454980432586160970804165360246093490213829102610998354748537027393797494899375939873325451771877319821455914376510118280385031077513045999617 := by
  apply proth (b := 2243229) (k := 1221) (e := 81002480171679746040983276700017009503912352298949660889715262547123906050939483133691349887309795549522192079947873723326712151511717889063111159281087745371077488543204684370251212861401017584022884621116392346288474764541616505651227490216293080485402082680123046745106914551305499177374268513696898747449687969936662725885938659910727957188255059140192515538756522999808) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_7 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (7 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 8
  · exact window_witness hk h0 witness_7_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 13
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_7_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 31
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_7_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 169
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_7_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 4816
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_7_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 3848601
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_7_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 2468609628569
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_7_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 1015499717618136614803865
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_7_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 171807867982287227826678500135506262139520784793
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_7_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 4915476028431357695739092457309026250831999093174317675648321949253494027835481399283053861273
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_7_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 4026182007336484533402318672203386982817593900349234293479226404274655352290969125309156396155478396472846353746285062606000329437087956357475737985544494812768874533368088497018589780377
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_7_10 (by decide) (by decide) (by decide)
  have h11 : k ≤ 2700082672389324868032775890000566983463745076631655362990508751570796868364649437789711662910326518317406402664929124110890405050390596302103705309369591512369249618106822812341707095380033919467429487370546411542949158818053883521707583007209769349513402756004101558170230485043516639245808950456563291581656265664555424196197955330357598572941835304673083851291884099993 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_7_11 (by decide) (by decide) (by decide)
private lemma witness_11_0 : Nat.Prime 461 := by
  norm_num

private lemma witness_11_1 : Nat.Prime 521 := by
  norm_num

private lemma witness_11_2 : Nat.Prime 761 := by
  norm_num

private lemma witness_11_3 : Nat.Prime 1601 := by
  norm_num

private lemma witness_11_4 : Nat.Prime 7211 := by
  norm_num

private lemma witness_11_5 : Nat.Prime 146381 := by
  norm_num

private lemma witness_11_6 : Nat.Prime 58900481 := by
  apply proth (b := 3595) (k := 13) (e := 29450240) (a := 3)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_11_7 : Nat.Prime 9628486205441 := by
  apply proth (b := 1147805) (k := 22) (e := 4814243102720) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_11_8 : Nat.Prime 257459261481725187850241 := by
  apply proth (b := 3572965) (k := 55) (e := 128729630740862593925120) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_11_9 : Nat.Prime 184045546325817428521880119393805444558356481 := by
  apply proth (b := 2163445) (k := 125) (e := 92022773162908714260940059696902722279178240) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_11_10 : Nat.Prime 94053115663293951159428358340938427522309769035735286024277600367346547286427733852161 := by
  apply proth (b := 3172885) (k := 263) (e := 47026557831646975579714179170469213761154884517867643012138800183673273643213866926080) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_11_11 : Nat.Prime 24534088556679016389450490823350241566321038604332100844287141991324747904828728976774156058995047751366521099110562304127616072778005062288858940142358509197104953425921 := by
  apply proth (b := 3408335) (k := 540) (e := 12267044278339508194725245411675120783160519302166050422143570995662373952414364488387078029497523875683260549555281152063808036389002531144429470071179254598552476712960) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_11_12 : Nat.Prime 1671142270728330726015988908511294465322318863348891120616770516471919794218990317018431523949695195027947190178308468591431698075995453130302771022322332665430696813789076371749607209599373504813978345997523556297196883174867810693733549843466697891753865170629310356540412053003756622015167727790408687280558499313753503934924927795201 := by
  apply proth (b := 3937025) (k := 1094) (e := 835571135364165363007994454255647232661159431674445560308385258235959897109495158509215761974847597513973595089154234295715849037997726565151385511161166332715348406894538185874803604799686752406989172998761778148598441587433905346866774921733348945876932585314655178270206026501878311007583863895204343640279249656876751967462463897600) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_11 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (11 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_11_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 8
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_11_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 12
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_11_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 26
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_11_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 120
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_11_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 2439
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_11_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 981674
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_11_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 160474770090
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_11_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 4290987691362086464170
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_11_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 3067425772096957142031335323230090742639274
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_11_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 1567551927721565852657139305682307125371829483928921433737960006122442454773795564202
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_11_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 408901475944650273157508180389170692772017310072201680738119033188745798413812149612902600983250795856108684985176038402126934546300084371480982335705975153285082557098
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_11_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 27852371178805512100266481808521574422038647722481518676946175274531996570316505283640525399161586583799119836305141143190528301266590885505046183705372211090511613563151272862493453493322891746899639099958725938286614719581130178228892497391111631529231086177155172609006867550062610366919462129840144788009308321895891732248748796586 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_11_12 (by decide) (by decide) (by decide)
private lemma witness_13_0 : Nat.Prime 463 := by
  norm_num

private lemma witness_13_1 : Nat.Prime 613 := by
  norm_num

private lemma witness_13_2 : Nat.Prime 1153 := by
  norm_num

private lemma witness_13_3 : Nat.Prime 3943 := by
  norm_num

private lemma witness_13_4 : Nat.Prime 43543 := by
  norm_num

private lemma witness_13_5 : Nat.Prime 5270653 := by
  norm_num

private lemma witness_13_6 : Nat.Prime 77130104833 := by
  apply proth (b := 73557) (k := 19) (e := 38565052416) (a := 5)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_13_7 : Nat.Prime 16525145194031480833 := by
  apply proth (b := 3757383) (k := 41) (e := 8262572597015740416) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_13_8 : Nat.Prime 758347569312483846029423881079488513 := by
  apply proth (b := 2392923) (k := 97) (e := 379173784656241923014711940539744256) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_13_9 : Nat.Prime 1596640065363134837828645756454423063724394787051691484121574567575553 := by
  apply proth (b := 3881217) (k := 207) (e := 798320032681567418914322878227211531862197393525845742060787283787776) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_13_10 : Nat.Prime 7071064658834572874381621076637134505613952689529909864609744471492792126521376274547024648578422354253168175752171571338993412396285953 := by
  apply proth (b := 2550273) (k := 429) (e := 3535532329417286437190810538318567252806976344764954932304872235746396063260688137273512324289211177126584087876085785669496706198142976) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_13_11 : Nat.Prime 138755494835279654227619049961221233585984336130191180676216073050943410692454171581491147691218446121946484499369712116584326165058833529070948035101586590500233157862125867688637004500878361782612406513601447232082789836410662073213748551083251462443119569766702907393 := by
  apply proth (b := 2203251) (k := 872) (e := 69377747417639827113809524980610616792992168065095590338108036525471705346227085790745573845609223060973242249684856058292163082529416764535474017550793295250116578931062933844318502250439180891306203256800723616041394918205331036606874275541625731221559784883351453696) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_13_12 : Nat.Prime 53161736611295433255965364025760086880324315121918023077382354039069423897721037545986604714972261940529508893520076285269982958602957978681771724238739452230120380172155396387114167151919916459246191461934550168612692079292164563621862226956824581653508342091436133270978402696351980285110256549028642960635925231462212267582683747676356294656802599371963701959080032347121792891890539916023365027636028346304785277003614047743674706140304957196137474041254341161273217141523073822465355205868255762070808070053066764650723714460024833 := by
  apply proth (b := 3272403) (k := 1757) (e := 26580868305647716627982682012880043440162157560959011538691177019534711948860518772993302357486130970264754446760038142634991479301478989340885862119369726115060190086077698193557083575959958229623095730967275084306346039646082281810931113478412290826754171045718066635489201348175990142555128274514321480317962615731106133791341873838178147328401299685981850979540016173560896445945269958011682513818014173152392638501807023871837353070152478598068737020627170580636608570761536911232677602934127881035404035026533382325361857230012416) (a := 5)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_13 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (13 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_13_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 10
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_13_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 19
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_13_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 65
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_13_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 725
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_13_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 87844
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_13_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 1285501747
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_13_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 275419086567191347
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_13_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 12639126155208064100490398017991475
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_13_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 26610667756052247297144095940907051062073246450861524735359576126259
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_13_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 117851077647242881239693684610618908426899211492165164410162407858213202108689604575783744142973705904219469595869526188983223539938099
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_13_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 2312591580587994237126984166020353893099738935503186344603601217515723511540902859691519128186974102032441408322828535276405436084313892151182467251693109841670552631035431128143950075014639363043540108560024120534713163940177701220229142518054191040718659496111715123
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_13_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 886028943521590554266089400429334781338738585365300384623039233984490398295350625766443411916204365675491814892001271421166382643382632978029528737312324203835339669535923273118569452531998607654103191032242502810211534654869409393697703782613743027558472368190602221182973378272533004751837609150477382677265420524370204459711395794605938244280043322866061699318000539118696548198175665267056083793933805771746421283393567462394578435671749286602291234020905686021220285692051230374422586764470929367846801167551112744178728574333747 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_13_12 (by decide) (by decide) (by decide)
private lemma witness_17_0 : Nat.Prime 467 := by
  norm_num

private lemma witness_17_1 : Nat.Prime 617 := by
  norm_num

private lemma witness_17_2 : Nat.Prime 1187 := by
  norm_num

private lemma witness_17_3 : Nat.Prime 3947 := by
  norm_num

private lemma witness_17_4 : Nat.Prime 43517 := by
  norm_num

private lemma witness_17_5 : Nat.Prime 5270747 := by
  norm_num

private lemma witness_17_6 : Nat.Prime 77165756417 := by
  apply proth (b := 73591) (k := 19) (e := 38582878208) (a := 3)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_17_7 : Nat.Prime 16539465233471635457 := by
  apply proth (b := 3760639) (k := 41) (e := 8269732616735817728) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_17_8 : Nat.Prime 759797761599144940464736109546438657 := by
  apply proth (b := 2397499) (k := 97) (e := 379898880799572470232368054773219328) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_17_9 : Nat.Prime 1603170250198864044006937751655401909203418774334458345809273522487297 := by
  apply proth (b := 3897091) (k := 207) (e := 801585125099432022003468875827700954601709387167229172904636761243648) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_17_10 : Nat.Prime 7128420104127156050566860152450318335103238826871134006283721012097386182894643446185229559143092585565690810342119165625847571825033217 := by
  apply proth (b := 2570959) (k := 429) (e := 3564210052063578025283430076225159167551619413435567003141860506048693091447321723092614779571546292782845405171059582812923785912516608) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_17_11 : Nat.Prime 140369107305520010546812848261145486631570195689691100763072272468854158069290519679942466304551379603668046330428838273273293334483078625377204485481217804384532756033529574747850075244666293972632560858109402195443943532103306253854030872696111308629830756833706377217 := by
  apply proth (b := 2228873) (k := 872) (e := 70184553652760005273406424130572743315785097844845550381536136234427079034645259839971233152275689801834023165214419136636646667241539312688602242740608902192266378016764787373925037622333146986316280429054701097721971766051653126927015436348055654314915378416853188608) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_17_12 : Nat.Prime 54449125413805001271824728302588272114514046849994154182503038144352329324161118838348595116900964447445436259977047497343344665439631214826163378340946040670305809548403562197405029643526557114363982176767798201529750704564047908371508922072744143149361365718837143420764952366449186842393649636763962797483206734043787481074682549861894118368115961078889968536102867322942317930985895141582438156764697615441645564095829889994001223309123897478848714150700898177528934229423658655120468142338560854726285789734727406335599095480057857 := by
  apply proth (b := 3351649) (k := 1757) (e := 27224562706902500635912364151294136057257023424997077091251519072176164662080559419174297558450482223722718129988523748671672332719815607413081689170473020335152904774201781098702514821763278557181991088383899100764875352282023954185754461036372071574680682859418571710382476183224593421196824818381981398741603367021893740537341274930947059184057980539444984268051433661471158965492947570791219078382348807720822782047914944997000611654561948739424357075350449088764467114711829327560234071169280427363142894867363703167799547740028928) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_17 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (17 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_17_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 10
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_17_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 19
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_17_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 65
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_17_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 725
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_17_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 87845
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_17_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 1286095940
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_17_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 275657753891193924
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_17_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 12663296026652415674412268492440644
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_17_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 26719504169981067400115629194256698486723646238907639096821225374788
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_17_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 118807001735452600842781002540838638918387313781185566771395350201623103048244057436420492652384876426094846839035319427097459530417220
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_17_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 2339485121758666842446880804352424777192836594828185012717871207814235967821508661332374438409189660061134105507147304554554888908051310422953408091353630073075545933892159579130834587411104899543876014301823369924065725535055104230900514544935188477163845947228439620
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_17_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 907485423563416687863745471709804535241900780833235903041717302405872155402685313972476585281682740790757270999617458289055744423993853580436056305682434011171763492473392703290083827392109285239399702946129970025495845076067465139525148701212402385822689428647285723679415872774153114039894160612732713291386778900729791351244709164364901972801932684648166142268381122049038632183098252359707302612744960257360759401597164833233353721818731624647478569178348302958815570490394310918674469038976014245438096495578790105593318258000964 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_17_12 (by decide) (by decide) (by decide)
private lemma witness_19_0 : Nat.Prime 439 := by
  norm_num

private lemma witness_19_1 : Nat.Prime 619 := by
  norm_num

private lemma witness_19_2 : Nat.Prime 1129 := by
  norm_num

private lemma witness_19_3 : Nat.Prime 3559 := by
  norm_num

private lemma witness_19_4 : Nat.Prime 35899 := by
  norm_num

private lemma witness_19_5 : Nat.Prime 3587989 := by
  norm_num

private lemma witness_19_6 : Nat.Prime 35730751489 := by
  apply proth (b := 68151) (k := 18) (e := 17865375744) (a := 7)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_19_7 : Nat.Prime 3545928298112483329 := by
  apply proth (b := 3225003) (k := 39) (e := 1772964149056241664) (a := 11)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_19_8 : Nat.Prime 34924853520001976862833885344432129 := by
  apply proth (b := 3526509) (k := 92) (e := 17462426760000988431416942672216064) (a := 11)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_19_9 : Nat.Prime 3384312758306221836678731310082305934155718403695170027093321842689 := by
  apply proth (b := 2106063) (k := 199) (e := 1692156379153110918339365655041152967077859201847585013546660921344) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_19_10 : Nat.Prime 31806237266493032681568951282297459248363333496692120297652746114685799268411760150700751325589067853159039681641037068178164809729 := by
  apply proth (b := 3007143) (k := 411) (e := 15903118633246516340784475641148729624181666748346060148826373057342899634205880075350375662794533926579519840820518534089082404864) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_19_11 : Nat.Prime 2802240225271504788756039800919412167148674969509830310022287185817533037760759369032022294811381603128743680728470489442027694036667687010076002209057511055310438740635614983752069246542747401424287038058574277242218548983980035353939437079689361295396569089 := by
  apply proth (b := 3057729) (k := 836) (e := 1401120112635752394378019900459706083574337484754915155011143592908766518880379684516011147405690801564371840364235244721013847018333843505038001104528755527655219370317807491876034623271373700712143519029287138621109274491990017676969718539844680647698284544) (a := 11)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_19_12 : Nat.Prime 21777710079556760386186325691943716348287544487654921393624647845753254259095482366015298454398174900550632944743064913342477837754173852476706165457308050174149042585634206549756529868061281977138020318643963684563701018876638762720840806317340497375223196427462874868796753576792941913577568145886675589846931547683830514839362647294554426777784868991624225099989297534539500355087383009071768952802854248258372301477369909590866852386724348858788894232405037875504143061476826407928886197398552866216877446135809 := by
  apply proth (b := 3165261) (k := 1686) (e := 10888855039778380193093162845971858174143772243827460696812323922876627129547741183007649227199087450275316472371532456671238918877086926238353082728654025087074521292817103274878264934030640988569010159321981842281850509438319381360420403158670248687611598213731437434398376788396470956788784072943337794923465773841915257419681323647277213388892434495812112549994648767269750177543691504535884476401427124129186150738684954795433426193362174429394447116202518937752071530738413203964443098699276433108438723067904) (a := 7)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_19 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (19 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_19_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 10
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_19_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 18
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_19_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 59
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_19_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 598
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_19_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 59799
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_19_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 595512524
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_19_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 59098804968541388
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_19_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 582080892000032947713898089073868
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_19_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 56405212638437030611312188501371765569261973394919500451555364044
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_19_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 530103954441550544692815854704957654139388891611535338294212435244763321140196002511679188759817797552650661360683951136302746828
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_19_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 46704003754525079812600663348656869452477916158497171833704786430292217296012656150533704913523026718812394678807841490700461567277794783501266703484291850921840645677260249729201154109045790023738117300976237954036975816399667255898990617994822688256609484
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_19_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 362961834659279339769772094865728605804792408127582023227077464095887570984924706100254974239969581675843882412384415222374630629236230874611769424288467502902484043093903442495942164467688032952300338644066061409395016981277312712014013438622341622920386607124381247813279226279882365226292802431444593164115525794730508580656044121575907112963081149860403751666488292242325005918123050151196149213380904137639538357956165159847780873112072480979814903873417297925069051024613773465481436623309214436947957435596 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_19_12 (by decide) (by decide) (by decide)
private lemma witness_23_0 : Nat.Prime 443 := by
  norm_num

private lemma witness_23_1 : Nat.Prime 593 := by
  norm_num

private lemma witness_23_2 : Nat.Prime 983 := by
  norm_num

private lemma witness_23_3 : Nat.Prime 2843 := by
  norm_num

private lemma witness_23_4 : Nat.Prime 23003 := by
  norm_num

private lemma witness_23_5 : Nat.Prime 1474523 := by
  norm_num

private lemma witness_23_6 : Nat.Prime 5996019713 := by
  apply proth (b := 22873) (k := 17) (e := 2998009856) (a := 3)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_23_7 : Nat.Prime 99852801311506433 := by
  apply proth (b := 2906099) (k := 34) (e := 49926400655753216) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_23_8 : Nat.Prime 27687099591604387953089374584833 := by
  apply proth (b := 2862779) (k := 82) (e := 13843549795802193976544687292416) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_23_9 : Nat.Prime 2129003338944757004641320844824781955095905328732786395185153 := by
  apply proth (b := 2778479) (k := 178) (e := 1064501669472378502320660422412390977547952664366393197592576) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_23_10 : Nat.Prime 12574824172108092529650296990866255520571864754194128168665042701501544581408477892746210989400319508736037045594488833 := by
  apply proth (b := 2614409) (k := 370) (e := 6287412086054046264825148495433127760285932377097064084332521350750772290704238946373105494700159754368018522797244416) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_23_11 : Nat.Prime 439181252956265206472974479735564661742998933283675937014746737405855948569995530086494711446889641897756751327537464513604088133673186579544771850726032386131406331527859025057881862469686031795742571265690365800473060858062671183873 := by
  apply proth (b := 2317379) (k := 754) (e := 219590626478132603236487239867782330871499466641837968507373368702927974284997765043247355723444820948878375663768732256802044066836593289772385925363016193065703165763929512528940931234843015897871285632845182900236530429031335591936) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_23_12 : Nat.Prime 535613819457742030146859135787583275779651913716606910892741244995379453103853014308936368034383477362874138983729168663068342892322839880615697727739353938665076272204225651823326746182233138054379580837808982013388743015439161205903042067393339593052221201086571396302624253849055871239515963470339744754684701997647240712095160376752553789118238843443737939430547980913175064160880456786902615217129603303871626899932945705568069654018751603672962162628495409153 := by
  apply proth (b := 3640813) (k := 1521) (e := 267806909728871015073429567893791637889825956858303455446370622497689726551926507154468184017191738681437069491864584331534171446161419940307848863869676969332538136102112825911663373091116569027189790418904491006694371507719580602951521033696669796526110600543285698151312126924527935619757981735169872377342350998823620356047580188376276894559119421721868969715273990456587532080440228393451307608564801651935813449966472852784034827009375801836481081314247704576) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_23 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (23 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_23_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 9
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_23_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 16
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_23_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 47
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_23_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 383
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_23_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 24575
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_23_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 99933661
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_23_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 1664213355191773
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_23_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 461451659860073132551489576413
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_23_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 35483388982412616744022014080413032584931755478879773253085
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_23_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 209580402868468208827504949847770925342864412569902136144417378358359076356807964879103516490005325145600617426574813
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_23_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 7319687549271086774549574662259411029049982221394598950245778956764265809499925501441578524114827364962612522125624408560068135561219776325746197512100539768856772192130983750964697707828100529929042854428172763341217680967711186397
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_23_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 8926896990962367169114318929793054596327531895276781848212354083256324218397550238482272800573057956047902316395486144384472381538713998010261628795655898977751271203403760863722112436370552300906326347296816366889812383590652686765050701123222326550870353351442856605043737564150931187325266057838995745911411699960787345201586006279209229818637314057395632323842466348552917736014674279781710253618826721731193781665549095092801160900312526727882702710474923485 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_23_12 (by decide) (by decide) (by decide)
private lemma witness_29_0 : Nat.Prime 479 := by
  norm_num

private lemma witness_29_1 : Nat.Prime 599 := by
  norm_num

private lemma witness_29_2 : Nat.Prime 929 := by
  norm_num

private lemma witness_29_3 : Nat.Prime 2549 := by
  norm_num

private lemma witness_29_4 : Nat.Prime 18329 := by
  norm_num

private lemma witness_29_5 : Nat.Prime 936329 := by
  norm_num

private lemma witness_29_6 : Nat.Prime 2394554369 := by
  apply proth (b := 18269) (k := 16) (e := 1197277184) (a := 3)
  · rfl
  · rfl
  · decide
  · decide
  · reduce_mod_char

private lemma witness_29_7 : Nat.Prime 15927340756369409 := by
  apply proth (b := 3708373) (k := 31) (e := 7963670378184704) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_29_8 : Nat.Prime 704331365071314392503684169729 := by
  apply proth (b := 2330437) (k := 77) (e := 352165682535657196251842084864) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_29_9 : Nat.Prime 1377993725408382460313302024752692307044567377972578746369 := by
  apply proth (b := 3683053) (k := 167) (e := 688996862704191230156651012376346153522283688986289373184) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_29_10 : Nat.Prime 5273778512042521967158967275239697909753838974648036525135027443961741646653038126462179951893419179570970492929 := by
  apply proth (b := 2299447) (k := 349) (e := 2636889256021260983579483637619848954876919487324018262567513721980870823326519063231089975946709589785485246464) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_29_11 : Nat.Prime 77241603657296632232016937339659162056829283769272728300655802218824649640499894361099654841205614731067951938015476638369940784957422365707793737518375448076148838136272209541672291588329004922037981073746333169906352129 := by
  apply proth (b := 3585043) (k := 711) (e := 38620801828648316116008468669829581028414641884636364150327901109412324820249947180549827420602807365533975969007738319184970392478711182853896868759187724038074419068136104770836145794164502461018990536873166584953176064) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma witness_29_12 : Nat.Prime 16558672159781535380898936405513233422606592165742202086778591396294694602234425930035289494360043994967795634380616583807806807903545882164886401757135790957443679581962920895766891698178576856756618455615151378155606826668328972568638009931922687482998513706605353297730151886919452138813280137387431126424800440724603773045024562422972182125624334487621508391445343639986894771141125056633572333655318106844185867642074498953147106459649 := by
  apply proth (b := 2177167) (k := 1437) (e := 8279336079890767690449468202756616711303296082871101043389295698147347301117212965017644747180021997483897817190308291903903403951772941082443200878567895478721839790981460447883445849089288428378309227807575689077803413334164486284319004965961343741499256853302676648865075943459726069406640068693715563212400220362301886522512281211486091062812167243810754195722671819993447385570562528316786166827659053422092933821037249476573553229824) (a := 3)
  · rfl
  · rfl
  · decide
  · exact proth_factor_bound (by decide) (by decide)
  · reduce_mod_char

private lemma small_window_29 {k : ℕ} (hk : 7 ≤ k) (ht : k < 2^1024) :
    ∃ p : ℕ, p.Prime ∧ rr p = (29 : Fin 30) ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases h0 : k ≤ 7
  · exact window_witness hk h0 witness_29_0 (by decide) (by decide) (by decide)
  by_cases h1 : k ≤ 9
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h0)) h1 witness_29_1 (by decide) (by decide) (by decide)
  by_cases h2 : k ≤ 15
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h1)) h2 witness_29_2 (by decide) (by decide) (by decide)
  by_cases h3 : k ≤ 42
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h2)) h3 witness_29_3 (by decide) (by decide) (by decide)
  by_cases h4 : k ≤ 305
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h3)) h4 witness_29_4 (by decide) (by decide) (by decide)
  by_cases h5 : k ≤ 15605
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h4)) h5 witness_29_5 (by decide) (by decide) (by decide)
  by_cases h6 : k ≤ 39909239
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h5)) h6 witness_29_6 (by decide) (by decide) (by decide)
  by_cases h7 : k ≤ 265455679272823
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h6)) h7 witness_29_7 (by decide) (by decide) (by decide)
  by_cases h8 : k ≤ 11738856084521906541728069495
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h7)) h8 witness_29_8 (by decide) (by decide) (by decide)
  by_cases h9 : k ≤ 22966562090139707671888367079211538450742789632876312439
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h8)) h9 witness_29_9 (by decide) (by decide) (by decide)
  by_cases h10 : k ≤ 87896308534042032785982787920661631829230649577467275418917124066029027444217302107702999198223652992849508215
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h9)) h10 witness_29_10 (by decide) (by decide) (by decide)
  by_cases h11 : k ≤ 1287360060954943870533615622327652700947154729487878805010930036980410827341664906018327580686760245517799198966924610639499013082623706095129895625306257467935813968937870159027871526472150082033966351229105552831772535
  · exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h10)) h11 witness_29_11 (by decide) (by decide) (by decide)
  have h12 : k ≤ 275977869329692256348315606758553890376776536095703368112976523271578243370573765500588158239334066582796593906343609730130113465059098036081440029285596515957394659699382014929448194969642947612610307593585856302593447111138816209477300165532044791383308561776755888295502531448657535646888002289790518773746674012076729550750409373716203035427072241460358473190755727333114912852352084277226205560921968447403097794034574982552451774327 := ht.le.trans (by rw [cutoff_eq]; decide)
  exact window_witness (Nat.succ_le_of_lt (lt_of_not_ge h11)) h12 witness_29_12 (by decide) (by decide) (by decide)

private lemma prime_window {k : ℕ} (hk : 7 ≤ k) {a : Fin 30} (ha : a ∈ residues) :
    ∃ p : ℕ, p.Prime ∧ rr p = a ∧ 60*k < p ∧ p ≤ 10*k^2 := by
  by_cases ht : 2^1024 ≤ k
  · exact large_window ht ha
  have hh : k < 2^1024 := lt_of_not_ge ht
  have h : a = 1 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23 ∨ a = 29 := by
    simpa [residues] using ha
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_window_1 hk hh
  · exact small_window_7 hk hh
  · exact small_window_11 hk hh
  · exact small_window_13 hk hh
  · exact small_window_17 hk hh
  · exact small_window_19 hk hh
  · exact small_window_23 hk hh
  · exact small_window_29 hk hh


open Finset OMA.S_oeis_a133266

/- The greedy step is minimal among admissible successors. -/
private def good (t : List ℕ) (m : ℕ) : Prop :=
  t.getLastD 0 < m ∧ ∀ s : Finset ℕ, s ⊆ t.toFinset → s.Nonempty →
    ¬ (m + ∑ x ∈ s, x).Prime

private lemma next_terms {n m : ℕ} (hm : good (terms n) m)
    (hmin : ∀ j < m, ¬ good (terms n) j) :
    terms (n + 1) = terms n ++ [m] := by
  have hu : m ∈ {j | good (terms n) j} := hm
  have hle := Nat.sInf_le hu
  have hh := Nat.sInf_mem (s := {j | good (terms n) j}) ⟨m, hu⟩
  have he : sInf {j | good (terms n) j} = m :=
    le_antisymm hle (le_of_not_gt fun h => hmin _ h hh)
  simpa only [terms, good] using congrArg (fun j => terms n ++ [j]) he

private lemma concrete_good (t : List ℕ) (m : ℕ)
    (h : t.getLastD 0 < m ∧ ∀ s ∈ t.toFinset.powerset, s.Nonempty →
      ¬ (m + ∑ x ∈ s, x).Prime) : good t m := by
  exact ⟨h.1, fun s hs hne => h.2 s (mem_powerset.mpr hs) hne⟩

private lemma concrete_min (t : List ℕ) (m : ℕ)
    (h : ∀ j ∈ Ioo (t.getLastD 0) m, ∃ s ∈ t.toFinset.powerset, s.Nonempty ∧
      (j + ∑ x ∈ s, x).Prime) :
    ∀ j < m, ¬ good t j := by
  intro j hj hg
  obtain ⟨s, hs, hn, hp⟩ := h j (mem_Ioo.mpr ⟨hg.1, hj⟩)
  exact hg.2 s (mem_powerset.mp hs) hn hp

private lemma terms_one : terms 1 = [30, 32] := by
  rw [show 1 = 0 + 1 by rfl]
  exact next_terms (concrete_good _ _ (by decide)) (concrete_min _ _ (by decide))

private lemma terms_two : terms 2 = [30, 32, 33] := by
  rw [show 2 = 1 + 1 by rfl]
  apply Eq.trans (next_terms (m := 33) ?_ ?_)
  · rw [terms_one]
    rfl
  · rw [terms_one]
    exact concrete_good _ _ (by decide)
  · rw [terms_one]
    exact concrete_min _ _ (by decide)

private lemma extras_small (s : Finset ℕ) (hs : s ⊆ ({32, 33, 52, 63} : Finset ℕ)) :
    (2 ∣ ∑ x ∈ s, x) ∨ (3 ∣ ∑ x ∈ s, x) ∨ (5 ∣ ∑ x ∈ s, x) := by
  have h : ∀ s ∈ ({32, 33, 52, 63} : Finset ℕ).powerset,
      (2 ∣ ∑ x ∈ s, x) ∨ (3 ∣ ∑ x ∈ s, x) ∨ (5 ∣ ∑ x ∈ s, x) := by decide
  exact h _ (mem_powerset.mpr hs)

private def extras : Finset ℕ := {32, 33, 52, 63}

private lemma multiple_good {t : List ℕ} {m : ℕ}
    (ht : ∀ x ∈ t.toFinset, x ∈ extras ∨ 30 ∣ x)
    (hlt : t.getLastD 0 < m) (hm : 30 ∣ m) (hbig : 5 < m) : good t m := by
  refine ⟨hlt, fun s hs _ hp => ?_⟩
  let b := s ∩ extras
  have hb : b ⊆ s := inter_subset_left
  have he : b ⊆ extras := inter_subset_right
  have hd₀ : 30 ∣ ∑ x ∈ s \ b, x := by
    refine dvd_sum fun x hx => ?_
    have hx' := mem_sdiff.mp hx
    exact (ht x (hs hx'.1)).resolve_left fun hh => hx'.2 (mem_inter.mpr ⟨hx'.1, hh⟩)
  have composite (q : ℕ) (hq : q ∣ 30) (hq₁ : 1 < q) (hq₅ : q ≤ 5)
      (h : q ∣ ∑ x ∈ b, x) : False := by
    have h₁ := dvd_trans hq hd₀
    have h₂ := dvd_trans hq hm
    have h₃ : q ∣ m + ∑ x ∈ s, x :=
      dvd_add h₂ ((sum_sdiff (f := id) hb) ▸ (dvd_add h₁ h))
    rcases hp.eq_one_or_self_of_dvd _ h₃ with hf | hf <;> omega
  obtain h | h | h := extras_small b he
  · exact composite 2 (by decide) (by decide) (by decide) h
  · exact composite 3 (by decide) (by decide) (by decide) h
  · exact composite 5 (by decide) (by decide) (by decide) h

private lemma interval_subset_sum (k j : ℕ) (hj : j ≤ k * (k + 1) / 2) :
    ∃ s ⊆ Icc 1 k, ∑ x ∈ s, x = j := by
  induction k generalizing j with
  | zero =>
    exact ⟨∅, empty_subset _, by simp; omega⟩
  | succ k ih =>
    have hrec : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    by_cases h : j ≤ k * (k + 1) / 2
    · obtain ⟨s, hs, hsum⟩ := ih j h
      exact ⟨s, hs.trans (Icc_subset_Icc_right (by omega)), hsum⟩
    · have hsmall : k ≤ k * (k + 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by decide)]
        by_cases hk : k = 0
        · simp [hk]
        · exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨s, hs, hsum⟩ := ih (j - (k + 1)) (by omega)
      have hnot : k + 1 ∉ s := by
        intro hh
        have := (mem_Icc.mp (hs hh)).2
        omega
      refine ⟨insert (k + 1) s, insert_subset (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (hs.trans (Icc_subset_Icc_right (by omega))), ?_⟩
      rw [sum_insert hnot, hsum]
      omega

private lemma residue_offset (r : Fin 30) (hr : r ≠ 0) :
    ∃ s ∈ extras.powerset, s.Nonempty ∧ (∑ x ∈ s, x) ≤ 180 ∧
      ((r.val + ∑ x ∈ s, x) % 30).Coprime 30 := by
  have h : ∀ q : Fin 30, q = 0 ∨ ∃ s ∈ extras.powerset, s.Nonempty ∧
      (∑ x ∈ s, x) ≤ 180 ∧ ((q.val + ∑ x ∈ s, x) % 30).Coprime 30 := by decide
  exact (h r).resolve_left hr


private lemma concrete_min_with (t : List ℕ) (m : ℕ) (ws : Finset (Finset ℕ))
    (h : ∀ j ∈ Ioo (t.getLastD 0) m, ∃ s ∈ ws, s ⊆ t.toFinset ∧ s.Nonempty ∧
      (j + ∑ x ∈ s, x).Prime) :
    ∀ j < m, ¬ good t j := by
  intro j hj hg
  obtain ⟨s, _, hs, hn, hp⟩ := h j (mem_Ioo.mpr ⟨hg.1, hj⟩)
  exact hg.2 s hs hn hp

private def shape (k : ℕ) (t : List ℕ) : Prop :=
  t.getLastD 0 = 30*k ∧ extras ⊆ t.toFinset ∧
  (∀ i ∈ Icc 1 k, 30*i ∈ t.toFinset) ∧
  (∀ x ∈ t.toFinset, x ∈ extras ∨ 30 ∣ x)

private lemma shape_next {k : ℕ} {t : List ℕ} (h : shape k t) :
    shape (k+1) (t ++ [30*(k+1)]) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro i hi
    have hh := h.2.1 hi
    simpa [or_comm] using Or.inl (b := i = 30 * (k+1)) (List.mem_toFinset.mp hh)
  · intro i hi
    have hle := (mem_Icc.mp hi).2
    by_cases he : i = k+1
    · simp [he]
    · have hh := h.2.2.1 i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by omega⟩)
      simpa [or_comm] using Or.inl (b := 30*i = 30 * (k+1)) (List.mem_toFinset.mp hh)
  · intro i hi
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      mem_union, mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h.2.2.2 _ hi
    · exact Or.inr (dvd_mul_right _ _)

private lemma multiple_sum {k j : ℕ} {t : List ℕ} (ht : shape k t)
    (hj : j ≤ k * (k+1) / 2) :
    ∃ s ⊆ t.toFinset, Disjoint s extras ∧ ∑ x ∈ s, x = 30 * j := by
  obtain ⟨s, hs, hsum⟩ := interval_subset_sum k j hj
  let f := fun x : ℕ => 30*x
  refine ⟨s.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ht.2.2.1 x (hs hx)
  · apply disjoint_left.mpr
    intro y hy he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hne : ∀ z ∈ extras, ¬30 ∣ z := by decide
    exact hne _ he (dvd_mul_right _ _)
  · rw [sum_image (g := f) (fun x _ y _ h => by dsimp [f] at h; omega)]
    change (∑ x ∈ s, 30 * x) = 30 * j
    rw [← mul_sum, hsum]

/- Each nonzero residue has a subset of the four exceptional terms that puts the
candidate sum in a reduced residue class. The multiples supply the remaining sum. -/
private lemma middle_rejected {k m : ℕ} {t : List ℕ} (hk : 7 ≤ k) (ht : shape k t)
    (hlo : 30*k < m) (hhi : m < 30*(k+1))
    (hw : ∀ a ∈ residues, ∃ p : ℕ, p.Prime ∧ rr p = a ∧ 60*k < p ∧ p ≤ 10*k^2) :
    ¬good t m := by
  intro hg
  obtain ⟨b, hb, hbn, hsum, ha⟩ := residue_offset (rr m) (by
    intro h
    have hh := congrArg Fin.val h
    change m % 30 = 0 at hh
    omega)
  let B := ∑ i ∈ b, i
  have hc : rr (m+B) ∈ residues := by
    rw [unit_iff]
    change ((m+B) % 30).Coprime 30
    change ((m % 30 + B) % 30).Coprime 30 at ha
    simpa only [Nat.mod_add_mod] using ha
  obtain ⟨p, hp, hr, hp₁, hp₂⟩ := hw _ hc
  let j := (p - (m+B)) / 30
  have hp₀ : m+B < p := by dsimp [B]; omega
  have heq : p = m+B + 30*j := by
    have hrr := congrArg Fin.val hr
    change p % 30 = (m+B) % 30 at hrr
    dsimp [j]
    omega
  have hj : j ≤ k*(k+1)/2 := by
    have hk₁ : 0 < k := by omega
    have hh := Nat.lt_mul_div_succ (k*(k+1)) (by decide : 0 < 2)
    have hju : 30*j ≤ 10*k^2 := by omega
    by_contra! h
    have h' : 2 * (k*(k+1)/2+1) ≤ 2*j := by omega
    nlinarith [Nat.mul_pos hk₁ hk₁]
  obtain ⟨s, hs, hds, hjs⟩ := multiple_sum ht hj
  have hb' : b ⊆ t.toFinset := (mem_powerset.mp hb).trans ht.2.1
  have hd : Disjoint s b := hds.mono_right (mem_powerset.mp hb)
  apply hg.2 (s ∪ b) (union_subset hs hb') (hbn.mono subset_union_right)
  rw [sum_union hd, hjs]
  convert hp using 1
  omega

private lemma steps_from {n k : ℕ} (hk : 7 ≤ k) (ht : shape k (terms n))
    (hw : ∀ a ∈ residues, ∃ p : ℕ, p.Prime ∧ rr p = a ∧ 60*k < p ∧ p ≤ 10*k^2) :
    terms (n+1) = terms n ++ [30*(k+1)] := by
  apply next_terms
  · exact multiple_good ht.2.2.2 (by rw [ht.1]; omega) (dvd_mul_right _ _) (by omega)
  · intro m hm
    by_cases h : (terms n).getLastD 0 < m
    · exact middle_rejected hk ht (ht.1 ▸ h) hm hw
    · exact fun hg => h hg.1
private lemma terms_3 : terms 3 = [30, 32, 33, 52] := by
  rw [show 3 = 2 + 1 by rfl]
  trans terms 2 ++ [52]
  · apply next_terms
    · rw [terms_two]
      exact concrete_good _ _ (by decide)
    · rw [terms_two]
      exact concrete_min_with _ _ {{30}, {30, 32}, {30, 33}, {32}, {32, 33}, {33}} (by decide)
  · rw [terms_two]
    rfl

private lemma terms_4 : terms 4 = [30, 32, 33, 52, 60] := by
  rw [show 4 = 3 + 1 by rfl]
  trans terms 3 ++ [60]
  · apply next_terms
    · rw [terms_3]
      exact concrete_good _ _ (by decide)
    · rw [terms_3]
      exact concrete_min_with _ _ {{30}, {30, 33, 52}, {32}, {33}, {33, 52}, {52}} (by decide)
  · rw [terms_3]
    rfl

private lemma terms_5 : terms 5 = [30, 32, 33, 52, 60, 63] := by
  rw [show 5 = 4 + 1 by rfl]
  trans terms 4 ++ [63]
  · apply next_terms
    · rw [terms_4]
      exact concrete_good _ _ (by decide)
    · rw [terms_4]
      exact concrete_min_with _ _ {{32, 33}, {52}} (by decide)
  · rw [terms_4]
    rfl

private lemma terms_6 : terms 6 = [30, 32, 33, 52, 60, 63, 90] := by
  rw [show 6 = 5 + 1 by rfl]
  trans terms 5 ++ [90]
  · apply next_terms
    · rw [terms_5]
      exact concrete_good _ _ (by decide)
    · rw [terms_5]
      exact concrete_min_with _ _ {{30}, {32}, {32, 33}, {32, 63}, {33}, {33, 52}, {52}, {60}, {63}} (by decide)
  · rw [terms_5]
    rfl

private lemma terms_7 : terms 7 = [30, 32, 33, 52, 60, 63, 90, 120] := by
  rw [show 7 = 6 + 1 by rfl]
  trans terms 6 ++ [120]
  · apply next_terms
    · rw [terms_6]
      exact multiple_good (by decide) (by decide) (by decide) (by decide)
    · rw [terms_6]
      exact concrete_min_with _ _ {{30}, {32}, {32, 33}, {32, 63}, {33}, {33, 52}, {33, 52, 63}, {52}, {60}, {63}} (by decide)
  · rw [terms_6]
    rfl

private lemma terms_8 : terms 8 = [30, 32, 33, 52, 60, 63, 90, 120, 150] := by
  rw [show 8 = 7 + 1 by rfl]
  trans terms 7 ++ [150]
  · apply next_terms
    · rw [terms_7]
      exact multiple_good (by decide) (by decide) (by decide) (by decide)
    · rw [terms_7]
      exact concrete_min_with _ _ {{30}, {32}, {32, 33}, {32, 33, 52}, {32, 33, 63}, {32, 63}, {33}, {33, 52}, {52}, {63}} (by decide)
  · rw [terms_7]
    rfl

private lemma terms_9 : terms 9 = [30, 32, 33, 52, 60, 63, 90, 120, 150, 180] := by
  rw [show 9 = 8 + 1 by rfl]
  trans terms 8 ++ [180]
  · apply next_terms
    · rw [terms_8]
      exact multiple_good (by decide) (by decide) (by decide) (by decide)
    · rw [terms_8]
      exact concrete_min_with _ _ {{30}, {30, 32, 63}, {32}, {32, 33}, {32, 33, 63}, {32, 52}, {32, 63}, {33}, {33, 52}, {52}, {60}, {63}, {120}} (by decide)
  · rw [terms_8]
    rfl

private lemma terms_10 : terms 10 = [30, 32, 33, 52, 60, 63, 90, 120, 150, 180, 210] := by
  rw [show 10 = 9 + 1 by rfl]
  trans terms 9 ++ [210]
  · apply next_terms
    · rw [terms_9]
      exact multiple_good (by decide) (by decide) (by decide) (by decide)
    · rw [terms_9]
      exact concrete_min_with _ _ {{30}, {30, 63}, {32}, {32, 33}, {32, 33, 63}, {32, 52}, {32, 63}, {33}, {52}, {52, 63}, {63}} (by decide)
  · rw [terms_9]
    rfl


private lemma shape_offset (j : ℕ) : shape (j+7) (terms (j+10)) := by
  induction j with
  | zero =>
    change shape 7 (terms 10)
    rw [terms_10]
    unfold shape
    decide
  | succ j ih =>
    have hstep := steps_from (k := j+7) (by omega) ih fun _ ha => prime_window (by omega) ha
    have hnext := shape_next ih
    rw [← hstep] at hnext
    simpa only [show j + 1 + 7 = j + 7 + 1 by omega,
      show j + 1 + 10 = j + 10 + 1 by omega, Nat.succ_eq_add_one] using hnext

lemma growth (n : ℕ) (hn : 7 ≤ n) : a (n+1) = a n + 30 := by
  by_cases h : n ≤ 10
  · interval_cases n <;> norm_num [a, terms_6, terms_7, terms_8, terms_9, terms_10]
  let j := n-11
  have hj : n - 1 = j+10 := by dsimp [j]; omega
  have hprev : shape (j+7) (terms (n-1)) := by rw [hj]; exact shape_offset j
  have he := steps_from (k := j+7) (by omega) hprev fun _ ha => prime_window (by omega) ha
  have hidx : n - 1 + 1 = n := by omega
  rw [hidx] at he
  unfold a
  rw [Nat.add_sub_cancel, he]
  have hlast : (terms (n-1)).getLastD 0 = 30*(j+7) := hprev.1
  rw [hlast]
  simp
  omega

end
end

end Proof_S_oeis_a133266

theorem OMA.solution : type_of% @OMA.S_oeis_a133266.main := by
  exact Proof_S_oeis_a133266.growth
