import OMAStatements.S_mo_172483

/-!
Proof of MathOverflow 172483: infinitely many rationals `0 < x < 1` are simply normal to
two coprime bases. We exhibit the explicit family `x_k = 1 / (19 * 3 ^ (k + 1))` with
coprime bases `b = 2` and `c = 3`.
-/

namespace OMA.P172483

open OMA.S_mo_172483

private lemma floor_nat_div_nat (a q : ℕ) : ⌊(a : ℚ) / (q : ℚ)⌋₊ = a / q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hqp : 0 < q := Nat.pos_of_ne_zero hq
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hqp
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self a q
    · rw [div_lt_iff₀ hq_pos]
      exact_mod_cast (by have := @Nat.lt_div_mul_add a q hqp; linarith : a < (a / q + 1) * q)

private lemma digit_inv_nat (q b n : ℕ) :
    digit ((1 : ℚ) / (q : ℚ)) b n = (b ^ (n + 1) / q) % b := by
  rw [digit, mul_one_div]
  have hcast : ((b : ℚ) ^ (n + 1) / (q : ℚ)) = (((b ^ (n + 1) : ℕ) : ℚ) / (q : ℚ)) := by
    push_cast; rfl
  rw [hcast, floor_nat_div_nat]

private lemma dvd_cube_add_one {m a : ℕ} (ha : 1 ≤ a) (h : m ∣ a + 1) : m ∣ a ^ 3 + 1 := by
  have hfac : a ^ 3 + 1 = (a + 1) * (a * (a - 1) + 1) := by
    zify [ha]
    ring
  rw [hfac]
  exact dvd_mul_of_dvd_left h _

private lemma dvd_three_pow_succ_two_pow (k : ℕ) : 3 ^ (k + 1) ∣ 2 ^ (3 ^ k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have ha1 : 1 ≤ 2 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (3 ^ (k + 1)) + 1 = (2 ^ (3 ^ k)) ^ 3 + 1 := by
      rw [pow_succ, pow_mul]
    have hfac : (2 ^ (3 ^ k)) ^ 3 + 1 = (2 ^ (3 ^ k) + 1) * (2 ^ (3 ^ k) * (2 ^ (3 ^ k) - 1) + 1) := by
      zify [ha1]
      ring
    rw [hpow, hfac]
    have h3 : 3 ∣ 2 ^ (3 ^ k) + 1 :=
      dvd_trans (pow_dvd_pow 3 (Nat.succ_pos k)) ih
    obtain ⟨t, ht⟩ := h3
    obtain ⟨v, hv⟩ : ∃ v, t = v + 1 := ⟨t - 1, by omega⟩
    have hdiv3 : 3 ∣ 2 ^ (3 ^ k) * (2 ^ (3 ^ k) - 1) + 1 := by
      have ha_eq : 2 ^ (3 ^ k) = 3 * v + 2 := by omega
      refine ⟨3 * v * v + 3 * v + 1, ?_⟩
      rw [ha_eq, show 3 * v + 2 - 1 = 3 * v + 1 by omega]
      ring
    rw [pow_succ]
    exact mul_dvd_mul ih hdiv3

private lemma dvd_nineteen_two_pow (k : ℕ) : 19 ∣ 2 ^ (9 * 3 ^ k) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (9 * 3 ^ (k + 1)) + 1 = (2 ^ (9 * 3 ^ k)) ^ 3 + 1 := by
      rw [pow_succ, ← mul_assoc, pow_mul]
    rw [hpow]
    exact dvd_cube_add_one (Nat.one_le_pow _ _ (by decide)) ih

private lemma dvd_q_two_pow (k : ℕ) : 19 * 3 ^ (k + 1) ∣ 2 ^ (9 * 3 ^ k) + 1 := by
  have h19 := dvd_nineteen_two_pow k
  have ha1 : 1 ≤ 2 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
  have ha3 : 1 ≤ (2 ^ (3 ^ k)) ^ 3 := Nat.one_le_pow _ _ ha1
  have hstep1 := dvd_cube_add_one ha1 (dvd_three_pow_succ_two_pow k)
  have hstep2 := dvd_cube_add_one ha3 hstep1
  have h9 : 2 ^ (9 * 3 ^ k) = ((2 ^ (3 ^ k)) ^ 3) ^ 3 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h3 : 3 ^ (k + 1) ∣ 2 ^ (9 * 3 ^ k) + 1 := by
    rw [h9]
    exact hstep2
  have hcop : Nat.Coprime 19 (3 ^ (k + 1)) := (by decide : Nat.Coprime 19 3).pow_right (k + 1)
  exact hcop.mul_dvd_of_dvd_of_dvd h19 h3

private lemma not_dvd_two_pow (k n : ℕ) : ¬ (19 * 3 ^ (k + 1) ∣ 2 ^ (n + 1)) := by
  intro h
  have h3a : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
  have h3b : 3 ^ (k + 1) ∣ 19 * 3 ^ (k + 1) := dvd_mul_left _ _
  have h3c : 3 ∣ 2 ^ (n + 1) := dvd_trans h3a (dvd_trans h3b h)
  have hcop : Nat.Coprime 3 (2 ^ (n + 1)) := (by decide : Nat.Coprime 3 2).pow_right (n + 1)
  have h1 := hcop.eq_one_of_dvd h3c
  omega

private lemma base2_complement (k n : ℕ) :
    digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 n +
      digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 (n + 9 * 3 ^ k) = 1 := by
  let q := 19 * 3 ^ (k + 1)
  let L := 9 * 3 ^ k
  have hq_pos : 0 < q := by positivity
  rw [digit_inv_nat, digit_inv_nat]
  obtain ⟨M, hM⟩ := dvd_q_two_pow k
  have hsum_pow : 2 ^ (n + L + 1) + 2 ^ (n + 1) = (2 ^ (n + 1) * M) * q := by
    have h1 : 2 ^ (n + L + 1) + 2 ^ (n + 1) = 2 ^ (n + 1) * (2 ^ L + 1) := by
      have hexp : n + L + 1 = (n + 1) + L := by omega
      rw [hexp, pow_add]
      ring
    rw [h1, show 2 ^ L + 1 = q * M from hM]
    ring
  let u := 2 ^ (n + 1) / q
  let r := 2 ^ (n + 1) % q
  let v := 2 ^ (n + L + 1) / q
  let s := 2 ^ (n + L + 1) % q
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => not_dvd_two_pow k n (Nat.dvd_of_mod_eq_zero hr0))
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun hs0 =>
    not_dvd_two_pow k (n + L) (Nat.dvd_of_mod_eq_zero hs0))
  have hr_lt : r < q := Nat.mod_lt _ hq_pos
  have hs_lt : s < q := Nat.mod_lt _ hq_pos
  have hu : q * u + r = 2 ^ (n + 1) := Nat.div_add_mod (2 ^ (n + 1)) q
  have hv : q * v + s = 2 ^ (n + L + 1) := Nat.div_add_mod (2 ^ (n + L + 1)) q
  have hcombine : q * (u + v) + (r + s) = q * (2 ^ (n + 1) * M) := by
    calc
      q * (u + v) + (r + s) = (q * v + s) + (q * u + r) := by ring
      _ = 2 ^ (n + L + 1) + 2 ^ (n + 1) := by rw [hu, hv]
      _ = q * (2 ^ (n + 1) * M) := by rw [hsum_pow]; ring
  have hrs_eq : r + s = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlhs : q * (u + v) + (r + s) < q * (u + v + 1) := by nlinarith
      have hmul : u + v < 2 ^ (n + 1) * M := by nlinarith [hr_pos, hs_pos]
      have hle : u + v + 1 ≤ 2 ^ (n + 1) * M := hmul
      have hrhs : q * (u + v + 1) ≤ q * (2 ^ (n + 1) * M) := Nat.mul_le_mul_left q hle
      omega
    · have hlhs : q * (u + v + 1) < q * (u + v) + (r + s) := by nlinarith
      have hltM : 2 ^ (n + 1) * M < u + v + 2 := by nlinarith [hr_lt, hs_lt]
      have hgtM : u + v + 1 < 2 ^ (n + 1) * M := by nlinarith
      omega
  have huv_eq : u + v + 1 = 2 ^ (n + 1) * M := by
    apply Nat.eq_of_mul_eq_mul_left hq_pos
    calc
      q * (u + v + 1) = q * (u + v) + q := by ring
      _ = q * (u + v) + (r + s) := by rw [hrs_eq]
      _ = q * (2 ^ (n + 1) * M) := hcombine
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have huv2 : u + v + 1 = 2 * (2 ^ n * M) := by
    rw [huv_eq, h2pow]
    ring
  change u % 2 + v % 2 = 1
  omega

private lemma base2_periodic (k n : ℕ) :
    digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 (n + 2 * (9 * 3 ^ k)) =
      digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 n := by
  have h1 := base2_complement k n
  have h2 := base2_complement k (n + 9 * 3 ^ k)
  rw [show n + 9 * 3 ^ k + 9 * 3 ^ k = n + 2 * (9 * 3 ^ k) by omega] at h2
  omega

private lemma base2_block_count (k : ℕ) (d : Fin 2) :
    ((Finset.range (2 * (9 * 3 ^ k))).filter
      (fun r => digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 r = d.val)).card = 9 * 3 ^ k := by
  let L := 9 * 3 ^ k
  let g := fun r => digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 2 r
  have hsplit : Finset.range (2 * L) = Finset.range L ∪ Finset.Ico L (2 * L) := by
    ext x
    simp [Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L (2 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hbij : ((Finset.Ico L (2 * L)).filter (fun r => g r = d.val)).card =
      ((Finset.range L).filter (fun r => g (r + L) = d.val)).card := by
    refine Finset.card_bij (fun r _ => r - L) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hr ⊢
      refine ⟨by omega, ?_⟩
      simpa [Nat.sub_add_cancel hr.1.1] using hr.2
    · intro r1 hr1 r2 hr2 h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr1 hr2
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨r + L, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hr.2⟩
  rw [hbij]
  have hequiv : (Finset.range L).filter (fun r => g (r + L) = d.val) =
      (Finset.range L).filter (fun r => ¬ (g r = d.val)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hgr⟩
      refine ⟨hr, ?_⟩
      have hcomp := base2_complement k r
      change g r + g (r + L) = 1 at hcomp
      omega
    · rintro ⟨hr, hgr⟩
      refine ⟨hr, ?_⟩
      have hcomp := base2_complement k r
      change g r + g (r + L) = 1 at hcomp
      have hg2 : g r < 2 := by
        dsimp [g]
        rw [digit_inv_nat]
        exact Nat.mod_lt _ (by decide)
      have hd2 : d.val < 2 := d.isLt
      omega
  rw [hequiv]
  have hunion : (Finset.range L).filter (fun r => g r = d.val) ∪
      (Finset.range L).filter (fun r => ¬ (g r = d.val)) = Finset.range L := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    tauto
  have hdisj2 : Disjoint ((Finset.range L).filter (fun r => g r = d.val))
      ((Finset.range L).filter (fun r => ¬ (g r = d.val))) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    exact hr2.2 hr1.2
  change ((Finset.range L).filter (fun r => g r = d.val)).card +
      ((Finset.range L).filter (fun r => ¬ (g r = d.val))).card = L
  rw [← Finset.card_union_of_disjoint hdisj2, hunion, Finset.card_range]

private lemma base3_shift (k m : ℕ) :
    digit ((1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)) 3 (k + 1 + m) = (3 ^ (m + 1) / 19) % 3 := by
  rw [digit_inv_nat]
  have h1 : 3 ^ (k + 1 + m + 1) = 3 ^ (k + 1) * 3 ^ (m + 1) := by
    rw [show k + 1 + m + 1 = (k + 1) + (m + 1) by omega, pow_add]
  have h2 : 19 * 3 ^ (k + 1) = 3 ^ (k + 1) * 19 := Nat.mul_comm _ _
  rw [h1, h2, Nat.mul_div_mul_left _ _ (by positivity)]

private lemma base3_19_periodic (m : ℕ) :
    (3 ^ (m + 18 + 1) / 19) % 3 = (3 ^ (m + 1) / 19) % 3 := by
  have h18 : 3 ^ 18 = 1 + 19 * 20390552 := by decide
  have hsplit : 3 ^ (m + 18 + 1) = 3 ^ (m + 1) + 19 * (3 * (3 ^ m * 20390552)) := by
    rw [show m + 18 + 1 = (m + 1) + 18 by omega, pow_add, h18]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (by decide : 0 < 19), Nat.add_mul_mod_self_left]

private lemma base3_19_counts (d : Fin 3) :
    ((Finset.range 18).filter (fun r => (3 ^ (r + 1) / 19) % 3 = d.val)).card = 6 := by
  fin_cases d <;> decide

private lemma tendsto_freq_of_eventually_periodic (g : ℕ → ℕ) (P N₀ d C : ℕ) (hP : 0 < P)
    (hper : ∀ n, N₀ ≤ n → g (n + P) = g n)
    (hcnt : ((Finset.range P).filter (fun r => g (N₀ + r) = d)).card = C) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => g n = d)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((C : ℝ) / (P : ℝ))) := by
  have hper_mul : ∀ Q r : ℕ, g (N₀ + Q * P + r) = g (N₀ + r) := by
    intro Q r
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [show N₀ + (Q + 1) * P + r = (N₀ + Q * P + r) + P by ring]
      rw [hper _ (by omega), ih]
  have hico_card : ∀ Q : ℕ, ((Finset.Ico N₀ (N₀ + Q * P)).filter (fun n => g n = d)).card = Q * C := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have hsplit : Finset.Ico N₀ (N₀ + (Q + 1) * P) =
          Finset.Ico N₀ (N₀ + Q * P) ∪ Finset.Ico (N₀ + Q * P) (N₀ + (Q + 1) * P) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by rw [Nat.add_mul]; omega)]
      have hdisj : Disjoint (Finset.Ico N₀ (N₀ + Q * P)) (Finset.Ico (N₀ + Q * P) (N₀ + (Q + 1) * P)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_Ico] at hx hy
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
      have hblock : ((Finset.Ico (N₀ + Q * P) (N₀ + (Q + 1) * P)).filter (fun n => g n = d)).card = C := by
        rw [← hcnt]
        refine Finset.card_bij (fun n _ => n - (N₀ + Q * P)) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
          refine ⟨by rw [Nat.add_mul] at hn; omega, ?_⟩
          have heq : n = N₀ + Q * P + (n - (N₀ + Q * P)) := by omega
          rw [heq, hper_mul] at hn
          exact hn.2
        · intro n1 hn1 n2 hn2 heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
          omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨N₀ + Q * P + r, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by rw [Nat.add_mul]; omega⟩, ?_⟩
          rw [hper_mul]
          exact hr.2
      rw [hblock, Nat.add_mul, Nat.one_mul]
  have hC_le_P : C ≤ P := by
    rw [← hcnt]
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (N₀ + 1) (Nat.ceil (((N₀ + P : ℕ) : ℝ) / ε) + 1), ?_⟩
  intro N hN
  have hN_ge : N₀ < N := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  let Q := (N - N₀) / P
  let R := (N - N₀) % P
  have hR_lt : R < P := Nat.mod_lt _ hP
  have hN_decomp : N = N₀ + Q * P + R := by
    have hdiv := Nat.div_add_mod (N - N₀) P
    rw [Nat.mul_comm] at hdiv
    change Q * P + R = N - N₀ at hdiv
    omega
  have hpart1 : Finset.range N = Finset.range N₀ ∪ Finset.Ico N₀ N := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range N₀) (Finset.Ico N₀ N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hy
    omega
  have hpart2 : Finset.Ico N₀ N = Finset.Ico N₀ (N₀ + Q * P) ∪ Finset.Ico (N₀ + Q * P) N := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hdisj2 : Disjoint (Finset.Ico N₀ (N₀ + Q * P)) (Finset.Ico (N₀ + Q * P) N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Ico] at hx hy
    omega
  let cnt := ((Finset.range N).filter (fun n => g n = d)).card
  have hcnt_eq : cnt =
      ((Finset.range N₀).filter (fun n => g n = d)).card +
        (((Finset.Ico N₀ (N₀ + Q * P)).filter (fun n => g n = d)).card +
          ((Finset.Ico (N₀ + Q * P) N).filter (fun n => g n = d)).card) := by
    dsimp [cnt]
    rw [hpart1, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      hpart2, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h0_le : ((Finset.range N₀).filter (fun n => g n = d)).card ≤ N₀ :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
  have hR_le : ((Finset.Ico (N₀ + Q * P) N).filter (fun n => g n = d)).card ≤ P := by
    calc
      ((Finset.Ico (N₀ + Q * P) N).filter (fun n => g n = d)).card ≤ (Finset.Ico (N₀ + Q * P) N).card :=
        Finset.card_filter_le _ _
      _ = N - (N₀ + Q * P) := Nat.card_Ico _ _
      _ ≤ P := by omega
  have hlow : Q * C ≤ cnt := by
    rw [hcnt_eq, hico_card Q]
    omega
  have hhigh : cnt ≤ Q * C + N₀ + P := by
    rw [hcnt_eq, hico_card Q]
    omega
  have hN_bound : Q * C * P ≤ cnt * P ∧ cnt * P ≤ Q * C * P + (N₀ + P) * P := by
    constructor
    · exact Nat.mul_le_mul_right P hlow
    · calc
        cnt * P ≤ (Q * C + N₀ + P) * P := Nat.mul_le_mul_right P hhigh
        _ = Q * C * P + (N₀ + P) * P := by ring
  have hNC_bound : Q * C * P ≤ N * C ∧ N * C ≤ Q * C * P + (N₀ + P) * P := by
    constructor
    · calc
        Q * C * P = Q * P * C := by ring
        _ ≤ N * C := Nat.mul_le_mul_right C (by omega)
    · calc
        N * C = (N₀ + Q * P + R) * C := by rw [hN_decomp]
        _ = Q * C * P + (N₀ + R) * C := by ring
        _ ≤ Q * C * P + (N₀ + P) * P :=
          Nat.add_le_add_left (Nat.mul_le_mul (by omega) hC_le_P) _
  have habs_nat : |(cnt : ℝ) * (P : ℝ) - (N : ℝ) * (C : ℝ)| ≤ ((N₀ + P : ℕ) : ℝ) * (P : ℝ) := by
    have h1 : (Q * C * P : ℝ) ≤ (cnt : ℝ) * (P : ℝ) := by exact_mod_cast hN_bound.1
    have h2 : (cnt : ℝ) * (P : ℝ) ≤ (Q * C * P : ℝ) + ((N₀ + P : ℕ) : ℝ) * (P : ℝ) := by
      exact_mod_cast hN_bound.2
    have h3 : (Q * C * P : ℝ) ≤ (N : ℝ) * (C : ℝ) := by exact_mod_cast hNC_bound.1
    have h4 : (N : ℝ) * (C : ℝ) ≤ (Q * C * P : ℝ) + ((N₀ + P : ℕ) : ℝ) * (P : ℝ) := by
      exact_mod_cast hNC_bound.2
    rw [abs_le]
    constructor <;> linarith
  have hNP_pos : (0 : ℝ) < (N : ℝ) * (P : ℝ) := mul_pos hN_pos hP_pos
  have hdist : dist ((cnt : ℝ) / (N : ℝ)) ((C : ℝ) / (P : ℝ)) ≤ ((N₀ + P : ℕ) : ℝ) / (N : ℝ) := by
    rw [Real.dist_eq]
    have hdiff : (cnt : ℝ) / (N : ℝ) - (C : ℝ) / (P : ℝ) =
        ((cnt : ℝ) * (P : ℝ) - (N : ℝ) * (C : ℝ)) / ((N : ℝ) * (P : ℝ)) := by
      field_simp [hN_pos.ne', hP_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hNP_pos]
    calc
      |(cnt : ℝ) * (P : ℝ) - (N : ℝ) * (C : ℝ)| / ((N : ℝ) * (P : ℝ)) ≤
          (((N₀ + P : ℕ) : ℝ) * (P : ℝ)) / ((N : ℝ) * (P : ℝ)) :=
        div_le_div_of_nonneg_right habs_nat hNP_pos.le
      _ = ((N₀ + P : ℕ) : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne', hP_pos.ne']
  have hN_ceil : ((N₀ + P : ℕ) : ℝ) / ε < (N : ℝ) := by
    have hceil := Nat.le_ceil (((N₀ + P : ℕ) : ℝ) / ε)
    have hN_right : Nat.ceil (((N₀ + P : ℕ) : ℝ) / ε) + 1 ≤ N :=
      le_trans (le_max_right _ _) hN
    have hN_right_r : (Nat.ceil (((N₀ + P : ℕ) : ℝ) / ε) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hN_right
    linarith
  have hfrac_lt : ((N₀ + P : ℕ) : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hε).mp hN_ceil
    linarith
  exact lt_of_le_of_lt hdist hfrac_lt

end OMA.P172483

theorem OMA.solution : type_of% @OMA.S_mo_172483.main := by
  let f : ℕ → ℚ := fun k => (1 : ℚ) / ((19 * 3 ^ (k + 1) : ℕ) : ℚ)
  have hf_inj : Function.Injective f := by
    intro k j hkj
    dsimp [f] at hkj
    have hq_pos_k : (0 : ℚ) < ((19 * 3 ^ (k + 1) : ℕ) : ℚ) := by positivity
    have hq_pos_j : (0 : ℚ) < ((19 * 3 ^ (j + 1) : ℕ) : ℚ) := by positivity
    have heq : ((19 * 3 ^ (j + 1) : ℕ) : ℚ) = ((19 * 3 ^ (k + 1) : ℕ) : ℚ) := by
      field_simp [hq_pos_k.ne', hq_pos_j.ne'] at hkj
      exact hkj
    have heq_nat : 19 * 3 ^ (j + 1) = 19 * 3 ^ (k + 1) := by exact_mod_cast heq
    have hpow : 3 ^ (k + 1) = 3 ^ (j + 1) := by omega
    have hsucc : k + 1 = j + 1 := Nat.pow_right_injective (by norm_num : 1 < 3) hpow
    omega
  apply Set.infinite_of_injective_forall_mem hf_inj
  intro k
  refine ⟨by positivity, ?_, 2, 3, by norm_num, by norm_num, by decide, ?_, ?_⟩
  · dsimp [f]
    rw [div_lt_one (by positivity)]
    have h3 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (by omega : 1 < 19 * 3 ^ (k + 1))
  · intro d
    have hC : 0 < 9 * 3 ^ k := by positivity
    have hlim := OMA.P172483.tendsto_freq_of_eventually_periodic
      (fun n => OMA.S_mo_172483.digit (f k) 2 n) (2 * (9 * 3 ^ k)) 0 d.val (9 * 3 ^ k)
      (by omega) (fun n _ => OMA.P172483.base2_periodic k n)
      (by
        dsimp only [f]
        simpa only [Nat.zero_add] using OMA.P172483.base2_block_count k d)
    have hval : ((9 * 3 ^ k : ℕ) : ℝ) / ((2 * (9 * 3 ^ k) : ℕ) : ℝ) = (1 : ℝ) / (2 : ℝ) := by
      have hpos : (0 : ℝ) < ((9 * 3 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hC
      push_cast
      field_simp [hpos.ne']
    rwa [hval] at hlim
  · intro d
    have hlim := OMA.P172483.tendsto_freq_of_eventually_periodic
      (fun n => OMA.S_mo_172483.digit (f k) 3 n) 18 (k + 1) d.val 6
      (by decide)
      (fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        rw [Nat.add_assoc, OMA.P172483.base3_shift k (m + 18), OMA.P172483.base3_shift k m]
        exact OMA.P172483.base3_19_periodic m)
      (by
        dsimp only [f]
        simp only [OMA.P172483.base3_shift]
        exact OMA.P172483.base3_19_counts d)
    have hval : ((6 : ℕ) : ℝ) / ((18 : ℕ) : ℝ) = (1 : ℝ) / (3 : ℝ) := by norm_num
    rwa [hval] at hlim
