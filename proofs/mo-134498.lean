import OMAStatements.S_mo_134498
import Mathlib

open MeasureTheory Filter

open OMA.S_mo_134498

namespace OMA.P_mo_134498

/-- stage parameter -/
def m (k : ℕ) : ℕ := 3 ^ (2 ^ k)
/-- stage modulus -/
def N (k : ℕ) : ℕ := (m k).factorial
/-- stage weight -/
noncomputable def ε (k : ℕ) : ℝ := (1/2 : ℝ) ^ k
/-- stage radius -/
noncomputable def r (k : ℕ) : ℝ := ε k / N k
/-- stage denominators -/
def D (k : ℕ) : Finset ℕ := (Finset.Icc 1 (m k)).image (fun d => N k / d)

lemma m_ge (k : ℕ) : 3 ≤ m k := by
  unfold m
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

lemma m_succ (k : ℕ) : m (k+1) = m k * m k := by
  unfold m; rw [pow_succ, pow_mul, sq]

lemma m_mono {k k' : ℕ} (h : k ≤ k') : m k ≤ m k' := by
  unfold m; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

lemma m_gap {k k' : ℕ} (h : k < k') : m k + 2 ≤ m k' := by
  have h1 : m k + 2 ≤ m (k+1) := by
    rw [m_succ]; have := m_ge k; nlinarith
  have h2 : m (k+1) ≤ m k' := m_mono h
  omega

lemma N_pos (k : ℕ) : 0 < N k := Nat.factorial_pos _

lemma mem_D {k q : ℕ} (hq : q ∈ D k) : ∃ d, 1 ≤ d ∧ d ≤ m k ∧ q * d = N k := by
  unfold D at hq
  rw [Finset.mem_image] at hq
  obtain ⟨d, hd, rfl⟩ := hq
  rw [Finset.mem_Icc] at hd
  exact ⟨d, hd.1, hd.2, Nat.div_mul_cancel (Nat.dvd_factorial hd.1 hd.2)⟩

lemma D_le {k q : ℕ} (hq : q ∈ D k) : 1 ≤ q ∧ q ≤ N k := by
  obtain ⟨d, h1, h2, h3⟩ := mem_D hq
  have := N_pos k
  constructor
  · rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  · calc q = q * 1 := by ring
      _ ≤ q * d := Nat.mul_le_mul_left _ h1
      _ = N k := h3

lemma D_ge {k q : ℕ} (hq : q ∈ D k) : (m k - 1).factorial ≤ q := by
  obtain ⟨d, h1, h2, h3⟩ := mem_D hq
  have hm : 1 ≤ m k := by have := m_ge k; omega
  have key : (m k) * (m k - 1).factorial ≤ m k * q := by
    have : N k = m k * (m k - 1).factorial := by
      unfold N; rw [Nat.mul_factorial_pred (by omega)]
    calc m k * (m k - 1).factorial = N k := this.symm
      _ = q * d := h3.symm
      _ ≤ q * m k := Nat.mul_le_mul_left _ h2
      _ = m k * q := by ring
  exact Nat.le_of_mul_le_mul_left key (by omega)

lemma D_disj {k k' q : ℕ} (h : k < k') (hq : q ∈ D k) (hq' : q ∈ D k') : False := by
  have a := (D_le hq).2
  have b := D_ge hq'
  have g := m_gap h
  have c1 : (m k + 1).factorial ≤ (m k' - 1).factorial := Nat.factorial_le (by omega)
  have c2 : (m k).factorial < (m k + 1).factorial :=
    (Nat.factorial_lt (by have := m_ge k; omega)).2 (by omega)
  unfold N at a
  omega

lemma D_unique {k k' q : ℕ} (hq : q ∈ D k) (hq' : q ∈ D k') : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact (D_disj h hq hq').elim
  · exact h
  · exact (D_disj h hq' hq).elim

/-- the counterexample -/
noncomputable def φ (q : ℕ) : ℝ := by
  classical
  exact if h : ∃ k, q ∈ D k then r (Classical.choose h) else 0

lemma φ_of_mem {k q : ℕ} (hq : q ∈ D k) : φ q = r k := by
  have h : ∃ k, q ∈ D k := ⟨k, hq⟩
  simp only [φ, dif_pos h]
  rw [D_unique (Classical.choose_spec h) hq]

lemma φ_cases (q : ℕ) : φ q = 0 ∨ ∃ k, q ∈ D k ∧ φ q = r k := by
  by_cases h : ∃ k, q ∈ D k
  · obtain ⟨k, hk⟩ := h; exact Or.inr ⟨k, hk, φ_of_mem hk⟩
  · left; simp only [φ, dif_neg h]

lemma r_pos (k : ℕ) : 0 < r k := by
  unfold r ε; have : (0:ℝ) < N k := by exact_mod_cast N_pos k
  positivity

lemma r_le_one (k : ℕ) : r k ≤ 1 := by
  unfold r ε
  have : (1:ℝ) ≤ N k := by exact_mod_cast N_pos k
  rw [div_le_one (by linarith)]
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans this

lemma φ_nonneg (q : ℕ) : 0 ≤ φ q := by
  rcases φ_cases q with h | ⟨k, _, h⟩
  · rw [h]
  · rw [h]; exact (r_pos k).le

lemma stage (k : ℕ) : 1 ≤ ∑ q ∈ D k, (q:ℝ) * φ q := by
  have e1 : ∑ q ∈ D k, (q:ℝ) * φ q = ∑ q ∈ D k, (q:ℝ) * r k :=
    Finset.sum_congr rfl (fun q hq => by rw [φ_of_mem hq])
  have inj : Set.InjOn (fun d => N k / d) (Finset.Icc 1 (m k) : Set ℕ) := by
    intro d hd d' hd' heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd hd'
    have h1 := Nat.div_div_self (Nat.dvd_factorial hd.1 hd.2) (N_pos k).ne'
    have h2 := Nat.div_div_self (Nat.dvd_factorial hd'.1 hd'.2) (N_pos k).ne'
    simp only [N] at heq
    rw [← h1, ← h2, heq]
  rw [e1, D, Finset.sum_image inj]
  have e2 : ∀ d ∈ Finset.Icc 1 (m k), ((N k / d : ℕ) : ℝ) * r k = ε k * (d:ℝ)⁻¹ := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hdvd : d ∣ N k := Nat.dvd_factorial hd.1 hd.2
    have hd0 : (d : ℝ) ≠ 0 := by have : 0 < d := hd.1; positivity
    rw [Nat.cast_div hdvd hd0]
    unfold r
    have : (N k : ℝ) ≠ 0 := by have := N_pos k; positivity
    field_simp
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  have hH : ((harmonic (m k) : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 (m k), (d:ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [← hH]
  have hlog := log_add_one_le_harmonic (m k)
  have hm0 : (0:ℝ) < (m k : ℝ) := by exact_mod_cast (by have := m_ge k; omega : 0 < m k)
  have h3 : (2:ℝ)^k ≤ Real.log ((m k + 1 : ℕ) : ℝ) := by
    have e : Real.log ((m k : ℕ) : ℝ) = (2:ℝ)^k * Real.log 3 := by
      unfold m; push_cast; rw [Real.log_pow]; push_cast; ring
    have hl3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    have hmono : Real.log ((m k : ℕ) : ℝ) ≤ Real.log ((m k + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log hm0
      push_cast; linarith
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
  unfold ε
  have : (1/2:ℝ)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) k]

lemma partial_ge (K : ℕ) : (K:ℝ) ≤ ∑ q ∈ Finset.Icc 1 (N K), (q:ℝ) * φ q := by
  have hdisj : (Set.PairwiseDisjoint (↑(Finset.range K)) D) := by
    intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact D_disj h h1 h2
    · exact D_disj h h2 h1
  have hsub : (Finset.range K).biUnion D ⊆ Finset.Icc 1 (N K) := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨k, hk, hqk⟩ := hq
    rw [Finset.mem_range] at hk
    have := D_le hqk
    rw [Finset.mem_Icc]
    exact ⟨this.1, this.2.trans (Nat.factorial_le (m_mono hk.le))⟩
  have hnn : ∀ q ∈ Finset.Icc 1 (N K), q ∉ (Finset.range K).biUnion D → 0 ≤ (q:ℝ) * φ q :=
    fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (φ_nonneg q)
  calc (K:ℝ) = ∑ k ∈ Finset.range K, (1:ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ D k, (q:ℝ) * φ q := Finset.sum_le_sum (fun k _ => stage k)
    _ = ∑ q ∈ (Finset.range K).biUnion D, (q:ℝ) * φ q := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn

/-- stage cover -/
def A (k : ℕ) : Set ℝ := ⋃ a : ℤ, Set.Ioo (((a:ℝ) - ε k) / N k) (((a:ℝ) + ε k) / N k)

lemma mem_A {k q : ℕ} {p : ℤ} {θ : ℝ} (hq : q ∈ D k) (h : |θ - p / q| < r k) : θ ∈ A k := by
  obtain ⟨d, h1, h2, h3⟩ := mem_D hq
  have hN : (0:ℝ) < N k := by exact_mod_cast N_pos k
  have hq0 : (0:ℝ) < q := by exact_mod_cast (D_le hq).1
  have hd0 : (0:ℝ) < d := by exact_mod_cast h1
  have e : (p:ℝ) / q = ((p * d : ℤ) : ℝ) / N k := by
    have : (N k : ℝ) = q * d := by exact_mod_cast h3.symm
    rw [this]; push_cast; field_simp
  rw [e] at h
  simp only [A, Set.mem_iUnion]
  refine ⟨p * d, ?_⟩
  rw [abs_lt] at h
  unfold r at h
  rw [Set.mem_Ioo, sub_div, add_div]
  constructor <;> linarith [h.1, h.2]

lemma vol_A (k M : ℕ) :
    volume (A k ∩ Set.Icc (-(M:ℝ)) M) ≤ ENNReal.ofReal ((4*M+6) * ε k) := by
  set c : ℤ := ((M:ℤ)+1) * (N k : ℤ) with hcdef
  have hN : (0:ℝ) < N k := by exact_mod_cast N_pos k
  have hN1 : (1:ℝ) ≤ N k := by exact_mod_cast N_pos k
  have hε0 : 0 < ε k := by unfold ε; positivity
  have hε1 : ε k ≤ 1 := by unfold ε; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hc : (c:ℝ) = ((M:ℝ)+1) * N k := by rw [hcdef]; push_cast; ring
  have hsub : A k ∩ Set.Icc (-(M:ℝ)) M ⊆ ⋃ a ∈ Finset.Icc (-c) c,
      Set.Ioo (((a:ℝ) - ε k) / N k) (((a:ℝ) + ε k) / N k) := by
    rintro θ ⟨hA, hθ⟩
    simp only [A, Set.mem_iUnion] at hA
    obtain ⟨a, ha⟩ := hA
    simp only [Set.mem_iUnion]
    refine ⟨a, ?_, ha⟩
    rw [Finset.mem_Icc]
    rw [Set.mem_Ioo, div_lt_iff₀ hN, lt_div_iff₀ hN] at ha
    rw [Set.mem_Icc] at hθ
    constructor
    · have : ((-c : ℤ) : ℝ) ≤ a := by push_cast; rw [hc]; nlinarith
      exact_mod_cast this
    · have : (a:ℝ) ≤ c := by rw [hc]; nlinarith
      exact_mod_cast this
  have hc0 : 0 ≤ c := by positivity
  have hcardZ : ((Finset.Icc (-c) c).card : ℤ) = 2*c+1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hcard : ((Finset.Icc (-c) c).card : ℝ) = 2 * ((M:ℝ)+1) * N k + 1 := by
    have : ((Finset.Icc (-c) c).card : ℝ) = (((Finset.Icc (-c) c).card : ℤ) : ℝ) := by norm_cast
    rw [this, hcardZ]; push_cast; rw [hc]; ring
  calc volume (A k ∩ Set.Icc (-(M:ℝ)) M)
      ≤ volume (⋃ a ∈ Finset.Icc (-c) c,
          Set.Ioo (((a:ℝ) - ε k) / N k) (((a:ℝ) + ε k) / N k)) := measure_mono hsub
    _ ≤ ∑ a ∈ Finset.Icc (-c) c,
          volume (Set.Ioo (((a:ℝ) - ε k) / N k) (((a:ℝ) + ε k) / N k)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ a ∈ Finset.Icc (-c) c, ENNReal.ofReal (2 * ε k / N k) := by
        apply Finset.sum_congr rfl; intro a _; rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal ((Finset.Icc (-c) c).card * (2 * ε k / N k)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((4*M+6) * ε k) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hcard]
        have e : (2 * ((M:ℝ)+1) * N k + 1) * (2 * ε k / N k)
            = 4 * ((M:ℝ)+1) * ε k + 2 * ε k / N k := by field_simp; ring
        have : 2 * ε k / N k ≤ 2 * ε k := div_le_self (by positivity) hN1
        rw [e]; nlinarith

/-- the main construction -/
theorem sol : ∃ φ : ℕ → ℝ, (∀ q, 0 ≤ φ q) ∧
    ¬ AntitoneOn (fun q : ℕ => (q : ℝ) * φ q) (Set.Ici 1) ∧
    Tendsto (fun n : ℕ => ∑ q ∈ Finset.Icc 1 n, (q : ℝ) * φ q) atTop atTop ∧
    volume {θ : ℝ | {pq : ℤ × ℕ | 0 < pq.2 ∧
      |θ - (pq.1 : ℝ) / (pq.2 : ℝ)| < φ pq.2}.Infinite} = 0 := by
  refine ⟨φ, φ_nonneg, ?_, ?_, ?_⟩
  · intro hanti
    have h2 : (2:ℕ) ∈ D 0 := by
      unfold D; rw [Finset.mem_image]
      exact ⟨3, by simp [m], by simp [N, m, Nat.factorial]⟩
    have h1 : φ 1 = 0 := by
      rcases φ_cases 1 with h | ⟨k, hk, _⟩
      · exact h
      · have := D_ge hk
        have g := m_ge k
        have : (2:ℕ).factorial ≤ (m k - 1).factorial := Nat.factorial_le (by omega)
        simp [Nat.factorial] at this
        omega
    have := hanti (show (1:ℕ) ∈ Set.Ici 1 by simp) (show (2:ℕ) ∈ Set.Ici 1 by simp)
      (show (1:ℕ) ≤ 2 by norm_num)
    simp only [h1, φ_of_mem h2] at this
    have := r_pos 0
    push_cast at *
    linarith
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨N (⌈b⌉₊), fun n hn => ?_⟩
    calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
      _ ≤ _ := partial_ge _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hn)
          (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (φ_nonneg q))
  · have hS : {θ : ℝ | {pq : ℤ × ℕ | 0 < pq.2 ∧
        |θ - (pq.1 : ℝ) / (pq.2 : ℝ)| < φ pq.2}.Infinite} ⊆
        ⋃ M : ℕ, {θ | ∃ᶠ k in atTop, θ ∈ A k ∩ Set.Icc (-(M:ℝ)) M} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq] at hθ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨⌈|θ|⌉₊, ?_⟩
      have hθM : θ ∈ Set.Icc (-(⌈|θ|⌉₊:ℝ)) ⌈|θ|⌉₊ := by
        have := Nat.le_ceil |θ|
        rw [Set.mem_Icc]
        constructor
        · linarith [neg_abs_le θ]
        · linarith [le_abs_self θ]
      have hfreq : ∃ᶠ k in atTop, θ ∈ A k := by
        by_contra hnf
        rw [not_frequently, eventually_atTop] at hnf
        obtain ⟨K, hK⟩ := hnf
        apply hθ
        set B : ℤ := ⌈(N K : ℝ) * (|θ| + 1)⌉ with hBdef
        apply (((Finset.Icc (-B) B) ×ˢ ((Finset.range K).biUnion D)).finite_toSet).subset
        intro pq hpq
        obtain ⟨p, q⟩ := pq
        obtain ⟨hq0, hpq⟩ := hpq
        simp only at hq0 hpq
        rcases φ_cases q with h0 | ⟨k, hk, hφ⟩
        · rw [h0] at hpq; exact absurd hpq (not_lt.2 (abs_nonneg _))
        rw [hφ] at hpq
        have hkK : k < K := by
          by_contra hc; exact hK k (not_lt.1 hc) (mem_A hk hpq)
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_range]
        refine ⟨?_, ⟨k, hkK, hk⟩⟩
        have hqN : (q:ℝ) ≤ N K := by
          exact_mod_cast (D_le hk).2.trans (Nat.factorial_le (m_mono hkK.le))
        have hqpos : (0:ℝ) < q := by exact_mod_cast hq0
        have hr1 : r k ≤ 1 := r_le_one k
        have hp : |(p:ℝ)| ≤ (N K : ℝ) * (|θ| + 1) := by
          have h1 : |(p:ℝ) / q| ≤ |θ| + 1 := by
            have := abs_sub_abs_le_abs_sub ((p:ℝ)/q) θ
            rw [abs_sub_comm] at this; linarith
          rw [abs_div, Nat.abs_cast, div_le_iff₀ hqpos] at h1
          calc |(p:ℝ)| ≤ (|θ|+1) * q := h1
            _ ≤ (|θ|+1) * N K := by
                apply mul_le_mul_of_nonneg_left hqN; positivity
            _ = _ := by ring
        have hB : (N K : ℝ) * (|θ| + 1) ≤ B := Int.le_ceil _
        rw [abs_le] at hp
        constructor
        · have : ((-B : ℤ) : ℝ) ≤ p := by push_cast; linarith
          exact_mod_cast this
        · have : (p:ℝ) ≤ B := by linarith
          exact_mod_cast this
      exact hfreq.mono (fun k hk => ⟨hk, hθM⟩)
    apply measure_mono_null hS
    apply measure_iUnion_null
    intro M
    apply measure_setOfPred_frequently_eq_zero
    have hsum : Summable (fun k => (4*(M:ℝ)+6) * ε k) := by
      unfold ε
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    apply ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal ((4*(M:ℝ)+6) * ε k))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by unfold ε; positivity) hsum]
      exact ENNReal.ofReal_ne_top
    · exact ENNReal.tsum_le_tsum (fun k => vol_A k M)

end OMA.P_mo_134498

theorem OMA.solution : type_of% @OMA.S_mo_134498.main := OMA.P_mo_134498.sol

