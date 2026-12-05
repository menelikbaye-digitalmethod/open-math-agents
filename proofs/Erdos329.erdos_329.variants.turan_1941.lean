import FormalConjectures.ErdosProblems.«329»

-- Problem: Erdős Problem 329: Maximum Density of Sidon Sets — turan 1941
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/329.lean:85 (declaration Erdos329.erdos_329.variants.turan_1941)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

lemma wc (F : Finset ℕ) (N u : ℕ) (hF : ∀ a ∈ F, a ≤ N)
    (hS : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + c = b + d →
      (a = b ∧ c = d) ∨ (a = d ∧ c = b)) :
    (F.card * u) ^ 2 ≤ (N + u) * (F.card * u + u * u) := by
  classical
  set W : ℕ → Finset ℕ := fun t => F.filter (fun a => a ≤ t ∧ t < a + u) with hW
  have h1 : ∑ t ∈ range (N + u), (W t).card = F.card * u := by
    simp only [hW, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter, show (range (N + u)).filter (fun t => a ≤ t ∧ t < a + u) = Ico a (a + u) by
      ext t; have := hF a ha; simp only [mem_filter, mem_range, mem_Ico]; omega]
    simp
  have h2 : ∑ t ∈ range (N + u), (W t).offDiag.card ≤ u * u := by
    rw [← card_sigma]
    refine (card_le_card_of_injOn (fun p => (p.1 - p.2.1, p.1 - p.2.2)) ?_ ?_ :
      ((range (N + u)).sigma (fun t => (W t).offDiag)).card ≤ (range u).offDiag.card).trans ?_
    · rintro ⟨t, a, b⟩ hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, hW, mem_filter, mem_range] at hp ⊢
      omega
    · rintro ⟨t, a, b⟩ hp ⟨t', a', b'⟩ hp' heq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, hW, mem_filter, mem_range,
        Prod.mk.injEq] at hp hp' heq
      obtain ⟨-, ⟨haF, ha1, ha2⟩, ⟨hbF, hb1, hb2⟩, hab⟩ := hp
      obtain ⟨-, ⟨haF', ha1', ha2'⟩, ⟨hbF', hb1', hb2'⟩, hab'⟩ := hp'
      rcases hS a haF a' haF' b' hbF' b hbF (by omega) with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · obtain rfl : t = t' := by omega
        rfl
      · exact absurd h1 hab
    · rw [offDiag_card]; simp
  have h3 : (∑ t ∈ range (N + u), (W t).card) ^ 2 ≤
      (range (N + u)).card * ∑ t ∈ range (N + u), (W t).card ^ 2 := sq_sum_le_card_mul_sum_sq
  have h4 : ∀ t, (W t).card ^ 2 = (W t).card + (W t).offDiag.card := fun t => by
    rw [offDiag_card, sq]
    have := Nat.le_mul_self (W t).card
    omega
  simp_rw [h4] at h3
  rw [sum_add_distrib, h1, card_range] at h3
  exact h3.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 _))

lemma rb (ε N u k : ℝ) (hε : 0 < ε) (hN : 0 < N) (hk1 : 1 ≤ k)
    (hu1 : ε * N ≤ u) (hu2 : u ≤ ε * N + 1)
    (h : k ^ 2 * u ≤ (N + u) * (k + u))
    (hk : (1 + ε) ^ 2 * N < k ^ 2) :
    ε ^ 2 * k < 2 * (1 + ε) ^ 2 := by
  have hu : 0 < u := lt_of_lt_of_le (mul_pos hε hN) hu1
  have hk0 : 0 < k := by linarith
  have s1 : ε * k ^ 2 ≤ (1 + ε) * (k + u) := by
    have e1 : ε * (N + u) ≤ (1 + ε) * u := by nlinarith
    have := mul_le_mul_of_nonneg_left h hε.le
    have := mul_le_mul_of_nonneg_right e1 (by positivity : 0 ≤ k + u)
    exact le_of_mul_le_mul_right (by nlinarith) hu
  have s2 : ε * k ^ 2 ≤ (1 + ε) * (k + 1) + ε * ((1 + ε) * N) := by nlinarith
  have s3 : (1 + ε) * (ε * ((1 + ε) * N)) < ε * k ^ 2 := by nlinarith
  have s4 : ε ^ 2 * k ^ 2 < (1 + ε) ^ 2 * (k + 1) := by nlinarith
  have s5 : ε ^ 2 * k ^ 2 < (2 * (1 + ε) ^ 2) * k := by nlinarith [sq_nonneg (1 + ε)]
  exact lt_of_mul_lt_mul_right (by nlinarith : (ε ^ 2 * k) * k < (2 * (1 + ε) ^ 2) * k) hk0.le

theorem OMA.solution : type_of% @Erdos329.erdos_329.variants.turan_1941 := by
  classical
  intro A hA
  unfold Erdos329.sidonUpperDensity
  apply le_of_forall_pos_le_add
  intro ε hε
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0)
    fun N => ?_) ?_
  · unfold Erdos329.sqrtPartialDensity
    positivity
  set K : ℝ := 2 * (1 + ε) ^ 2 / ε ^ 2 with hK
  obtain ⟨N0, hN0⟩ := exists_nat_ge (K ^ 2 + 1)
  filter_upwards [Filter.eventually_ge_atTop (N0 + 1)] with N hN
  have hN' : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith [sq_nonneg K]
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  unfold Erdos329.sqrtPartialDensity
  set F : Finset ℕ := (Icc 1 N).filter (fun a => a ∈ A) with hFdef
  have hcoe : (A ∩ Set.Icc 1 N) = (F : Set ℕ) := by
    ext x
    simp only [hFdef, Set.mem_inter_iff, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_ofPred_eq]
    tauto
  rw [hcoe, Set.ncard_coe_finset, div_le_iff₀ hsq]
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (F.card : ℝ) := ⟨_, rfl⟩
  rw [← hk] at hcon
  have hk0 : 0 < k := lt_of_le_of_lt (by positivity) hcon
  have hk1 : 1 ≤ k := by
    rw [hk] at hk0 ⊢
    exact_mod_cast Nat.cast_pos.1 hk0
  set u : ℕ := ⌈ε * N⌉₊ with hu
  have hu1 : ε * N ≤ (u : ℝ) := Nat.le_ceil _
  have hu2 : (u : ℝ) ≤ ε * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hupos : (0 : ℝ) < u := lt_of_lt_of_le (mul_pos hε hNpos) hu1
  have hwin := wc F N u
    (fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).2)
    (fun a ha b hb c hc d hd =>
      hA a (mem_filter.mp ha).2 b (mem_filter.mp hb).2 c (mem_filter.mp hc).2 d (mem_filter.mp hd).2)
  have hwinR : (k * u) ^ 2 ≤ ((N : ℝ) + u) * (k * u + u * u) := by
    rw [hk]
    exact_mod_cast hwin
  have hkk : (1 + ε) ^ 2 * N < k ^ 2 := by
    have := mul_self_lt_mul_self (by positivity : 0 ≤ (1 + ε) * Real.sqrt N) hcon
    nlinarith [Real.mul_self_sqrt hNpos.le]
  have hb := rb ε N u k hε hNpos hk1 hu1 hu2 (le_of_mul_le_mul_right
    (by nlinarith : (k ^ 2 * u) * u ≤ (((N : ℝ) + u) * (k + u)) * u) hupos) hkk
  have hkK : k < K := by
    rw [hK, lt_div_iff₀ (by positivity)]
    linarith
  have hsqk : Real.sqrt N < k := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  nlinarith [Real.mul_self_sqrt hNpos.le]
