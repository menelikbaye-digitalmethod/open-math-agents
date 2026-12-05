import OMAStatements.S_mo_293913

namespace MO293913Proof

open Real Set Finset OMA.S_mo_293913

/-! ### Part 1: Elementary log/entropy inequalities and compactness -/

private lemma negMulLog_sub_ge {x h : ℝ} (hx : 0 < x) (hxh : 0 < x + h) :
    -(h * log x + h + h ^ 2 / x) ≤ negMulLog (x + h) - negMulLog x := by
  have h1 : log ((x + h) / x) ≤ (x + h) / x - 1 := log_le_sub_one_of_pos (div_pos hxh hx)
  have h2 : log (x + h) - log x = log ((x + h) / x) := (log_div hxh.ne' hx.ne').symm
  have h3 : (x + h) * (log (x + h) - log x) ≤ (x + h) * ((x + h) / x - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hxh.le
  have h4 : (x + h) * ((x + h) / x - 1) = h + h ^ 2 / x := by field_simp; ring
  have h5 : negMulLog (x + h) - negMulLog x = -((x + h) * (log (x + h) - log x) + h * log x) := by
    simp only [negMulLog]; ring
  linarith

private lemma negMulLog_add_sub_ge {x h : ℝ} (hx : 0 < x) (hh1 : 0 < x + h) (hh2 : 0 < x - h) :
    -2 * h ^ 2 / x ≤ negMulLog (x + h) + negMulLog (x - h) - 2 * negMulLog x := by
  have h1 := negMulLog_sub_ge hx hh1
  have h2 := negMulLog_sub_ge (h := -h) hx (by linarith)
  have h3 : x + -h = x - h := by ring
  rw [h3] at h2
  have h4 : (-h) ^ 2 = h ^ 2 := by ring
  rw [h4] at h2
  have h5 : -(h * log x + h + h ^ 2 / x) + -(-h * log x + -h + h ^ 2 / x) = -2 * h ^ 2 / x := by
    ring
  linarith

private lemma entropy_le_log_card {n : ℕ} {p : Law n} (hp : p ∈ stdSimplex ℝ (Fin n))
    {A : Finset (Fin n)} (hsupp : ∀ i, p i ≠ 0 → i ∈ A) (hA : A.Nonempty) :
    entropy p ≤ log (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
  have hsumA : ∑ i ∈ A, p i = 1 := by
    rw [← hp.2]
    refine Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_
    by_contra hne
    exact hi (hsupp i hne)
  have hentA : entropy p = ∑ i ∈ A, negMulLog (p i) := by
    unfold entropy
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_
    have hp0 : p i = 0 := by by_contra hne; exact hi (hsupp i hne)
    simp [hp0]
  rw [hentA]
  have hterm : ∀ i ∈ A, negMulLog (p i) ≤ p i * log (A.card : ℝ) + ((A.card : ℝ)⁻¹ - p i) := by
    intro i _
    rcases eq_or_lt_of_le (hp.1 i) with hp0 | hppos
    · rw [← hp0, negMulLog_zero, zero_mul, zero_add, sub_zero]
      positivity
    · have h1 := log_le_sub_one_of_pos (div_pos (inv_pos.2 hApos) hppos)
      have h2 := mul_le_mul_of_nonneg_left h1 hppos.le
      have h3 : p i * ((A.card : ℝ)⁻¹ / p i - 1) = (A.card : ℝ)⁻¹ - p i := by field_simp
      have h4 : log ((A.card : ℝ)⁻¹ / p i) = -log (A.card : ℝ) - log (p i) := by
        rw [log_div (inv_pos.2 hApos).ne' hppos.ne', log_inv]
      simp only [negMulLog]
      nlinarith
  calc ∑ i ∈ A, negMulLog (p i)
      ≤ ∑ i ∈ A, (p i * log (A.card : ℝ) + ((A.card : ℝ)⁻¹ - p i)) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ A, p i) * log (A.card : ℝ) + ((∑ _i ∈ A, (A.card : ℝ)⁻¹) - ∑ i ∈ A, p i) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = log (A.card : ℝ) := by
        rw [hsumA, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hApos.ne']
        ring

private lemma entropy_le_log_n {n : ℕ} (hn : 0 < n) {p : Law n} (hp : p ∈ stdSimplex ℝ (Fin n)) :
    entropy p ≤ log (n : ℝ) := by
  have h := entropy_le_log_card hp (A := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hn))
  simpa using h

private lemma continuous_entropy {n : ℕ} : Continuous (entropy : Law n → ℝ) := by
  unfold entropy
  exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

private lemma continuous_jointEntropy {n : ℕ} : Continuous (jointEntropy : LawPair n → ℝ) :=
  (continuous_entropy.comp continuous_fst).add (continuous_entropy.comp continuous_snd)

private lemma continuous_overlap {n : ℕ} : Continuous (fun pq : LawPair n => overlap pq.1 pq.2) := by
  unfold overlap
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

private lemma isCompact_feasible (n : ℕ) (ε : ℝ) : IsCompact (feasible n ε) := by
  have h1 : IsCompact ((stdSimplex ℝ (Fin n)).prod (stdSimplex ℝ (Fin n))) :=
    IsCompact.prod (isCompact_stdSimplex ℝ (Fin n)) (isCompact_stdSimplex ℝ (Fin n))
  have h2 : IsClosed {pq : LawPair n | overlap pq.1 pq.2 = ε} :=
    isClosed_eq continuous_overlap continuous_const
  exact h1.inter_right h2

private lemma feasible_symm {n : ℕ} {ε : ℝ} {p q : Law n} (h : (p, q) ∈ feasible n ε) :
    (q, p) ∈ feasible n ε := by
  refine ⟨⟨h.1.2, h.1.1⟩, ?_⟩
  have hov : overlap q p = overlap p q := by
    unfold overlap
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact hov.trans h.2

private lemma isMaxOn_symm {n : ℕ} {ε : ℝ} {p q : Law n}
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q)) :
    IsMaxOn jointEntropy (feasible n ε) (q, p) := by
  intro rs hrs
  have h1 : jointEntropy (rs.2, rs.1) ≤ jointEntropy (p, q) := hmax (feasible_symm hrs)
  have h2 : jointEntropy (rs.2, rs.1) = jointEntropy rs := add_comm _ _
  have h3 : jointEntropy (q, p) = jointEntropy (p, q) := add_comm _ _
  show jointEntropy rs ≤ jointEntropy (q, p)
  linarith

/-! ### Part 2: Clauses 1, 2, 4, 6 -/

private lemma clause1 :
    ∀ (ε : ℝ) (p q : Law 1), (p, q) ∈ feasible 1 ε → ε = 1 ∧ jointEntropy (p, q) = 0 := by
  intro ε p q ⟨⟨hp, hq⟩, hov⟩
  have hp0 : p 0 = 1 := by simpa using hp.2
  have hq0 : q 0 = 1 := by simpa using hq.2
  refine ⟨?_, ?_⟩
  · rw [← hov]
    simp [overlap, hp0, hq0]
  · simp [jointEntropy, entropy, hp0, hq0]

private lemma uniformOn_mem_stdSimplex {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    uniformOn S ∈ stdSimplex ℝ (Fin n) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  refine ⟨fun i => by dsimp [uniformOn]; split_ifs <;> positivity, ?_⟩
  simp only [uniformOn, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hpos.ne'

private lemma entropy_uniformOn {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    entropy (uniformOn S) = log (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  unfold entropy uniformOn
  have hstep : ∀ i : Fin n,
      negMulLog (if i ∈ S then (S.card : ℝ)⁻¹ else 0) =
      if i ∈ S then negMulLog ((S.card : ℝ)⁻¹) else 0 := by
    intro i; split_ifs <;> simp
  simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    negMulLog, log_inv]
  field_simp

private lemma nat_mul_le_half_mul_sub {a b n : ℕ} (h : a + b ≤ n) :
    a * b ≤ (n / 2) * (n - n / 2) := by
  have h4 : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast this
  have hsq : (a + b) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
  have hle : 4 * (a * b) ≤ n ^ 2 := h4.trans hsq
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with heven | hodd
  · have hsub : n - n / 2 = n / 2 := by omega
    have hnsq : n ^ 2 = 4 * ((n / 2) * (n - n / 2)) := by rw [hsub]; nlinarith
    omega
  · have hsub : n - n / 2 = n / 2 + 1 := by omega
    have hnsq : n ^ 2 = 4 * ((n / 2) * (n - n / 2)) + 1 := by rw [hsub]; nlinarith
    omega

private lemma clause2 :
    ∀ n : ℕ, 2 ≤ n → ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (uniformOn S, uniformOn Sᶜ) ∈ feasible n 0 ∧
      jointEntropy (uniformOn S, uniformOn Sᶜ) =
        log (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) ∧
      IsMaxOn jointEntropy (feasible n 0) (uniformOn S, uniformOn Sᶜ) := by
  intro n hn
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < n / 2
  have hScard : S.card = n / 2 := by
    have hbij : S.card = (Finset.range (n / 2)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp [S] at hi; exact Finset.mem_range.2 hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hklt : k < n / 2 := Finset.mem_range.1 hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp [S, hklt]
    simpa using hbij
  have hSccard : Sᶜ.card = n - n / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hScne : Sᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have hfeas : (uniformOn S, uniformOn Sᶜ) ∈ feasible n 0 := by
    refine ⟨⟨uniformOn_mem_stdSimplex hSne, uniformOn_mem_stdSimplex hScne⟩, ?_⟩
    unfold overlap uniformOn
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hent : jointEntropy (uniformOn S, uniformOn Sᶜ) =
      log (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) := by
    unfold jointEntropy
    rw [entropy_uniformOn hSne, entropy_uniformOn hScne, hScard, hSccard,
        log_mul (Nat.cast_pos.2 (by omega)).ne' (Nat.cast_pos.2 (by omega)).ne']
  refine ⟨S, hScard, hfeas, hent, ?_⟩
  rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hov⟩
  show jointEntropy (p, q) ≤ jointEntropy (uniformOn S, uniformOn Sᶜ)
  rw [hent]
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i => p i ≠ 0
  let B : Finset (Fin n) := Finset.univ.filter fun i => q i ≠ 0
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ i : Fin n, p i = 0 := by
      intro i; by_contra hne
      have : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
      rw [h] at this; exact Finset.notMem_empty i this
    have hsum := hp.2; simp [hall] at hsum
  have hBne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ i : Fin n, q i = 0 := by
      intro i; by_contra hne
      have : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
      rw [h] at this; exact Finset.notMem_empty i this
    have hsum := hq.2; simp [hall] at hsum
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hpi : p i ≠ 0 := (Finset.mem_filter.1 hiA).2
    have hqi : q i ≠ 0 := (Finset.mem_filter.1 hiB).2
    have hmul0 : p i * q i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp.1 j) (hq.1 j)).1 hov i
        (Finset.mem_univ i)
    exact (mul_eq_zero.1 hmul0).elim hpi hqi
  have hsumAB : A.card + B.card ≤ n := by
    have := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
    exact this
  have hprodReal : (A.card : ℝ) * (B.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast nat_mul_le_half_mul_sub hsumAB
  have h1 : entropy p ≤ log (A.card : ℝ) :=
    entropy_le_log_card hp (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hAne
  have h2 : entropy q ≤ log (B.card : ℝ) :=
    entropy_le_log_card hq (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hBne
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hAne.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.2 hBne.card_pos
  calc jointEntropy (p, q)
      = entropy p + entropy q := rfl
    _ ≤ log (A.card : ℝ) + log (B.card : ℝ) := add_le_add h1 h2
    _ = log ((A.card : ℝ) * (B.card : ℝ)) := (log_mul hApos.ne' hBpos.ne').symm
    _ ≤ log (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) :=
        log_le_log (mul_pos hApos hBpos) hprodReal

private lemma uniform_mem_stdSimplex {n : ℕ} (hn : 0 < n) :
    uniform n ∈ stdSimplex ℝ (Fin n) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  refine ⟨fun _ => by dsimp [uniform]; positivity, ?_⟩
  simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hn'.ne'

private lemma entropy_uniform {n : ℕ} (hn : 0 < n) : entropy (uniform n) = log (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  simp only [entropy, uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, negMulLog, log_inv]
  field_simp

private lemma clause4 :
    ∀ n : ℕ, 2 ≤ n → (uniform n, uniform n) ∈ feasible n ((n : ℝ)⁻¹) ∧
      jointEntropy (uniform n, uniform n) = 2 * log (n : ℝ) ∧
      IsMaxOn jointEntropy (feasible n ((n : ℝ)⁻¹)) (uniform n, uniform n) := by
  intro n hn
  have hpos : 0 < n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hpos
  have hfeas : (uniform n, uniform n) ∈ feasible n ((n : ℝ)⁻¹) := by
    refine ⟨⟨uniform_mem_stdSimplex hpos, uniform_mem_stdSimplex hpos⟩, ?_⟩
    change overlap (uniform n) (uniform n) = (n : ℝ)⁻¹
    simp only [overlap, uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hent : jointEntropy (uniform n, uniform n) = 2 * log (n : ℝ) := by
    unfold jointEntropy
    rw [entropy_uniform hpos]
    ring
  refine ⟨hfeas, hent, ?_⟩
  rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, _⟩
  show jointEntropy (p, q) ≤ jointEntropy (uniform n, uniform n)
  rw [hent]
  have h1 := entropy_le_log_n hpos hp
  have h2 := entropy_le_log_n hpos hq
  unfold jointEntropy
  linarith

private lemma atom_mem_stdSimplex {n : ℕ} (i : Fin n) : atom i ∈ stdSimplex ℝ (Fin n) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold atom; by_cases h : j = i <;> simp [h]
  · simp [atom]

private lemma entropy_atom {n : ℕ} (i : Fin n) : entropy (atom i) = 0 := by
  unfold entropy atom
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i <;> simp [h]

private lemma clause6 :
    ∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, (atom i, atom i) ∈ feasible n 1 ∧
      jointEntropy (atom i, atom i) = 0 ∧ IsMaxOn jointEntropy (feasible n 1) (atom i, atom i) := by
  intro n _ i
  have hfeas : (atom i, atom i) ∈ feasible n 1 := by
    refine ⟨⟨atom_mem_stdSimplex i, atom_mem_stdSimplex i⟩, ?_⟩
    change overlap (atom i) (atom i) = 1
    unfold overlap atom
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hent : jointEntropy (atom i, atom i) = 0 := by
    simp [jointEntropy, entropy_atom]
  refine ⟨hfeas, hent, ?_⟩
  rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hov⟩
  show jointEntropy (p, q) ≤ jointEntropy (atom i, atom i)
  rw [hent]
  have hqle1 : ∀ j, q j ≤ 1 := fun j =>
    (Finset.single_le_sum (fun k _ => hq.1 k) (Finset.mem_univ j)).trans_eq hq.2
  have hsum_eq : ∑ j : Fin n, p j * (1 - q j) = 0 := by
    have : ∑ j : Fin n, p j * (1 - q j) = (∑ j : Fin n, p j) - ∑ j : Fin n, p j * q j := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    change ∑ j : Fin n, p j * q j = 1 at hov
    rw [this, hp.2, hov, sub_self]
  have hzero : ∀ j : Fin n, p j * (1 - q j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp.1 k) (by linarith [hqle1 k])).1
      hsum_eq j (Finset.mem_univ j)
  have hex : ∃ j₀ : Fin n, p j₀ ≠ 0 := by
    by_contra h
    push Not at h
    have := hp.2; simp [h] at this
  rcases hex with ⟨j₀, hpj₀⟩
  have hqj₀ : q j₀ = 1 := by
    have := (mul_eq_zero.1 (hzero j₀)).resolve_left hpj₀
    linarith
  have hq_eq : q = atom j₀ := by
    funext j
    unfold atom
    by_cases hj : j = j₀
    · simp [hj, hqj₀]
    · simp only [Pi.single_eq_of_ne hj]
      have hsum_rest : ∑ k ∈ Finset.univ.erase j₀, q k = 0 := by
        have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ j₀)
        linarith [hq.2]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hq.1 k).1 hsum_rest j
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hpj₀_eq : p j₀ = 1 := by
    have hov' : overlap p (atom j₀) = 1 := hq_eq ▸ hov
    unfold overlap atom at hov'
    rw [Finset.sum_eq_single j₀] at hov'
    · simpa using hov'
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hp_eq : p = atom j₀ := by
    funext j
    unfold atom
    by_cases hj : j = j₀
    · simp [hj, hpj₀_eq]
    · simp only [Pi.single_eq_of_ne hj]
      have hsum_rest : ∑ k ∈ Finset.univ.erase j₀, p k = 0 := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j₀)
        linarith [hp.2]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hp.1 k).1 hsum_rest j
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hje : jointEntropy (p, q) = 0 := by
    rw [hp_eq, hq_eq, jointEntropy, entropy_atom, add_zero]
  linarith

/-! ### Part 3: Strict interiority of global maximizers (modular helpers) -/

private lemma exists_small_negMulLog_gt (M δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ M * t < negMulLog t := by
  let t := min (δ / 2) (exp (-(max M 0 + 1)))
  have htpos : 0 < t := lt_min (by linarith) (exp_pos _)
  have htlt : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htle : t ≤ exp (-(max M 0 + 1)) := min_le_right _ _
  have hlog : log t ≤ -(max M 0 + 1) := by
    calc log t ≤ log (exp (-(max M 0 + 1))) := log_le_log htpos htle
      _ = -(max M 0 + 1) := log_exp _
  have hM : M < -log t := by linarith [le_max_left M 0]
  refine ⟨t, htpos, htlt, ?_⟩
  simp only [negMulLog]
  nlinarith

private lemma negMulLog_shift_bound {x a t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht1 : t < 1)
    (hxh : 0 < x + a * t) :
    -(|a * log x + a| + a ^ 2 / x) * t ≤ negMulLog (x + a * t) - negMulLog x := by
  have hb := negMulLog_sub_ge (h := a * t) hx hxh
  have hsq : (a * t) ^ 2 / x ≤ (a ^ 2 / x) * t := by
    have : (a * t) ^ 2 / x = (a ^ 2 / x) * t * t := by ring
    rw [this]
    have hnonneg : 0 ≤ a ^ 2 / x := by positivity
    nlinarith [mul_nonneg hnonneg ht0.le]
  have hlin : (a * t) * log x + a * t ≤ |a * log x + a| * t := by
    have : (a * t) * log x + a * t = (a * log x + a) * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
  linarith

private lemma interior_caseA {n : ℕ} {ε : ℝ} {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    {i₀ j₁ j₂ : Fin n} (hpi₀ : p i₀ = 0) (hp1 : 0 < p j₁) (hp2 : 0 < p j₂) (hqne : q j₁ ≠ q j₂) :
    False := by
  classical
  have hi1 : i₀ ≠ j₁ := fun h => by rw [h] at hpi₀; linarith
  have hi2 : i₀ ≠ j₂ := fun h => by rw [h] at hpi₀; linarith
  have h12 : j₁ ≠ j₂ := fun h => hqne (congrArg q h)
  let a : ℝ := (q i₀ - q j₂) / (q j₂ - q j₁)
  let b : ℝ := (q j₁ - q i₀) / (q j₂ - q j₁)
  have hden : q j₂ - q j₁ ≠ 0 := sub_ne_zero.2 hqne.symm
  have hab : 1 + a + b = 0 := by dsimp [a, b]; field_simp; ring
  have habq : q i₀ + a * q j₁ + b * q j₂ = 0 := by dsimp [a, b]; field_simp; ring
  let δ := min (p j₁ / (2 * (|a| + 1))) (p j₂ / (2 * (|b| + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let C := |a * log (p j₁) + a| + a ^ 2 / p j₁ + (|b * log (p j₂) + b| + b ^ 2 / p j₂) + 1
  rcases exists_small_negMulLog_gt C (min δ 1) (lt_min hδ zero_lt_one) with ⟨t, ht0, htlt, htlog⟩
  have htδ : t < δ := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_right _ _)
  have hat_bound : |a * t| < p j₁ / 2 := by
    have h1 : t < p j₁ / (2 * (|a| + 1)) := lt_of_lt_of_le htδ (min_le_left _ _)
    rw [abs_mul, abs_of_pos ht0]
    have h3 : (|a| + 1) * (p j₁ / (2 * (|a| + 1))) = p j₁ / 2 := by field_simp
    nlinarith [abs_nonneg a]
  have hbt_bound : |b * t| < p j₂ / 2 := by
    have h1 : t < p j₂ / (2 * (|b| + 1)) := lt_of_lt_of_le htδ (min_le_right _ _)
    rw [abs_mul, abs_of_pos ht0]
    have h3 : (|b| + 1) * (p j₂ / (2 * (|b| + 1))) = p j₂ / 2 := by field_simp
    nlinarith [abs_nonneg b]
  have hp1' : 0 < p j₁ + a * t := by linarith [neg_abs_le (a * t)]
  have hp2' : 0 < p j₂ + b * t := by linarith [neg_abs_le (b * t)]
  let p' : Law n := fun k =>
    if k = i₀ then t else if k = j₁ then p j₁ + a * t else if k = j₂ then p j₂ + b * t else p k
  have hp'_mem : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun k => ?_, ?_⟩
    · dsimp [p']; split_ifs <;> linarith [hp.1 k]
    · have hsub : ∀ k : Fin n,
          p' k - p k = (if k = i₀ then t else 0) + (if k = j₁ then a * t else 0) +
            (if k = j₂ then b * t else 0) := by
        intro k; dsimp [p']
        by_cases h0 : k = i₀
        · subst h0; simp [hi1, hi2, hpi₀]
        · by_cases h1 : k = j₁
          · subst h1; simp [h0, h12]
          · by_cases h2 : k = j₂
            · subst h2; simp [h0, h1]
            · simp [h0, h1, h2]
      have hdiff : ∑ k : Fin n, (p' k - p k) = (1 + a + b) * t := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [Finset.sum_sub_distrib, hp.2, hab, zero_mul] at hdiff
      linarith
  have hov' : overlap p' q = ε := by
    have hsub : ∀ k : Fin n,
        (p' k - p k) * q k = (if k = i₀ then t * q i₀ else 0) +
          (if k = j₁ then a * t * q j₁ else 0) + (if k = j₂ then b * t * q j₂ else 0) := by
      intro k; dsimp [p']
      by_cases h0 : k = i₀
      · subst h0; simp [hi1, hi2, hpi₀]
      · by_cases h1 : k = j₁
        · subst h1; simp [h0, h12]
        · by_cases h2 : k = j₂
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    have hdiff : ∑ k : Fin n, (p' k - p k) * q k = (q i₀ + a * q j₁ + b * q j₂) * t := by
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hov_rw : ∑ k : Fin n, (p' k - p k) * q k = overlap p' q - overlap p q := by
      unfold overlap; simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hov_rw, hov, habq, zero_mul] at hdiff
    linarith
  have hdp : entropy p' - entropy p =
      negMulLog t + (negMulLog (p j₁ + a * t) - negMulLog (p j₁)) +
      (negMulLog (p j₂ + b * t) - negMulLog (p j₂)) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ k : Fin n,
        negMulLog (p' k) - negMulLog (p k) =
          (if k = i₀ then negMulLog t else 0) +
          (if k = j₁ then negMulLog (p j₁ + a * t) - negMulLog (p j₁) else 0) +
          (if k = j₂ then negMulLog (p j₂ + b * t) - negMulLog (p j₂) else 0) := by
      intro k; dsimp [p']
      by_cases h0 : k = i₀
      · subst h0; simp [hi1, hi2, hpi₀]
      · by_cases h1 : k = j₁
        · subst h1; simp [h0, h12]
        · by_cases h2 : k = j₂
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hb1 := negMulLog_shift_bound hp1 ht0 ht1 hp1'
  have hb2 := negMulLog_shift_bound hp2 ht0 ht1 hp2'
  have hle : jointEntropy (p', q) ≤ jointEntropy (p, q) := hmax ⟨⟨hp'_mem, hq⟩, hov'⟩
  unfold jointEntropy at hle
  dsimp only [C] at htlog
  linarith

private lemma interior_caseB1 {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    {j₁ k : Fin n} (hp1 : 0 < p j₁) (hqj₁ : q j₁ = ε) (hpk0 : p k = 0) (hqkpos : 0 < q k) :
    False := by
  classical
  have hkj1 : k ≠ j₁ := fun h => by rw [h] at hpk0; linarith
  let K := |q k - ε| / (p j₁ / 2)
  let δ := min (p j₁ / 4) (min (q k / (2 * (K + 1))) (ε / (2 * (K + 1))))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let C := |(-1 : ℝ) * log (p j₁) + (-1)| + (-1 : ℝ) ^ 2 / p j₁ +
           K * (|log (q k) + 1| + |log ε + 1|) + K ^ 2 / q k + K ^ 2 / ε + 1
  rcases exists_small_negMulLog_gt C (min δ 1) (lt_min hδ zero_lt_one) with ⟨t, ht0, htlt, htlog⟩
  have htδ : t < δ := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_right _ _)
  have htp : t < p j₁ / 4 := lt_of_lt_of_le htδ (min_le_left _ _)
  have hden_pos : p j₁ / 2 < p j₁ - 2 * t := by linarith
  let s : ℝ := t * (q k - ε) / (p j₁ - 2 * t)
  have hs_abs : |s| ≤ K * t := by
    have h1 : |s| = t * |q k - ε| / (p j₁ - 2 * t) := by
      dsimp [s]; rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (show 0 < p j₁ - 2 * t by linarith)]
    rw [h1]
    have h2 : t * |q k - ε| / (p j₁ - 2 * t) ≤ t * |q k - ε| / (p j₁ / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg ht0.le (abs_nonneg _)) (by positivity) hden_pos.le
    have h3 : t * |q k - ε| / (p j₁ / 2) = K * t := by dsimp [K]; ring
    linarith
  have hsk : |s| < q k / 2 := by
    have h1 : t < q k / (2 * (K + 1)) :=
      lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_left _ _))
    have hK0 : 0 ≤ K := by positivity
    have h3 : (K + 1) * (q k / (2 * (K + 1))) = q k / 2 := by field_simp
    nlinarith
  have hsε : |s| < ε / 2 := by
    have h1 : t < ε / (2 * (K + 1)) :=
      lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_right _ _))
    have hK0 : 0 ≤ K := by positivity
    have h3 : (K + 1) * (ε / (2 * (K + 1))) = ε / 2 := by field_simp
    nlinarith
  have hqk' : 0 < q k + s := by linarith [neg_abs_le s]
  have hq1' : 0 < ε - s := by linarith [le_abs_self s]
  let p' : Law n := fun i => if i = k then t else if i = j₁ then p j₁ - t else p i
  let q' : Law n := fun i => if i = k then q k + s else if i = j₁ then ε - s else q i
  have hp'_mem : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [p']; split_ifs <;> linarith [hp.1 i]
    · have hsub : ∀ i : Fin n, p' i - p i = (if i = k then t else 0) + (if i = j₁ then -t else 0) := by
        intro i; dsimp [p']
        by_cases hik : i = k
        · subst hik; simp [hkj1, hpk0]
        · by_cases hi1 : i = j₁
          · subst hi1; simp [hik]
          · simp [hik, hi1]
      have hdiff : ∑ i : Fin n, (p' i - p i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hp.2] at hdiff; linarith
  have hq'_mem : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [q']; split_ifs <;> linarith [hq.1 i]
    · have hsub : ∀ i : Fin n, q' i - q i = (if i = k then s else 0) + (if i = j₁ then -s else 0) := by
        intro i; dsimp [q']
        by_cases hik : i = k
        · subst hik; simp [hkj1]
        · by_cases hi1 : i = j₁
          · subst hi1; simp [hik, hqj₁]
          · simp [hik, hi1]
      have hdiff : ∑ i : Fin n, (q' i - q i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hq.2] at hdiff; linarith
  have hov' : overlap p' q' = ε := by
    have hsub : ∀ i : Fin n,
        p' i * q' i - p i * q i =
          (if i = k then t * (q k + s) else 0) +
          (if i = j₁ then (p j₁ - t) * (ε - s) - p j₁ * ε else 0) := by
      intro i; dsimp [p', q']
      by_cases hik : i = k
      · subst hik; simp [hkj1, hpk0]
      · by_cases hi1 : i = j₁
        · subst hi1; simp [hik, hqj₁]
        · simp [hik, hi1]
    have hdiff : ∑ i : Fin n, (p' i * q' i - p i * q i) = 0 := by
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs_eq : s * (p j₁ - 2 * t) = t * (q k - ε) := by
        dsimp [s]; exact div_mul_cancel₀ _ (by linarith)
      linear_combination -hs_eq
    rw [Finset.sum_sub_distrib] at hdiff
    change overlap p' q' - overlap p q = 0 at hdiff; linarith
  have hdp : entropy p' - entropy p =
      negMulLog t + (negMulLog (p j₁ + (-1) * t) - negMulLog (p j₁)) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (p' i) - negMulLog (p i) =
          (if i = k then negMulLog t else 0) +
          (if i = j₁ then negMulLog (p j₁ + (-1) * t) - negMulLog (p j₁) else 0) := by
      intro i; dsimp [p']
      by_cases hik : i = k
      · subst hik; simp [hkj1, hpk0]
      · by_cases hi1 : i = j₁
        · subst hi1; simp [hik, sub_eq_add_neg]
        · simp [hik, hi1]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdq : entropy q' - entropy q =
      (negMulLog (q k + s) - negMulLog (q k)) + (negMulLog (ε + (-s)) - negMulLog ε) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (q' i) - negMulLog (q i) =
          (if i = k then negMulLog (q k + s) - negMulLog (q k) else 0) +
          (if i = j₁ then negMulLog (ε + (-s)) - negMulLog ε else 0) := by
      intro i; dsimp [q']
      by_cases hik : i = k
      · subst hik; simp [hkj1]
      · by_cases hi1 : i = j₁
        · subst hi1; simp [hik, hqj₁, sub_eq_add_neg]
        · simp [hik, hi1]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hb1 := negMulLog_shift_bound (a := -1) hp1 ht0 ht1 (by linarith)
  have hb2 := negMulLog_sub_ge (h := s) hqkpos hqk'
  have hb3 := negMulLog_sub_ge (h := -s) hε0 (by linarith)
  have hs2 : s ^ 2 ≤ K ^ 2 * t := by
    have hK0 : 0 ≤ K := by positivity
    rw [← sq_abs s]
    nlinarith [abs_nonneg s, sq_nonneg K]
  have h2' : s * log (q k) + s + s ^ 2 / q k ≤ (K * |log (q k) + 1| + K ^ 2 / q k) * t := by
    have ha : s * (log (q k) + 1) ≤ |s| * |log (q k) + 1| := by
      rw [← abs_mul]; exact le_abs_self _
    have ha2 : |s| * |log (q k) + 1| ≤ K * t * |log (q k) + 1| :=
      mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
    have hsq : s ^ 2 / q k ≤ (K ^ 2 / q k) * t := by
      rw [show (K ^ 2 / q k) * t = (K ^ 2 * t) / q k by ring]
      exact div_le_div_of_nonneg_right hs2 hqkpos.le
    linarith
  have h3' : (-s) * log ε + (-s) + (-s) ^ 2 / ε ≤ (K * |log ε + 1| + K ^ 2 / ε) * t := by
    have ha : (-s) * (log ε + 1) ≤ |s| * |log ε + 1| := by
      have : |(-s) * (log ε + 1)| = |s| * |log ε + 1| := by rw [abs_mul, abs_neg]
      rw [← this]; exact le_abs_self _
    have ha2 : |s| * |log ε + 1| ≤ K * t * |log ε + 1| :=
      mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
    have hsq : (-s) ^ 2 / ε ≤ (K ^ 2 / ε) * t := by
      rw [show (-s) ^ 2 = s ^ 2 by ring, show (K ^ 2 / ε) * t = (K ^ 2 * t) / ε by ring]
      exact div_le_div_of_nonneg_right hs2 hε0.le
    linarith
  have hle : jointEntropy (p', q') ≤ jointEntropy (p, q) := hmax ⟨⟨hp'_mem, hq'_mem⟩, hov'⟩
  unfold jointEntropy at hle
  dsimp only [C] at htlog
  linarith

private lemma interior_caseB2a {n : ℕ} {ε : ℝ} {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    {j₁ j₂ : Fin n} (hp1 : 0 < p j₁) (hqj₁ : q j₁ = ε) (hp20 : p j₂ = 0) (hq2ε : q j₂ = ε) :
    False := by
  classical
  have hj21 : j₂ ≠ j₁ := fun h => by rw [h] at hp20; linarith
  let C := |(-1 : ℝ) * log (p j₁) + (-1)| + (-1 : ℝ) ^ 2 / p j₁ + 1
  rcases exists_small_negMulLog_gt C (min (p j₁ / 2) 1) (lt_min (by positivity) zero_lt_one)
    with ⟨t, ht0, htlt, htlog⟩
  have htp : t < p j₁ / 2 := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_right _ _)
  let p' : Law n := fun i => if i = j₂ then t else if i = j₁ then p j₁ - t else p i
  have hp'_mem : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [p']; split_ifs <;> linarith [hp.1 i]
    · have hsub : ∀ i : Fin n, p' i - p i = (if i = j₂ then t else 0) + (if i = j₁ then -t else 0) := by
        intro i; dsimp [p']
        by_cases h2 : i = j₂
        · subst h2; simp [hj21, hp20]
        · by_cases h1 : i = j₁
          · subst h1; simp [h2]
          · simp [h2, h1]
      have hdiff : ∑ i : Fin n, (p' i - p i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hp.2] at hdiff; linarith
  have hov' : overlap p' q = ε := by
    have hsub : ∀ i : Fin n,
        (p' i - p i) * q i = (if i = j₂ then t * ε else 0) + (if i = j₁ then -t * ε else 0) := by
      intro i; dsimp [p']
      by_cases h2 : i = j₂
      · subst h2; simp [hj21, hp20, hq2ε]
      · by_cases h1 : i = j₁
        · subst h1; simp [h2, hqj₁]
        · simp [h2, h1]
    have hdiff : ∑ i : Fin n, (p' i - p i) * q i = 0 := by
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    rw [show (∑ i : Fin n, (p' i - p i) * q i) = overlap p' q - overlap p q from by
      unfold overlap; simp_rw [sub_mul, Finset.sum_sub_distrib]] at hdiff
    linarith
  have hdp : entropy p' - entropy p =
      negMulLog t + (negMulLog (p j₁ + (-1) * t) - negMulLog (p j₁)) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (p' i) - negMulLog (p i) =
          (if i = j₂ then negMulLog t else 0) +
          (if i = j₁ then negMulLog (p j₁ + (-1) * t) - negMulLog (p j₁) else 0) := by
      intro i; dsimp [p']
      by_cases h2 : i = j₂
      · subst h2; simp [hj21, hp20]
      · by_cases h1 : i = j₁
        · subst h1; simp [h2, sub_eq_add_neg]
        · simp [h2, h1]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hb1 := negMulLog_shift_bound (a := -1) hp1 ht0 ht1 (by linarith)
  have hle : jointEntropy (p', q) ≤ jointEntropy (p, q) := hmax ⟨⟨hp'_mem, hq⟩, hov'⟩
  unfold jointEntropy at hle
  dsimp only [C] at htlog
  linarith

private lemma interior_caseB2b_eq {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    {i₀ j₁ j₂ : Fin n} (hpi₀ : p i₀ = 0) (hqi₀ : q i₀ = 0) (hj21 : j₂ ≠ j₁)
    (hp1 : 0 < p j₁) (hpeq : p j₁ = p j₂) (hqj₁ : q j₁ = ε) (hqj₂ : q j₂ = ε) :
    False := by
  classical
  have hi0j1 : i₀ ≠ j₁ := fun h => by rw [h] at hpi₀; linarith
  have hi0j2 : i₀ ≠ j₂ := fun h => by rw [h] at hpi₀; linarith
  set P0 := p j₁
  have hP0 : 0 < P0 := hp1
  have hP2 : p j₂ = P0 := hpeq.symm
  let δ := min (P0 / 4) (1 / 4 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := 2 / P0 + |log (P0 / 2) + 1| + |log P0 + 1| + 2 / P0 + ε / 2 + 1
  rcases exists_small_negMulLog_gt C (min (δ ^ 2) (1 / 16))
    (lt_min (sq_pos_of_pos hδ) (by norm_num)) with ⟨t, ht0, htlt, htlog⟩
  let u : ℝ := sqrt t
  have hu0 : 0 < u := sqrt_pos.2 ht0
  have hu2 : u ^ 2 = t := sq_sqrt ht0.le
  have huδ : u < δ := by
    have htδ2 : t < δ ^ 2 := lt_of_lt_of_le htlt (min_le_left _ _)
    have : sqrt t < sqrt (δ ^ 2) := sqrt_lt_sqrt ht0.le htδ2
    rwa [sqrt_sq hδ.le] at this
  have huP : u < P0 / 4 := lt_of_lt_of_le huδ (min_le_left _ _)
  have hu4 : u < 1 / 4 := lt_of_lt_of_le huδ (min_le_right _ _)
  have hu2P : u ^ 2 < P0 / 4 := by nlinarith
  let s : ℝ := u ^ 2 * ε / (2 * u + u ^ 2)
  have hs0 : 0 < s := by positivity
  have hs_le : s ≤ (ε / 2) * u := by
    dsimp [s]; rw [div_le_iff₀ (by positivity)]
    have hcub : 0 < ε / 2 * u ^ 3 := by positivity
    nlinarith
  have hs_lt : s < ε / 2 := by nlinarith
  let p' : Law n := fun i =>
    if i = i₀ then u ^ 2 else if i = j₁ then P0 + u else if i = j₂ then P0 - u - u ^ 2 else p i
  let q' : Law n := fun i => if i = j₁ then ε + s else if i = j₂ then ε - s else q i
  have hp'_mem : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [p']; split_ifs <;> linarith [hp.1 i]
    · have hsub : ∀ i : Fin n,
          p' i - p i = (if i = i₀ then u ^ 2 else 0) +
            (if i = j₁ then u else 0) + (if i = j₂ then -u - u ^ 2 else 0) := by
        intro i; dsimp [p']
        by_cases h0 : i = i₀
        · subst h0; simp [hi0j1, hi0j2, hpi₀]
        · by_cases h1 : i = j₁
          · subst h1; simp [h0, hj21.symm, P0]
          · by_cases h2 : i = j₂
            · subst h2; simp [h0, h1, hP2]; ring
            · simp [h0, h1, h2]
      have hdiff : ∑ i : Fin n, (p' i - p i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hp.2] at hdiff; linarith
  have hq'_mem : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [q']; split_ifs <;> linarith [hq.1 i]
    · have hsub : ∀ i : Fin n, q' i - q i = (if i = j₁ then s else 0) + (if i = j₂ then -s else 0) := by
        intro i; dsimp [q']
        by_cases h1 : i = j₁
        · subst h1; simp [hj21.symm, hqj₁]
        · by_cases h2 : i = j₂
          · subst h2; simp [h1, hqj₂]
          · simp [h1, h2]
      have hdiff : ∑ i : Fin n, (q' i - q i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hq.2] at hdiff; linarith
  have hov' : overlap p' q' = ε := by
    have hsub : ∀ i : Fin n,
        p' i * q' i - p i * q i =
          (if i = i₀ then 0 else 0) +
          (if i = j₁ then (P0 + u) * (ε + s) - P0 * ε else 0) +
          (if i = j₂ then (P0 - u - u ^ 2) * (ε - s) - P0 * ε else 0) := by
      intro i; dsimp [p', q']
      by_cases h0 : i = i₀
      · subst h0; simp [hi0j1, hi0j2, hpi₀, hqi₀]
      · by_cases h1 : i = j₁
        · subst h1; simp [h0, hj21.symm, hqj₁, P0]
        · by_cases h2 : i = j₂
          · subst h2; simp [h0, h1, hqj₂, hP2]
          · simp [h0, h1, h2]
    have hdiff : ∑ i : Fin n, (p' i * q' i - p i * q i) = 0 := by
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs_eq : s * (2 * u + u ^ 2) = u ^ 2 * ε := by
        dsimp [s]; exact div_mul_cancel₀ _ (by positivity)
      linear_combination hs_eq
    rw [Finset.sum_sub_distrib] at hdiff
    change overlap p' q' - overlap p q = 0 at hdiff; linarith
  have hdp : entropy p' - entropy p =
      negMulLog (u ^ 2) +
      (negMulLog (P0 + u) + negMulLog (P0 - u) - 2 * negMulLog P0) +
      (negMulLog (P0 - u - u ^ 2) - negMulLog (P0 - u)) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (p' i) - negMulLog (p i) =
          (if i = i₀ then negMulLog (u ^ 2) else 0) +
          (if i = j₁ then negMulLog (P0 + u) - negMulLog P0 else 0) +
          (if i = j₂ then negMulLog (P0 - u - u ^ 2) - negMulLog P0 else 0) := by
      intro i; dsimp [p']
      by_cases h0 : i = i₀
      · subst h0; simp [hi0j1, hi0j2, hpi₀]
      · by_cases h1 : i = j₁
        · subst h1; simp [h0, hj21.symm, P0]
        · by_cases h2 : i = j₂
          · subst h2; simp [h0, h1, hP2]
          · simp [h0, h1, h2]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hdq : entropy q' - entropy q =
      negMulLog (ε + s) + negMulLog (ε - s) - 2 * negMulLog ε := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (q' i) - negMulLog (q i) =
          (if i = j₁ then negMulLog (ε + s) - negMulLog ε else 0) +
          (if i = j₂ then negMulLog (ε - s) - negMulLog ε else 0) := by
      intro i; dsimp [q']
      by_cases h1 : i = j₁
      · subst h1; simp [hj21.symm, hqj₁]
      · by_cases h2 : i = j₂
        · subst h2; simp [h1, hqj₂]
        · simp [h1, h2]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hbp1 := negMulLog_add_sub_ge (h := u) hP0 (by linarith) (by linarith)
  have hbq := negMulLog_add_sub_ge (h := s) hε0 (by linarith) (by linarith)
  have hPmu : P0 / 2 < P0 - u := by linarith
  have hbp2 := negMulLog_sub_ge (x := P0 - u) (h := -u ^ 2) (by linarith) (by linarith)
  rw [show P0 - u + -u ^ 2 = P0 - u - u ^ 2 by ring] at hbp2
  have hlog_bnd : |log (P0 - u) + 1| ≤ |log (P0 / 2) + 1| + |log P0 + 1| := by
    have hl1 : log (P0 / 2) ≤ log (P0 - u) := log_le_log (by positivity) hPmu.le
    have hl2 : log (P0 - u) ≤ log P0 := log_le_log (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (log (P0 / 2) + 1), le_abs_self (log P0 + 1),
      abs_nonneg (log (P0 / 2) + 1), abs_nonneg (log P0 + 1)]
  have hbp2' : (-u ^ 2) * log (P0 - u) + (-u ^ 2) + (-u ^ 2) ^ 2 / (P0 - u) ≤
      (|log (P0 / 2) + 1| + |log P0 + 1| + 2 / P0) * u ^ 2 := by
    have ha : (-u ^ 2) * (log (P0 - u) + 1) ≤ |log (P0 - u) + 1| * u ^ 2 := by
      rw [show (-u ^ 2) * (log (P0 - u) + 1) = -(log (P0 - u) + 1) * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg u)
    have ha2 : |log (P0 - u) + 1| * u ^ 2 ≤ (|log (P0 / 2) + 1| + |log P0 + 1|) * u ^ 2 :=
      mul_le_mul_of_nonneg_right hlog_bnd (sq_nonneg u)
    have hsq : (-u ^ 2) ^ 2 / (P0 - u) ≤ (2 / P0) * u ^ 2 := by
      rw [show (-u ^ 2) ^ 2 = u ^ 2 * u ^ 2 by ring]
      have hdiv : u ^ 2 * u ^ 2 / (P0 - u) ≤ u ^ 2 * u ^ 2 / (P0 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPmu.le
      have hu2le1 : u ^ 2 ≤ 1 := by nlinarith
      have hmul : u ^ 2 * u ^ 2 / (P0 / 2) ≤ (2 / P0) * u ^ 2 := by
        rw [show (2 / P0) * u ^ 2 = u ^ 2 * 1 / (P0 / 2) by field_simp]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2le1 (sq_nonneg u))
          (by positivity)
      linarith
    linarith
  have hbq' : 2 * s ^ 2 / ε ≤ (ε / 2) * u ^ 2 := by
    have hsq : s ^ 2 ≤ (ε / 2 * u) ^ 2 := pow_le_pow_left₀ hs0.le hs_le 2
    have hdiv : 2 * s ^ 2 / ε ≤ 2 * (ε / 2 * u) ^ 2 / ε :=
      div_le_div_of_nonneg_right (by linarith only [hsq]) hε0.le
    have heq : 2 * (ε / 2 * u) ^ 2 / ε = (ε / 2) * u ^ 2 := by field_simp
    linarith only [hdiv, heq]
  have hbp1' : -2 * u ^ 2 / P0 = -(2 / P0) * u ^ 2 := by ring
  have hbq_eq : -2 * s ^ 2 / ε = -(2 * s ^ 2 / ε) := by ring
  rw [hbp1'] at hbp1
  rw [hbq_eq] at hbq
  rw [← hu2] at htlog
  have hle : jointEntropy (p', q') ≤ jointEntropy (p, q) := hmax ⟨⟨hp'_mem, hq'_mem⟩, hov'⟩
  dsimp only [jointEntropy] at hle
  have hu2pos : 0 < u ^ 2 := sq_pos_of_pos hu0
  dsimp only [C] at htlog
  linarith only [hdp, hdq, hbp1, hbq, hbp2, hbp2', hbq', htlog, hle, hu2pos]

private lemma interior_caseB2b_ne {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    {i₀ a b : Fin n} (hpi₀ : p i₀ = 0) (hqi₀ : q i₀ = 0) (hab : a ≠ b)
    (hpa : 0 < p a) (hdiff_pos : 0 < p a - p b) (hqa : q a = ε) (hqb : q b = ε) :
    False := by
  classical
  have hi0a : i₀ ≠ a := fun h => by rw [h] at hpi₀; linarith
  have hi0b : i₀ ≠ b := fun h => by rw [h] at hqi₀; linarith
  let D := p a - p b
  let K := 2 * ε / D
  let δ := min (min (p a / 2) (D / 2)) (ε / (2 * (K + 1)))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let C := |(-1 : ℝ) * log (p a) + (-1)| + (-1 : ℝ) ^ 2 / p a + 2 * K ^ 2 / ε + 1
  rcases exists_small_negMulLog_gt C (min δ 1) (lt_min hδ zero_lt_one) with ⟨t, ht0, htlt, htlog⟩
  have htδ : t < δ := lt_of_lt_of_le htlt (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le htlt (min_le_right _ _)
  have hta : t < p a / 2 := lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_left _ _))
  have htD : t < D / 2 := lt_of_lt_of_le htδ ((min_le_left _ _).trans (min_le_right _ _))
  let s : ℝ := t * ε / (D - t)
  have hs0 : 0 < s := div_pos (mul_pos ht0 hε0) (by linarith)
  have hs_le : s ≤ K * t := by
    have h1 : t * ε / (D - t) ≤ t * ε / (D / 2) :=
      div_le_div_of_nonneg_left (mul_pos ht0 hε0).le (by positivity) (by linarith)
    have h2 : t * ε / (D / 2) = K * t := by dsimp [K]; ring
    linarith
  have hsε : s < ε / 2 := by
    have h1 : t < ε / (2 * (K + 1)) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hK0 : 0 ≤ K := by positivity
    have h3 : (K + 1) * (ε / (2 * (K + 1))) = ε / 2 := by field_simp
    nlinarith
  let p' : Law n := fun i => if i = i₀ then t else if i = a then p a - t else p i
  let q' : Law n := fun i => if i = a then ε + s else if i = b then ε - s else q i
  have hp'_mem : p' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [p']; split_ifs <;> linarith [hp.1 i]
    · have hsub : ∀ i : Fin n, p' i - p i = (if i = i₀ then t else 0) + (if i = a then -t else 0) := by
        intro i; dsimp [p']
        by_cases h0 : i = i₀
        · subst h0; simp [hi0a, hpi₀]
        · by_cases ha : i = a
          · subst ha; simp [h0]
          · simp [h0, ha]
      have hdiff : ∑ i : Fin n, (p' i - p i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hp.2] at hdiff; linarith
  have hq'_mem : q' ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [q']; split_ifs <;> linarith [hq.1 i]
    · have hsub : ∀ i : Fin n, q' i - q i = (if i = a then s else 0) + (if i = b then -s else 0) := by
        intro i; dsimp [q']
        by_cases ha : i = a
        · subst ha; simp [hab, hqa]
        · by_cases hb : i = b
          · subst hb; simp [ha, hqb]
          · simp [ha, hb]
      have hdiff : ∑ i : Fin n, (q' i - q i) = 0 := by
        simp_rw [hsub, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [Finset.sum_sub_distrib, hq.2] at hdiff; linarith
  have hov' : overlap p' q' = ε := by
    have hsub : ∀ i : Fin n,
        p' i * q' i - p i * q i =
          (if i = i₀ then 0 else 0) +
          (if i = a then (p a - t) * (ε + s) - p a * ε else 0) +
          (if i = b then p b * (ε - s) - p b * ε else 0) := by
      intro i; dsimp [p', q']
      by_cases h0 : i = i₀
      · subst h0; simp [hi0a, hi0b, hpi₀, hqi₀]
      · by_cases ha : i = a
        · subst ha; simp [h0, hab, hqa]
        · by_cases hb : i = b
          · subst hb; simp [h0, ha, hqb]
          · simp [h0, ha, hb]
    have hdiff : ∑ i : Fin n, (p' i * q' i - p i * q i) = 0 := by
      simp_rw [hsub, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hs_eq : s * (D - t) = t * ε := by dsimp [s]; exact div_mul_cancel₀ _ (by linarith)
      dsimp only [D] at hs_eq
      linear_combination hs_eq
    rw [Finset.sum_sub_distrib] at hdiff
    change overlap p' q' - overlap p q = 0 at hdiff; linarith
  have hdp : entropy p' - entropy p =
      negMulLog t + (negMulLog (p a + (-1) * t) - negMulLog (p a)) := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (p' i) - negMulLog (p i) =
          (if i = i₀ then negMulLog t else 0) +
          (if i = a then negMulLog (p a + (-1) * t) - negMulLog (p a) else 0) := by
      intro i; dsimp [p']
      by_cases h0 : i = i₀
      · subst h0; simp [hi0a, hpi₀]
      · by_cases ha : i = a
        · subst ha; simp [h0, sub_eq_add_neg]
        · simp [h0, ha]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdq : entropy q' - entropy q =
      negMulLog (ε + s) + negMulLog (ε - s) - 2 * negMulLog ε := by
    unfold entropy; rw [← Finset.sum_sub_distrib]
    have hsub : ∀ i : Fin n,
        negMulLog (q' i) - negMulLog (q i) =
          (if i = a then negMulLog (ε + s) - negMulLog ε else 0) +
          (if i = b then negMulLog (ε - s) - negMulLog ε else 0) := by
      intro i; dsimp [q']
      by_cases ha : i = a
      · subst ha; simp [hab, hqa]
      · by_cases hb : i = b
        · subst hb; simp [ha, hqb]
        · simp [ha, hb]
    simp_rw [hsub, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
  have hb1 := negMulLog_shift_bound (a := -1) hpa ht0 ht1 (by linarith)
  have hbq := negMulLog_add_sub_ge (h := s) hε0 (by linarith) (by linarith)
  have hbq' : 2 * s ^ 2 / ε ≤ (2 * K ^ 2 / ε) * t := by
    have hK0 : 0 ≤ K := by positivity
    have hs2 : s ^ 2 ≤ K ^ 2 * t := by nlinarith
    rw [show (2 * K ^ 2 / ε) * t = 2 * (K ^ 2 * t) / ε by ring]
    exact div_le_div_of_nonneg_right (by linarith) hε0.le
  rw [show -2 * s ^ 2 / ε = -(2 * s ^ 2 / ε) by ring] at hbq
  have hle : jointEntropy (p', q') ≤ jointEntropy (p, q) := hmax ⟨⟨hp'_mem, hq'_mem⟩, hov'⟩
  unfold jointEntropy at hle
  dsimp only [C] at htlog
  linarith

private lemma maximizer_pos_left {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {p q : Law n} (hfeas : (p, q) ∈ feasible n ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q)) :
    ∀ i : Fin n, 0 < p i := by
  rcases hfeas with ⟨⟨hp, hq⟩, hov⟩
  intro i₀
  by_contra hnotpos
  have hpi₀ : p i₀ = 0 := le_antisymm (not_lt.1 hnotpos) (hp.1 i₀)
  by_cases hcaseA : ∃ j₁ j₂ : Fin n, 0 < p j₁ ∧ 0 < p j₂ ∧ q j₁ ≠ q j₂
  · rcases hcaseA with ⟨j₁, j₂, hp1, hp2, hqne⟩
    exact interior_caseA hp hq hov hmax hpi₀ hp1 hp2 hqne
  · push Not at hcaseA
    have hex1 : ∃ j₁ : Fin n, 0 < p j₁ := by
      by_contra h; push Not at h
      have hall : ∀ j : Fin n, p j = 0 := fun j => le_antisymm (h j) (hp.1 j)
      have := hp.2; simp [hall] at this
    rcases hex1 with ⟨j₁, hp1⟩
    have hq_const : ∀ j : Fin n, 0 < p j → q j = ε := by
      have hqj₁ : q j₁ = ε := by
        have hsum : ∑ j : Fin n, p j * q j = ∑ j : Fin n, p j * q j₁ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases eq_or_lt_of_le (hp.1 j) with hp0 | hppos
          · have hp0' : p j = 0 := hp0.symm
            simp [hp0']
          · rw [hcaseA j j₁ hppos hp1]
        rw [← Finset.sum_mul, hp.2, one_mul] at hsum
        exact hsum.symm.trans hov
      intro j hpj; exact (hcaseA j j₁ hpj hp1).trans hqj₁
    have hqj₁ : q j₁ = ε := hq_const j₁ hp1
    by_cases hB1 : ∃ k : Fin n, p k = 0 ∧ 0 < q k ∧ q k ≠ ε
    · rcases hB1 with ⟨k, hpk0, hqkpos, _⟩
      exact interior_caseB1 hε0 hp hq hov hmax hp1 hqj₁ hpk0 hqkpos
    · push Not at hB1
      by_cases hB2a : ∃ j₂ : Fin n, p j₂ = 0 ∧ q j₂ = ε
      · rcases hB2a with ⟨j₂, hp20, hq2ε⟩
        exact interior_caseB2a hp hq hov hmax hp1 hqj₁ hp20 hq2ε
      · push Not at hB2a
        have hq0_of_p0 : ∀ k : Fin n, p k = 0 → q k = 0 := by
          intro k hpk
          have hle : q k ≤ 0 := by
            by_contra hpos; exact hB2a k hpk (hB1 k hpk (not_le.1 hpos))
          exact le_antisymm hle (hq.1 k)
        have hqi₀ : q i₀ = 0 := hq0_of_p0 i₀ hpi₀
        have hex2 : ∃ j₂ : Fin n, j₂ ≠ j₁ ∧ 0 < p j₂ := by
          by_contra h; push Not at h
          have hq_rest : ∀ j : Fin n, j ≠ j₁ → q j = 0 := fun j hj =>
            hq0_of_p0 j (le_antisymm (h j hj) (hp.1 j))
          have hsumq : ∑ j : Fin n, q j = q j₁ := by
            rw [Finset.sum_eq_single j₁]
            · intro j _ hj; exact hq_rest j hj
            · intro hi; exact absurd (Finset.mem_univ j₁) hi
          linarith [hq.2]
        rcases hex2 with ⟨j₂, hj21, hp2⟩
        have hqj₂ : q j₂ = ε := hq_const j₂ hp2
        by_cases hpeq : p j₁ = p j₂
        · exact interior_caseB2b_eq hε0 hp hq hov hmax hpi₀ hqi₀ hj21 hp1 hpeq hqj₁ hqj₂
        · rcases lt_or_gt_of_ne (Ne.symm hpeq) with hlt | hgt
          · exact interior_caseB2b_ne hε0 hp hq hov hmax hpi₀ hqi₀ hj21.symm hp1 (by linarith)
              hqj₁ hqj₂
          · exact interior_caseB2b_ne hε0 hp hq hov hmax hpi₀ hqi₀ hj21 hp2 (by linarith)
              hqj₂ hqj₁

private lemma maximizer_pos_both {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {p q : Law n} (hfeas : (p, q) ∈ feasible n ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q)) :
    (∀ i : Fin n, 0 < p i) ∧ (∀ i : Fin n, 0 < q i) :=
  ⟨maximizer_pos_left hε0 hε1 hfeas hmax,
   maximizer_pos_left hε0 hε1 (feasible_symm hfeas) (isMaxOn_symm hmax)⟩

/-! ### Part 4: 1D Lagrange multipliers at interior maximizers -/

private lemma stationary_dir {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) (hov : overlap p q = ε)
    (hp_pos : ∀ i : Fin n, 0 < p i)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q))
    (v : Law n) (hvsum : ∑ i, v i = 0) (hvq : ∑ i, v i * q i = 0) :
    ∑ i, v i * log (p i) = 0 := by
  let g : ℝ → ℝ := fun t => entropy (fun i => p i + t * v i)
  have hloc : IsLocalMax g 0 := by
    have hpos_all : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → 0 ≤ p i + t * v i := by
      intro i
      refine ⟨p i / (|v i| + 1), div_pos (hp_pos i) (by positivity), fun t ht => ?_⟩
      have h1 : |t * v i| ≤ p i := by
        rw [abs_mul]
        have hposv : (0 : ℝ) < |v i| + 1 := by positivity
        have hle : |t| * |v i| ≤ (p i / (|v i| + 1)) * (|v i| + 1) :=
          mul_le_mul ht.le (by linarith) (abs_nonneg _) (div_nonneg (hp_pos i).le hposv.le)
        have heq : p i / (|v i| + 1) * (|v i| + 1) = p i := div_mul_cancel₀ _ hposv.ne'
        linarith
      linarith [neg_abs_le (t * v i)]
    choose δ hδpos hδle using hpos_all
    let δ₀ : ℝ := Finset.univ.inf'
      (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (by omega))) δ
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun i _ => hδpos i
    rw [IsLocalMax, IsMaxFilter, Filter.eventually_iff, Metric.mem_nhds_iff]
    refine ⟨δ₀, hδ₀, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    let pt : Law n := fun i => p i + t * v i
    have hpt : pt ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => hδle i t (lt_of_lt_of_le ht (Finset.inf'_le _ (Finset.mem_univ i))), ?_⟩
      simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hvsum, mul_zero, add_zero]
    have hovt : overlap pt q = ε := by
      unfold overlap
      have : ∑ i : Fin n, (p i + t * v i) * q i =
          (∑ i : Fin n, p i * q i) + t * ∑ i : Fin n, v i * q i := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      change ∑ i : Fin n, (p i + t * v i) * q i = ε
      rw [this, hvq, mul_zero, add_zero]
      exact hov
    have hle : jointEntropy (pt, q) ≤ jointEntropy (p, q) := hmax ⟨⟨hpt, hq⟩, hovt⟩
    unfold jointEntropy at hle
    change entropy pt ≤ entropy (fun i => p i + 0 * v i)
    simp only [zero_mul, add_zero]
    linarith
  have hderiv : HasDerivAt g (∑ i : Fin n, (-log (p i) - 1) * v i) 0 := by
    unfold g entropy
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    have hne : p i + 0 * v i ≠ 0 := by simp [(hp_pos i).ne']
    have hcomp : HasDerivAt (fun t : ℝ => negMulLog (p i + t * v i))
        ((-log (p i + 0 * v i) - 1) * v i) 0 :=
      HasDerivAt.comp (0 : ℝ) (hasDerivAt_negMulLog hne) hlin
    rw [zero_mul, add_zero] at hcomp
    exact hcomp
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  have hrw : ∑ i : Fin n, (-log (p i) - 1) * v i = -(∑ i : Fin n, v i * log (p i)) - ∑ i : Fin n, v i := by
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, one_mul, mul_comm]
  rw [hrw, hvsum, sub_zero] at hzero
  linarith

private lemma stationary_linear_rel {n : ℕ} {p q : Law n}
    (hdir : ∀ v : Law n, (∑ i, v i = 0) → (∑ i, v i * q i = 0) → ∑ i, v i * log (p i) = 0)
    {j₁ j₂ : Fin n} (hqne : q j₁ ≠ q j₂) :
    ∀ i : Fin n, log (p i) + (-(log (p j₁) - log (p j₂)) / (q j₁ - q j₂)) * q i =
      log (p j₁) + (-(log (p j₁) - log (p j₂)) / (q j₁ - q j₂)) * q j₁ := by
  classical
  intro i
  have hden : q j₁ - q j₂ ≠ 0 := sub_ne_zero.2 hqne
  let α : ℝ := (q j₂ - q i) / (q j₁ - q j₂)
  let β : ℝ := (q i - q j₁) / (q j₁ - q j₂)
  let v : Law n := fun k =>
    (if k = i then 1 else 0) + (if k = j₁ then α else 0) + (if k = j₂ then β else 0)
  have hvsum : ∑ k : Fin n, v k = 0 := by
    simp only [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [α, β]; field_simp; ring
  have hvq : ∑ k : Fin n, v k * q k = 0 := by
    simp only [v, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [α, β]; field_simp; ring
  have h0 := hdir v hvsum hvq
  have hrw : ∑ k : Fin n, v k * log (p k) = log (p i) + α * log (p j₁) + β * log (p j₂) := by
    simp only [v, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hrw] at h0
  dsimp [α, β] at h0
  field_simp at h0 ⊢
  linarith

private lemma maximizer_stationary {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεne : ε ≠ (n : ℝ)⁻¹)
    {p q : Law n} (hfeas : (p, q) ∈ feasible n ε)
    (hmax : IsMaxOn jointEntropy (feasible n ε) (p, q)) :
    ∃ A B c : ℝ,
      (∀ i : Fin n, 0 < p i ∧ 0 < q i) ∧
      (∀ i : Fin n, log (p i) + c * q i = A) ∧
      (∀ i : Fin n, log (q i) + c * p i = B) := by
  classical
  have ⟨hp_pos, hq_pos⟩ := maximizer_pos_both hε0 hε1 hfeas hmax
  have hfeas_symm := feasible_symm hfeas
  rcases hfeas with ⟨⟨hp, hq⟩, hov⟩
  have hp_nonconst : ∃ a b : Fin n, p a ≠ p b := by
    by_contra h; push Not at h
    have i0 : Fin n := ⟨0, by omega⟩
    have hsum : ∑ i : Fin n, p i = (n : ℝ) * p i0 := by simp [h _ i0]
    have hpi0 : p i0 = (n : ℝ)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hp.2] at hsum; field_simp at hsum ⊢; linarith
    have hov' : overlap p q = (n : ℝ)⁻¹ := by
      unfold overlap; simp_rw [h _ i0, hpi0, ← Finset.mul_sum, hq.2, mul_one]
    exact hεne (hov.symm.trans hov')
  have hq_nonconst : ∃ a b : Fin n, q a ≠ q b := by
    by_contra h; push Not at h
    have i0 : Fin n := ⟨0, by omega⟩
    have hsum : ∑ i : Fin n, q i = (n : ℝ) * q i0 := by simp [h _ i0]
    have hqi0 : q i0 = (n : ℝ)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hq.2] at hsum; field_simp at hsum ⊢; linarith
    have hov' : overlap p q = (n : ℝ)⁻¹ := by
      unfold overlap; simp_rw [h _ i0, hqi0, ← Finset.sum_mul, hp.2, one_mul]
    exact hεne (hov.symm.trans hov')
  rcases hq_nonconst with ⟨j₁, j₂, hqne⟩
  rcases hp_nonconst with ⟨k₁, k₂, hpne⟩
  let c : ℝ := -(log (p j₁) - log (p j₂)) / (q j₁ - q j₂)
  let A : ℝ := log (p j₁) + c * q j₁
  let c' : ℝ := -(log (q k₁) - log (q k₂)) / (p k₁ - p k₂)
  let B : ℝ := log (q k₁) + c' * p k₁
  have hstat_p : ∀ i : Fin n, log (p i) + c * q i = A :=
    stationary_linear_rel (stationary_dir hn hp hq hov hp_pos hmax) hqne
  have hstat_q : ∀ i : Fin n, log (q i) + c' * p i = B :=
    stationary_linear_rel (stationary_dir hn hq hp hfeas_symm.2 hq_pos (isMaxOn_symm hmax)) hpne
  -- Show c' = c via coupled variation
  have hc_eq : c' = c := by
    let v : Law n := fun i => (if i = j₁ then 1 else 0) - (if i = j₂ then 1 else 0)
    let w : Law n := fun i => (if i = k₁ then 1 else 0) - (if i = k₂ then 1 else 0)
    have hvsum : ∑ i : Fin n, v i = 0 := by simp [v]
    have hwsum : ∑ i : Fin n, w i = 0 := by simp [w]
    have hvq : ∑ i : Fin n, v i * q i = q j₁ - q j₂ := by simp [v, sub_mul]
    have hwp : ∑ i : Fin n, w i * p i = p k₁ - p k₂ := by simp [w, sub_mul]
    let dvw : ℝ := ∑ i : Fin n, v i * w i
    let s : ℝ → ℝ := fun t => -(t * (q j₁ - q j₂)) / ((p k₁ - p k₂) + t * dvw)
    have hpne' : p k₁ - p k₂ ≠ 0 := sub_ne_zero.2 hpne
    have hs_deriv : HasDerivAt s (-(q j₁ - q j₂) / (p k₁ - p k₂)) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => -(t * (q j₁ - q j₂))) (-(q j₁ - q j₂)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t * (q j₁ - q j₂)) (1 * (q j₁ - q j₂)) 0 :=
          (hasDerivAt_id (0 : ℝ)).mul_const (q j₁ - q j₂)
        rw [one_mul] at h1
        exact h1.neg
      have hden : HasDerivAt (fun t : ℝ => (p k₁ - p k₂) + t * dvw) dvw 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const dvw).const_add (p k₁ - p k₂)
        simpa [one_mul] using this
      have hq0 : (p k₁ - p k₂) + 0 * dvw ≠ 0 := by simpa using hpne'
      have hdiv := hnum.div hden hq0
      have hval :
          (-(q j₁ - q j₂) * ((p k₁ - p k₂) + 0 * dvw) - -(0 * (q j₁ - q j₂)) * dvw) /
            ((p k₁ - p k₂) + 0 * dvw) ^ 2 = -(q j₁ - q j₂) / (p k₁ - p k₂) := by
        field_simp; ring
      rw [hval] at hdiv
      exact hdiv
    have hs0 : s 0 = 0 := by simp [s]
    have hs_cont : ContinuousAt s 0 := hs_deriv.continuousAt
    let G : ℝ → ℝ := fun t =>
      entropy (fun i => p i + t * v i) + entropy (fun i => q i + s t * w i)
    have hloc : IsLocalMax G 0 := by
      have hpos_p : ∀ i : Fin n, ∀ᶠ t in nhds (0 : ℝ), 0 ≤ p i + t * v i := by
        intro i
        have hcont : ContinuousAt (fun t : ℝ => p i + t * v i) 0 := by fun_prop
        have h0 : 0 < p i + 0 * v i := by simpa using hp_pos i
        exact (hcont.eventually (Ioi_mem_nhds h0)).mono fun t ht => ht.le
      have hpos_q : ∀ i : Fin n, ∀ᶠ t in nhds (0 : ℝ), 0 ≤ q i + s t * w i := by
        intro i
        have hcont : ContinuousAt (fun t : ℝ => q i + s t * w i) 0 :=
          continuousAt_const.add (hs_cont.mul continuousAt_const)
        have h0 : 0 < q i + s 0 * w i := by simpa [hs0] using hq_pos i
        exact (hcont.eventually (Ioi_mem_nhds h0)).mono fun t ht => ht.le
      have hden_ne : ∀ᶠ t in nhds (0 : ℝ), (p k₁ - p k₂) + t * dvw ≠ 0 := by
        have hcont : ContinuousAt (fun t : ℝ => (p k₁ - p k₂) + t * dvw) 0 := by fun_prop
        have h0 : (p k₁ - p k₂) + 0 * dvw ≠ 0 := by simpa using hpne'
        exact hcont.eventually (isOpen_ne.mem_nhds h0)
      have hall_p : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n, 0 ≤ p i + t * v i :=
        Filter.eventually_all.2 hpos_p
      have hall_q : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n, 0 ≤ q i + s t * w i :=
        Filter.eventually_all.2 hpos_q
      refine (hall_p.and (hall_q.and hden_ne)).mono fun t ⟨hpt0, hqt0, hden⟩ => ?_
      let pt : Law n := fun i => p i + t * v i
      let qt : Law n := fun i => q i + s t * w i
      have hpt : pt ∈ stdSimplex ℝ (Fin n) := by
        refine ⟨hpt0, ?_⟩
        simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hvsum, mul_zero, add_zero]
      have hqt : qt ∈ stdSimplex ℝ (Fin n) := by
        refine ⟨hqt0, ?_⟩
        simp only [qt, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, hwsum, mul_zero, add_zero]
      have hovt : overlap pt qt = ε := by
        unfold overlap
        have hexp : ∑ i : Fin n, (p i + t * v i) * (q i + s t * w i) =
            (∑ i : Fin n, p i * q i) + t * (∑ i : Fin n, v i * q i) +
            s t * ((∑ i : Fin n, w i * p i) + t * ∑ i : Fin n, v i * w i) := by
          have : ∀ i : Fin n, (p i + t * v i) * (q i + s t * w i) =
              p i * q i + t * (v i * q i) + s t * (w i * p i) + s t * (t * (v i * w i)) := by
            intro i; ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        change ∑ i : Fin n, (p i + t * v i) * (q i + s t * w i) = ε
        rw [hexp, hvq, hwp]
        change overlap p q + t * (q j₁ - q j₂) + s t * ((p k₁ - p k₂) + t * dvw) = ε
        rw [hov]
        have hs_mul : s t * ((p k₁ - p k₂) + t * dvw) = -(t * (q j₁ - q j₂)) :=
          div_mul_cancel₀ _ hden
        linarith
      have hle : jointEntropy (pt, qt) ≤ jointEntropy (p, q) := hmax ⟨⟨hpt, hqt⟩, hovt⟩
      simpa [G, jointEntropy, pt, qt, hs0] using hle
    have hGderiv : HasDerivAt G
        ((∑ i : Fin n, (-log (p i) - 1) * v i) +
         (∑ i : Fin n, (-log (q i) - 1) * (-(q j₁ - q j₂) / (p k₁ - p k₂) * w i))) 0 := by
      unfold G entropy
      refine HasDerivAt.add ?_ ?_
      · refine HasDerivAt.fun_sum fun i _ => ?_
        have hlin : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := by
          simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
        have hne : p i + 0 * v i ≠ 0 := by simp [(hp_pos i).ne']
        have hcomp : HasDerivAt (fun t : ℝ => negMulLog (p i + t * v i))
            ((-log (p i + 0 * v i) - 1) * v i) 0 :=
          HasDerivAt.comp (0 : ℝ) (hasDerivAt_negMulLog hne) hlin
        rw [zero_mul, add_zero] at hcomp
        exact hcomp
      · refine HasDerivAt.fun_sum fun i _ => ?_
        have hlin : HasDerivAt (fun t : ℝ => q i + s t * w i)
            (-(q j₁ - q j₂) / (p k₁ - p k₂) * w i) 0 := by
          simpa using (hs_deriv.mul_const (w i)).const_add (q i)
        have hne : q i + s 0 * w i ≠ 0 := by simp [hs0, (hq_pos i).ne']
        have hcomp : HasDerivAt (fun t : ℝ => negMulLog (q i + s t * w i))
            ((-log (q i + s 0 * w i) - 1) * (-(q j₁ - q j₂) / (p k₁ - p k₂) * w i)) 0 :=
          HasDerivAt.comp (0 : ℝ) (hasDerivAt_negMulLog hne) hlin
        rw [hs0, zero_mul, add_zero] at hcomp
        exact hcomp
    have hzero := hloc.hasDerivAt_eq_zero hGderiv
    have h1 : ∑ i : Fin n, (-log (p i) - 1) * v i = -(log (p j₁) - log (p j₂)) := by
      simp [v, mul_sub]; ring
    have h2 : ∑ i : Fin n, (-log (q i) - 1) * (-(q j₁ - q j₂) / (p k₁ - p k₂) * w i) =
        (q j₁ - q j₂) / (p k₁ - p k₂) * (log (q k₁) - log (q k₂)) := by
      have : ∀ i : Fin n, (-log (q i) - 1) * (-(q j₁ - q j₂) / (p k₁ - p k₂) * w i) =
          (-(q j₁ - q j₂) / (p k₁ - p k₂)) * ((-log (q i) - 1) * w i) := fun i => by ring
      simp_rw [this, ← Finset.mul_sum]
      have hw1 : ∑ i : Fin n, (-log (q i) - 1) * w i = -(log (q k₁) - log (q k₂)) := by
        simp [w, mul_sub]; ring
      rw [hw1]; ring
    rw [h1, h2] at hzero
    dsimp [c, c']
    have hqne' : q j₁ - q j₂ ≠ 0 := sub_ne_zero.2 hqne
    field_simp at hzero ⊢
    linarith
  refine ⟨A, B, c, fun i => ⟨hp_pos i, hq_pos i⟩, hstat_p, ?_⟩
  intro i; rw [← hc_eq]; exact hstat_q i

/-! ### Part 5: Clause 3 (`0 < ε < 1/n`) -/

private lemma hasDerivAt_stationaryRoot (B c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (stationaryRoot B c) (x⁻¹ - c ^ 2 * exp (B - c * x)) x := by
  unfold stationaryRoot
  have h1 := hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun y : ℝ => B - c * y) (-c) x := by
    have := ((hasDerivAt_id x).const_mul c).const_sub B
    simpa [mul_one] using this
  have h3 := (h2.exp).const_mul c
  have h4 := h1.add h3
  have heq : x⁻¹ + c * (exp (B - c * x) * -c) = x⁻¹ - c ^ 2 * exp (B - c * x) := by ring
  rw [heq] at h4
  exact h4

private lemma stationaryRoot_card_le_three {B c A : ℝ} (hc : 0 < c)
    {S : Finset ℝ} (hS : ∀ x ∈ S, 0 < x ∧ stationaryRoot B c x = A) :
    S.card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ S.card := by omega
  let e := S.orderEmbOfFin rfl
  let x0 := e ⟨0, by omega⟩
  let x1 := e ⟨1, by omega⟩
  let x2 := e ⟨2, by omega⟩
  let x3 := e ⟨3, by omega⟩
  have hx01 : x0 < x1 := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hx12 : x1 < x2 := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hx23 : x2 < x3 := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hmem : ∀ k (hk : k < S.card), e ⟨k, hk⟩ ∈ S := fun k hk =>
    Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩
  have hx0pos : 0 < x0 := (hS x0 (hmem 0 (by omega))).1
  have hval0 : stationaryRoot B c x0 = A := (hS x0 (hmem 0 (by omega))).2
  have hval1 : stationaryRoot B c x1 = A := (hS x1 (hmem 1 (by omega))).2
  have hval2 : stationaryRoot B c x2 = A := (hS x2 (hmem 2 (by omega))).2
  have hval3 : stationaryRoot B c x3 = A := (hS x3 (hmem 3 (by omega))).2
  have hrolle : ∀ a b : ℝ, 0 < a → a < b → stationaryRoot B c a = stationaryRoot B c b →
      ∃ y ∈ Ioo a b, y * exp (B - c * y) = (c ^ 2)⁻¹ := by
    intro a b ha hab heq
    have hcont : ContinuousOn (stationaryRoot B c) (Icc a b) := fun y hy =>
      (hasDerivAt_stationaryRoot B c (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_zero hab hcont heq
      (fun y hy => hasDerivAt_stationaryRoot B c (lt_trans ha hy.1)) with ⟨y, hy, hy0⟩
    have hypos : 0 < y := lt_trans ha hy.1
    refine ⟨y, hy, ?_⟩
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp at hy0 ⊢
    linarith
  rcases hrolle x0 x1 hx0pos hx01 (hval0.trans hval1.symm) with ⟨y0, hy0, hy0eq⟩
  rcases hrolle x1 x2 (lt_trans hx0pos hx01) hx12 (hval1.trans hval2.symm) with ⟨y1, hy1, hy1eq⟩
  rcases hrolle x2 x3 (lt_trans (lt_trans hx0pos hx01) hx12) hx23 (hval2.trans hval3.symm)
    with ⟨y2, hy2, hy2eq⟩
  have hy01 : y0 < y1 := lt_trans hy0.2 hy1.1
  have hy12 : y1 < y2 := lt_trans hy1.2 hy2.1
  let h : ℝ → ℝ := fun y => y * exp (B - c * y)
  have hhderiv : ∀ y : ℝ, HasDerivAt h ((1 - c * y) * exp (B - c * y)) y := by
    intro y
    have h1 := hasDerivAt_id y
    have h2 : HasDerivAt (fun t : ℝ => B - c * t) (-c) y := by
      have := ((hasDerivAt_id y).const_mul c).const_sub B
      simpa [mul_one] using this
    have h3 := h1.mul h2.exp
    dsimp only [id] at h3
    have heq : 1 * exp (B - c * y) + y * (exp (B - c * y) * -c) =
        (1 - c * y) * exp (B - c * y) := by ring
    rw [heq] at h3
    exact h3
  have hhcont : Continuous h := by fun_prop
  rcases exists_hasDerivAt_eq_zero hy01 hhcont.continuousOn (hy0eq.trans hy1eq.symm)
    (fun y _ => hhderiv y) with ⟨z0, hz0, hz0eq⟩
  rcases exists_hasDerivAt_eq_zero hy12 hhcont.continuousOn (hy1eq.trans hy2eq.symm)
    (fun y _ => hhderiv y) with ⟨z1, hz1, hz1eq⟩
  have h10 : 1 - c * z0 = 0 := (mul_eq_zero.1 hz0eq).resolve_right (exp_pos _).ne'
  have h11 : 1 - c * z1 = 0 := (mul_eq_zero.1 hz1eq).resolve_right (exp_pos _).ne'
  have hz01 : z0 < z1 := lt_trans hz0.2 hz1.1
  nlinarith

private lemma stationaryCandidate_feasible {n : ℕ} {ε v : ℝ}
    (hv : v ∈ stationaryCandidates n ε) :
    ∃ pq ∈ feasible n ε, jointEntropy pq = v := by
  classical
  rcases hv with ⟨A, B, c, S, m, _hc, _hcard, hS, hmsum, hmx, hmexp, hmxexp, rfl⟩
  let idxType := Σ x : S, Fin (m x.1)
  have hcard_idx : Fintype.card idxType = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S m]
    exact hmsum
  let e : Fin n ≃ idxType := (Fintype.equivFinOfCardEq hcard_idx).symm
  let p : Law n := fun i => (e i).1.1
  let q : Law n := fun i => exp (B - c * p i)
  have hsum_fn : ∀ F : ℝ → ℝ, ∑ i : Fin n, F (p i) = ∑ x ∈ S, (m x : ℝ) * F x := by
    intro F
    rw [show (∑ i : Fin n, F (p i)) = ∑ t : idxType, F t.1.1 from
      Fintype.sum_equiv e _ _ fun _ => rfl]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Finset.sum_coe_sort S (fun x => (m x : ℝ) * F x)
  have hp_mem : p ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => (hS (e i).1.1 (e i).1.2).1.le, ?_⟩
    simpa using (hsum_fn id).trans hmx
  have hq_mem : q ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => (exp_pos _).le, ?_⟩
    simpa [q] using (hsum_fn (fun x => exp (B - c * x))).trans hmexp
  have hov : overlap p q = ε := by
    unfold overlap
    simpa [q] using (hsum_fn (fun x => x * exp (B - c * x))).trans hmxexp
  have hent : jointEntropy (p, q) = -A - B + 2 * c * ε := by
    have hlogp : ∀ i : Fin n, log (p i) = A - c * q i := by
      intro i
      have hroot := (hS (e i).1.1 (e i).1.2).2
      unfold stationaryRoot at hroot
      dsimp [p, q]; linarith
    have hlogq : ∀ i : Fin n, log (q i) = B - c * p i := fun i => log_exp _
    unfold jointEntropy entropy
    simp only [negMulLog]
    have hp_ent : ∑ i : Fin n, -p i * log (p i) = -A + c * ε := by
      have : ∀ i : Fin n, -p i * log (p i) = -A * p i + c * (p i * q i) := by
        intro i; rw [hlogp i]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hp_mem.2, show (∑ i : Fin n, p i * q i) = ε from hov]; ring
    have hq_ent : ∑ i : Fin n, -q i * log (q i) = -B + c * ε := by
      have : ∀ i : Fin n, -q i * log (q i) = -B * q i + c * (p i * q i) := by
        intro i; rw [hlogq i]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hq_mem.2, show (∑ i : Fin n, p i * q i) = ε from hov]; ring
    linarith
  exact ⟨(p, q), ⟨⟨hp_mem, hq_mem⟩, hov⟩, hent⟩

private lemma chebyshev_overlap {n : ℕ} {p q : Law n}
    (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    2 * ((n : ℝ) * overlap p q - 1) = ∑ i : Fin n, ∑ j : Fin n, (p i - p j) * (q i - q j) := by
  have hexp : ∀ i j : Fin n,
      (p i - p j) * (q i - q j) = p i * q i + p j * q j - p i * q j - p j * q i := by
    intro i j; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2, hq.2, mul_one, one_mul]
  unfold overlap; ring

private lemma feasible_nonempty_below {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hεu : ε < (n : ℝ)⁻¹) : (feasible n ε).Nonempty := by
  rcases clause2 n hn with ⟨S, _, ⟨⟨hS_mem, hSc_mem⟩, _⟩, _, _⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - (n : ℝ) * ε := by
    have : (n : ℝ) * ε < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hεu hnpos
    rw [mul_inv_cancel₀ hnpos.ne'] at this; linarith
  let t : ℝ := sqrt (1 - (n : ℝ) * ε)
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    have : 1 - (n : ℝ) * ε ≤ 1 := by nlinarith
    calc t ≤ sqrt 1 := sqrt_le_sqrt this
      _ = 1 := sqrt_one
  let p := uniformMix (uniformOn S) t
  let q := uniformMix (uniformOn Sᶜ) t
  have hu := uniform_mem_stdSimplex (n := n) (by omega)
  have hp_mem : p ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hu.1 i)) (mul_nonneg ht0 (hS_mem.1 i)), ?_⟩
    simp only [p, uniformMix, Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hS_mem.2]; ring
  have hq_mem : q ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hu.1 i)) (mul_nonneg ht0 (hSc_mem.1 i)), ?_⟩
    simp only [q, uniformMix, Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hSc_mem.2]; ring
  have hov : overlap p q = ε := by
    unfold overlap
    have hdisj : ∑ i : Fin n, uniformOn S i * uniformOn Sᶜ i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold uniformOn; by_cases hi : i ∈ S <;> simp [hi]
    have hterm : ∀ i : Fin n,
        p i * q i = (1 - t) ^ 2 * (uniform n i * uniform n i) +
          (1 - t) * t * (uniform n i * uniformOn Sᶜ i) +
          t * (1 - t) * (uniformOn S i * uniform n i) +
          t ^ 2 * (uniformOn S i * uniformOn Sᶜ i) := by
      intro i; dsimp [p, q, uniformMix]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdisj, mul_zero, add_zero]
    have h1u : ∑ i : Fin n, uniform n i * uniform n i = (n : ℝ)⁻¹ := by
      simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h2u : ∑ i : Fin n, uniform n i * uniformOn Sᶜ i = (n : ℝ)⁻¹ := by
      simp only [uniform, ← Finset.mul_sum, hSc_mem.2, mul_one]
    have h3u : ∑ i : Fin n, uniformOn S i * uniform n i = (n : ℝ)⁻¹ := by
      simp only [uniform, ← Finset.sum_mul, hS_mem.2, one_mul]
    rw [h1u, h2u, h3u]
    have ht2 : t ^ 2 = 1 - (n : ℝ) * ε := sq_sqrt h1.le
    have hcalc : (1 - t) ^ 2 * (n : ℝ)⁻¹ + (1 - t) * t * (n : ℝ)⁻¹ + t * (1 - t) * (n : ℝ)⁻¹ =
        (1 - t ^ 2) * (n : ℝ)⁻¹ := by ring
    rw [hcalc, ht2]; field_simp; ring
  exact ⟨(p, q), ⟨⟨hp_mem, hq_mem⟩, hov⟩⟩

private lemma clause3 :
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < (n : ℝ)⁻¹ →
      ∃ v, IsGreatest (stationaryCandidates n ε) v ∧
        ∃ pq ∈ feasible n ε, jointEntropy pq = v ∧ IsMaxOn jointEntropy (feasible n ε) pq := by
  classical
  intro n hn ε hε0 hεu
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hε1 : ε < 1 := lt_of_lt_of_le hεu (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
  have hne : (feasible n ε).Nonempty := feasible_nonempty_below hn hε0 hεu
  rcases (isCompact_feasible n ε).exists_isMaxOn hne continuous_jointEntropy.continuousOn
    with ⟨⟨p, q⟩, hfeas, hmax⟩
  rcases maximizer_stationary hn hε0 hε1 hεu.ne hfeas hmax
    with ⟨A, B, c, hpos, hstat_p, hstat_q⟩
  have hq_exp : ∀ i : Fin n, q i = exp (B - c * p i) := by
    intro i
    have hlog : log (q i) = B - c * p i := by linarith [hstat_q i]
    rw [← exp_log (hpos i).2, hlog]
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hprod_nonneg : ∀ i j : Fin n, 0 ≤ (p i - p j) * (q i - q j) := by
      intro i j; rw [hq_exp i, hq_exp j]
      by_cases hij : p i ≤ p j
      · have hexp : exp (B - c * p i) ≤ exp (B - c * p j) := exp_le_exp.2 (by nlinarith)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hexp : exp (B - c * p j) ≤ exp (B - c * p i) := exp_le_exp.2 (by nlinarith)
        exact mul_nonneg (by linarith) (by linarith)
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (p i - p j) * (q i - q j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hprod_nonneg i j
    have hcheb := chebyshev_overlap hfeas.1.1 hfeas.1.2
    rw [hfeas.2] at hcheb
    have : (n : ℝ) * ε < 1 := by
      calc (n : ℝ) * ε < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hεu hnpos
        _ = 1 := mul_inv_cancel₀ hnpos.ne'
    linarith
  let S : Finset ℝ := Finset.univ.image p
  let m : ℝ → ℕ := fun x => (Finset.univ.filter fun i : Fin n => p i = x).card
  have hS : ∀ x ∈ S, 0 < x ∧ stationaryRoot B c x = A := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    refine ⟨(hpos i).1, ?_⟩
    unfold stationaryRoot; rw [← hq_exp i]; exact hstat_p i
  have hScard : S.card ≤ 3 := stationaryRoot_card_le_three hc_pos hS
  have hfib : ∀ F : ℝ → ℝ, ∑ x ∈ S, (m x : ℝ) * F x = ∑ i : Fin n, F (p i) := by
    intro F
    have h1 : ∀ x ∈ S, (m x : ℝ) * F x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => p i = x), F (p i) := by
      intro x _
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => p i = x), F (p i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n => p i = x), F x :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i)) _
  have hmsum : ∑ x ∈ S, m x = n := by
    have h1 : ∑ x ∈ S, m x = ∑ x ∈ S, ∑ _i ∈ Finset.univ.filter (fun i : Fin n => p i = x), (1 : ℕ) := by
      refine Finset.sum_congr rfl fun x _ => by simp [m]
    rw [h1, Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i))]
    simp
  have hmx : ∑ x ∈ S, (m x : ℝ) * x = 1 := (hfib id).trans hfeas.1.1.2
  have hmexp : ∑ x ∈ S, (m x : ℝ) * exp (B - c * x) = 1 := by
    rw [hfib (fun x => exp (B - c * x))]
    simpa [← hq_exp] using hfeas.1.2.2
  have hmxexp : ∑ x ∈ S, (m x : ℝ) * (x * exp (B - c * x)) = ε := by
    rw [hfib (fun x => x * exp (B - c * x))]
    have hov_eq : ∑ i : Fin n, p i * q i = ε := hfeas.2
    simpa [← hq_exp] using hov_eq
  have hent : jointEntropy (p, q) = -A - B + 2 * c * ε := by
    unfold jointEntropy entropy
    simp only [negMulLog]
    have hp_ent : ∑ i : Fin n, -p i * log (p i) = -A + c * ε := by
      have : ∀ i : Fin n, -p i * log (p i) = -A * p i + c * (p i * q i) := by
        intro i; linear_combination -p i * hstat_p i
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hfeas.1.1.2, show (∑ i : Fin n, p i * q i) = ε from hfeas.2]; ring
    have hq_ent : ∑ i : Fin n, -q i * log (q i) = -B + c * ε := by
      have : ∀ i : Fin n, -q i * log (q i) = -B * q i + c * (p i * q i) := by
        intro i; linear_combination -q i * hstat_q i
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hfeas.1.2.2, show (∑ i : Fin n, p i * q i) = ε from hfeas.2]; ring
    linarith
  have hv_mem : jointEntropy (p, q) ∈ stationaryCandidates n ε :=
    ⟨A, B, c, S, m, hc_pos, hScard, hS, hmsum, hmx, hmexp, hmxexp, hent⟩
  refine ⟨jointEntropy (p, q), ⟨hv_mem, ?_⟩, (p, q), hfeas, rfl, hmax⟩
  intro w hw
  rcases stationaryCandidate_feasible hw with ⟨pq', hfeas', rfl⟩
  exact hmax hfeas'

/-! ### Part 6: Clause 5 (`1/n < ε < 1`) -/

private lemma heavyLaw_mem_feasible {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hεu : (n : ℝ)⁻¹ < ε) (hε1 : ε < 1) (i : Fin n) :
    (heavyLaw i ε, heavyLaw i ε) ∈ feasible n ε := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1mn : 0 < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
    linarith
  have hfrac0 : 0 < (ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹) := div_pos (by linarith) h1mn
  have hfrac1 : (ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹) < 1 := (div_lt_one h1mn).2 (by linarith)
  set t := heavyWeight n ε
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    calc t ≤ sqrt 1 := sqrt_le_sqrt hfrac1.le
      _ = 1 := sqrt_one
  have hu := uniform_mem_stdSimplex (n := n) (by omega)
  have ha := atom_mem_stdSimplex i
  have hp_mem : heavyLaw i ε ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => add_nonneg (mul_nonneg (by linarith) (hu.1 j)) (mul_nonneg ht0 (ha.1 j)), ?_⟩
    simp only [heavyLaw, uniformMix, Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, ha.2]; ring
  have hov : overlap (heavyLaw i ε) (heavyLaw i ε) = ε := by
    show ∑ j : Fin n, ((1 - t) * uniform n j + t * atom i j) * ((1 - t) * uniform n j + t * atom i j) = ε
    have hterm : ∀ j : Fin n,
        ((1 - t) * uniform n j + t * atom i j) * ((1 - t) * uniform n j + t * atom i j) =
        (1 - t) ^ 2 * (uniform n j * uniform n j) +
        2 * (1 - t) * t * (uniform n j * atom i j) +
        t ^ 2 * (atom i j * atom i j) := by intro j; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1u : ∑ j : Fin n, uniform n j * uniform n j = (n : ℝ)⁻¹ := by
      simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h2u : ∑ j : Fin n, uniform n j * atom i j = (n : ℝ)⁻¹ := by
      simp only [uniform, ← Finset.mul_sum, ha.2, mul_one]
    have h3u : ∑ j : Fin n, atom i j * atom i j = 1 := by
      unfold atom; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1u, h2u, h3u]
    have ht2 : t ^ 2 = (ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹) := sq_sqrt hfrac0.le
    have hcalc : (1 - t) ^ 2 * (n : ℝ)⁻¹ + 2 * (1 - t) * t * (n : ℝ)⁻¹ + t ^ 2 * 1 =
        (n : ℝ)⁻¹ + t ^ 2 * (1 - (n : ℝ)⁻¹) := by ring
    rw [hcalc, ht2, div_mul_cancel₀ _ h1mn.ne']
    ring
  exact ⟨⟨hp_mem, hp_mem⟩, hov⟩

private lemma stationaryRoot_card_le_two_neg {B c A : ℝ} (hc : c < 0)
    {S : Finset ℝ} (hS : ∀ x ∈ S, 0 < x ∧ stationaryRoot B c x = A) :
    S.card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ S.card := by omega
  let e := S.orderEmbOfFin rfl
  let x0 := e ⟨0, by omega⟩
  let x1 := e ⟨1, by omega⟩
  let x2 := e ⟨2, by omega⟩
  have hx01 : x0 < x1 := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hx12 : x1 < x2 := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hmem : ∀ k (hk : k < S.card), e ⟨k, hk⟩ ∈ S := fun k hk =>
    Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩
  have hx0pos : 0 < x0 := (hS x0 (hmem 0 (by omega))).1
  have hval0 : stationaryRoot B c x0 = A := (hS x0 (hmem 0 (by omega))).2
  have hval1 : stationaryRoot B c x1 = A := (hS x1 (hmem 1 (by omega))).2
  have hval2 : stationaryRoot B c x2 = A := (hS x2 (hmem 2 (by omega))).2
  have hrolle : ∀ a b : ℝ, 0 < a → a < b → stationaryRoot B c a = stationaryRoot B c b →
      ∃ y ∈ Ioo a b, y⁻¹ = c ^ 2 * exp (B - c * y) := by
    intro a b ha hab heq
    have hcont : ContinuousOn (stationaryRoot B c) (Icc a b) := fun y hy =>
      (hasDerivAt_stationaryRoot B c (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_zero hab hcont heq
      (fun y hy => hasDerivAt_stationaryRoot B c (lt_trans ha hy.1)) with ⟨y, hy, hy0⟩
    exact ⟨y, hy, by linarith⟩
  rcases hrolle x0 x1 hx0pos hx01 (hval0.trans hval1.symm) with ⟨y0, hy0, hy0eq⟩
  rcases hrolle x1 x2 (lt_trans hx0pos hx01) hx12 (hval1.trans hval2.symm) with ⟨y1, hy1, hy1eq⟩
  have hy0pos : 0 < y0 := lt_trans hx0pos hy0.1
  have hy01 : y0 < y1 := lt_trans hy0.2 hy1.1
  have hinv_lt : y1⁻¹ < y0⁻¹ := inv_strictAnti₀ hy0pos hy01
  have hexp_lt : exp (B - c * y0) < exp (B - c * y1) := exp_lt_exp.2 (by nlinarith)
  have hc2pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc.ne
  nlinarith

/-- Step 5A: For fixed `1 ≤ k < n`, `h(u) + h(v) ≤ 2 h(√(uv))` where `h(x)` is the 2-level entropy
    with mass `k/n + x` split equally on `k` symbols and `1 - k/n - x` on `n - k` symbols. -/
private lemma twoLevel_sym_le {n k : ℝ} (hk : 0 < k) (hkn : k < n) {u v : ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (hu1 : u < 1 - k / n) (hv1 : v < 1 - k / n) :
    let h : ℝ → ℝ := fun x =>
      k * negMulLog ((k / n + x) / k) + (n - k) * negMulLog ((1 - k / n - x) / (n - k))
    h u + h v ≤ 2 * h (sqrt (u * v)) := by
  intro h
  have hn0 : 0 < n := lt_trans hk hkn
  have hnk : 0 < n - k := by linarith
  let L : ℝ := 1 - k / n
  have hLpos : 0 < L := by
    dsimp [L]; rw [sub_pos, div_lt_one hn0]; exact hkn
  let φ : ℝ → ℝ := fun s => h (exp s)
  let φ' : ℝ → ℝ := fun s =>
    -exp s * log (((k / n + exp s) / k) / ((1 - k / n - exp s) / (n - k)))
  have hφ_deriv : ∀ s : ℝ, exp s < L → HasDerivAt φ (φ' s) s := by
    intro s hs
    have hexp0 : 0 < exp s := exp_pos s
    have hP0 : 0 < k / n + exp s := by positivity
    have hQ0 : 0 < 1 - k / n - exp s := by dsimp [L] at hs; linarith
    have ha0 : 0 < (k / n + exp s) / k := div_pos hP0 hk
    have hb0 : 0 < (1 - k / n - exp s) / (n - k) := div_pos hQ0 hnk
    have hd1 : HasDerivAt (fun t : ℝ => (k / n + exp t) / k) (exp s / k) s := by
      have := ((hasDerivAt_exp s).const_add (k / n)).div_const k
      exact this
    have hd2 : HasDerivAt (fun t : ℝ => (1 - k / n - exp t) / (n - k)) (-exp s / (n - k)) s := by
      have := ((hasDerivAt_exp s).const_sub (1 - k / n)).div_const (n - k)
      exact this
    have hc1 := (HasDerivAt.comp s (hasDerivAt_negMulLog ha0.ne') hd1).const_mul k
    have hc2 := (HasDerivAt.comp s (hasDerivAt_negMulLog hb0.ne') hd2).const_mul (n - k)
    have hsum := hc1.add hc2
    have hval :
        k * ((-log ((k / n + exp s) / k) - 1) * (exp s / k)) +
        (n - k) * ((-log ((1 - k / n - exp s) / (n - k)) - 1) * (-exp s / (n - k))) = φ' s := by
      dsimp [φ']
      rw [log_div ha0.ne' hb0.ne']
      field_simp; ring
    rw [hval] at hsum
    exact hsum
  have hφ'_anti : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → exp s₂ < L → φ' s₂ ≤ φ' s₁ := by
    intro s₁ s₂ h12 h2L
    have he1 : 0 < exp s₁ := exp_pos s₁
    have he2 : 0 < exp s₂ := exp_pos s₂
    have he12 : exp s₁ ≤ exp s₂ := exp_le_exp.2 h12
    have h1L : exp s₁ < L := lt_of_le_of_lt he12 h2L
    have hQ1 : 0 < 1 - k / n - exp s₁ := by dsimp [L] at h1L; linarith
    have hQ2 : 0 < 1 - k / n - exp s₂ := by dsimp [L] at h2L; linarith
    have hnum_le : (k / n + exp s₁) / k ≤ (k / n + exp s₂) / k :=
      div_le_div_of_nonneg_right (by linarith) hk.le
    have hden_le : (1 - k / n - exp s₂) / (n - k) ≤ (1 - k / n - exp s₁) / (n - k) :=
      div_le_div_of_nonneg_right (by linarith) hnk.le
    have hratio1_gt : 1 < ((k / n + exp s₁) / k) / ((1 - k / n - exp s₁) / (n - k)) := by
      rw [one_lt_div (div_pos hQ1 hnk)]
      have h1 : (1 - k / n - exp s₁) / (n - k) = 1 / n - exp s₁ / (n - k) := by field_simp
      have h2 : (k / n + exp s₁) / k = 1 / n + exp s₁ / k := by field_simp
      rw [h1, h2]
      have : 0 < exp s₁ / k := div_pos he1 hk
      have : 0 < exp s₁ / (n - k) := div_pos he1 hnk
      linarith
    have hratio_le :
        ((k / n + exp s₁) / k) / ((1 - k / n - exp s₁) / (n - k)) ≤
        ((k / n + exp s₂) / k) / ((1 - k / n - exp s₂) / (n - k)) :=
      div_le_div₀ (by positivity) hnum_le (div_pos hQ2 hnk) hden_le
    have hlog1 : 0 ≤ log (((k / n + exp s₁) / k) / ((1 - k / n - exp s₁) / (n - k))) :=
      log_nonneg hratio1_gt.le
    have hlog_le :
        log (((k / n + exp s₁) / k) / ((1 - k / n - exp s₁) / (n - k))) ≤
        log (((k / n + exp s₂) / k) / ((1 - k / n - exp s₂) / (n - k))) :=
      log_le_log (by linarith) hratio_le
    dsimp [φ']
    nlinarith
  -- Midpoint concavity of φ on {s | exp s < L} via MVT!
  have hmid : ∀ a b : ℝ, a < b → exp b < L → φ a + φ b ≤ 2 * φ ((a + b) / 2) := by
    intro a b hab hbL
    set m := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hcont1 : ContinuousOn φ (Icc a m) := fun s hs =>
      (hφ_deriv s (lt_of_le_of_lt (exp_le_exp.2 (hs.2.trans hmb.le)) hbL)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn φ (Icc m b) := fun s hs =>
      (hφ_deriv s (lt_of_le_of_lt (exp_le_exp.2 hs.2) hbL)).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope φ φ' ham hcont1
      (fun s hs => hφ_deriv s (lt_of_lt_of_le (exp_lt_exp.2 (hs.2.trans hmb)) hbL.le))
      with ⟨ξ₁, hξ₁, hslope1⟩
    rcases exists_hasDerivAt_eq_slope φ φ' hmb hcont2
      (fun s hs => hφ_deriv s (lt_of_lt_of_le (exp_lt_exp.2 hs.2) hbL.le))
      with ⟨ξ₂, hξ₂, hslope2⟩
    have hξ12 : ξ₁ ≤ ξ₂ := (hξ₁.2.trans hξ₂.1).le
    have hξ2L : exp ξ₂ < L := lt_trans (exp_lt_exp.2 hξ₂.2) hbL
    have hanti := hφ'_anti ξ₁ ξ₂ hξ12 hξ2L
    have hdm : m - a = b - m := by dsimp [m]; ring
    have hdm_pos : 0 < m - a := by linarith
    rw [hslope1, hslope2, ← hdm, div_le_div_iff_of_pos_right hdm_pos] at hanti
    linarith
  have hsq_exp : exp ((log u + log v) / 2) = sqrt (u * v) := by
    rw [← log_mul hu0.ne' hv0.ne', ← Real.log_sqrt (mul_pos hu0 hv0).le, exp_log (sqrt_pos.2 (mul_pos hu0 hv0))]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hlog : log u < log v := log_lt_log hu0 huv
    have h1 := hmid (log u) (log v) hlog (by rwa [exp_log hv0])
    simpa [φ, exp_log hu0, exp_log hv0, hsq_exp] using h1
  · rw [sqrt_mul_self hu0.le]; linarith
  · have hlog : log v < log u := log_lt_log hv0 hvu
    have h1 := hmid (log v) (log u) hlog (by rwa [exp_log hu0])
    have hcomm : (log v + log u) / 2 = (log u + log v) / 2 := by ring
    dsimp only [φ] at h1
    rw [hcomm, hsq_exp, exp_log hu0, exp_log hv0] at h1
    linarith

/-- Elementary inequality: `2(t - 1) ≤ (t + 1) log t` for `1 ≤ t`. -/
private lemma two_sub_le_add_mul_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) - (t + 1) * log t ≤ 0 := by
  let g : ℝ → ℝ := fun x => 2 * (x - 1) - (x + 1) * log x
  let g' : ℝ → ℝ := fun x => 1 - x⁻¹ - log x
  have hg'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g' ((1 - x) / x ^ 2) x := by
    intro x hxpos
    have h1 : HasDerivAt (fun y : ℝ => 1 - y⁻¹) (x ^ 2)⁻¹ x := by
      have := (hasDerivAt_inv hxpos.ne').const_sub 1
      simpa using this
    have h2 := hasDerivAt_log hxpos.ne'
    have h3 := h1.sub h2
    have heq : (x ^ 2)⁻¹ - x⁻¹ = (1 - x) / x ^ 2 := by field_simp
    rw [heq] at h3
    exact h3
  have hg'_anti : AntitoneOn g' (Set.Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hg'_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg'_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg'_deriv x (lt_trans zero_lt_one hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.1 hx]) (sq_nonneg x)
  have hg'_nonpos : ∀ x ∈ Set.Ici (1 : ℝ), g' x ≤ 0 := by
    intro x hx
    have h1 := hg'_anti (Set.mem_Ici.2 (le_rfl : (1 : ℝ) ≤ 1)) hx hx
    simpa [g'] using h1
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := by
    intro x hxpos
    have h1 : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
      have := ((hasDerivAt_id x).sub_const 1).const_mul 2
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => (y + 1) * log y) (1 * log x + (x + 1) * x⁻¹) x :=
      ((hasDerivAt_id x).add_const 1).mul (hasDerivAt_log hxpos.ne')
    have h3 := h1.sub h2
    have heq : 2 - (1 * log x + (x + 1) * x⁻¹) = g' x := by dsimp [g']; field_simp; ring
    rw [heq] at h3
    exact h3
  have hg_anti : AntitoneOn g (Set.Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hg_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg_deriv x (lt_trans zero_lt_one hx)).deriv]
      exact hg'_nonpos x (Set.mem_Ioi.1 hx).le
  have hle := hg_anti (Set.mem_Ici.2 (le_rfl : (1 : ℝ) ≤ 1)) ht ht
  simpa [g] using hle

/-- Step 5B: Symmetric 2-level entropy `F(x)` is antitone in the heavy-block size `x ∈ [1, k]`. -/
private lemma twoLevel_sym_antitone {n k ε : ℝ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    (hεu : n⁻¹ < ε)
    (hb_pos : k / (n * (n - k)) * (ε - n⁻¹) < (n⁻¹) ^ 2) :
    let d := ε - n⁻¹
    let a : ℝ → ℝ := fun x => n⁻¹ + sqrt ((n - x) / (n * x) * d)
    let b : ℝ → ℝ := fun x => n⁻¹ - sqrt (x / (n * (n - x)) * d)
    let F : ℝ → ℝ := fun x => x * negMulLog (a x) + (n - x) * negMulLog (b x)
    F k ≤ F 1 := by
  intro d a b F
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hpos_ab : ∀ x ∈ Icc (1 : ℝ) k, 0 < b x ∧ b x < a x := by
    intro x ⟨hx1, hxk⟩
    have hx0 : 0 < x := by linarith
    have hnx0 : 0 < n - x := by linarith
    have hnk0 : 0 < n - k := by linarith
    have hratio : x / (n - x) ≤ k / (n - k) := by
      rw [div_le_div_iff₀ hnx0 hnk0]; nlinarith
    have hrad_le : x / (n * (n - x)) * d ≤ k / (n * (n - k)) * d := by
      have h1 : x / (n * (n - x)) = (x / (n - x)) / n := by field_simp
      have h2 : k / (n * (n - k)) = (k / (n - k)) / n := by field_simp
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hratio hn0.le) hd0.le
    have hrad_lt : x / (n * (n - x)) * d < (n⁻¹) ^ 2 := lt_of_le_of_lt hrad_le hb_pos
    have hsqrt_lt : sqrt (x / (n * (n - x)) * d) < n⁻¹ := by
      have h1 := sqrt_lt_sqrt (by positivity) hrad_lt
      rwa [sqrt_sq (inv_pos.2 hn0).le] at h1
    have hsqrt_pos : 0 < sqrt ((n - x) / (n * x) * d) := sqrt_pos.2 (by positivity)
    have hsqrt_pos2 : 0 < sqrt (x / (n * (n - x)) * d) := sqrt_pos.2 (by positivity)
    constructor <;> dsimp [a, b] <;> linarith
  have hF_deriv : ∀ x ∈ Icc (1 : ℝ) k,
      HasDerivAt F ((a x - b x) - (a x + b x) / 2 * log (a x / b x)) x := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have hxk : x ≤ k := hx.2
    have hx0 : 0 < x := by linarith
    have hnx0 : 0 < n - x := by linarith
    have ⟨hb0, hba⟩ := hpos_ab x hx
    have ha0 : 0 < a x := lt_trans hb0 hba
    -- Derivatives of a and b
    have hradA_pos : 0 < (n - x) / (n * x) * d := by positivity
    have hradB_pos : 0 < x / (n * (n - x)) * d := by positivity
    have hA_diff : HasDerivAt (fun y : ℝ => (n - y) / (n * y) * d) (-d / x ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => n - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub n
      have h2 : HasDerivAt (fun y : ℝ => n * y) n x := by
        simpa using (hasDerivAt_id x).const_mul n
      have h3 := (h1.div h2 (mul_pos hn0 hx0).ne').mul_const d
      have heq : ((-1) * (n * x) - (n - x) * n) / (n * x) ^ 2 * d = -d / x ^ 2 := by
        field_simp; ring
      rw [heq] at h3
      exact h3
    have hB_diff : HasDerivAt (fun y : ℝ => y / (n * (n - y)) * d) (d / (n - x) ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ => n * (n - y)) (-n) x := by
        have := ((hasDerivAt_id x).const_sub n).const_mul n
        simpa using this
      have h3 := (h1.div h2 (mul_pos hn0 hnx0).ne').mul_const d
      have heq : (1 * (n * (n - x)) - x * (-n)) / (n * (n - x)) ^ 2 * d = d / (n - x) ^ 2 := by
        field_simp; ring
      rw [heq] at h3
      exact h3
    have ha_deriv : HasDerivAt a (-(a x - b x) / (2 * x)) x := by
      have hs := (hA_diff.sqrt hradA_pos.ne').const_add n⁻¹
      have heq : -d / x ^ 2 / (2 * sqrt ((n - x) / (n * x) * d)) = -(a x - b x) / (2 * x) := by
        dsimp only [a, b]
        set sA := sqrt ((n - x) / (n * x) * d)
        set sB := sqrt (x / (n * (n - x)) * d)
        have hs1 : sA ≠ 0 := (sqrt_pos.2 hradA_pos).ne'
        have hprod : sA * sB = d / n := by
          dsimp only [sA, sB]
          rw [← sqrt_mul hradA_pos.le]
          have hsimp : (n - x) / (n * x) * d * (x / (n * (n - x)) * d) = (d / n) ^ 2 := by
            field_simp
          rw [hsimp, sqrt_sq (div_pos hd0 hn0).le]
        have hsq1 : sA ^ 2 = (n - x) / (n * x) * d := sq_sqrt hradA_pos.le
        have hsum_sq : x * (sA * (sA + sB)) = d := by
          have h1 : x * (sA * (sA + sB)) = x * (sA ^ 2 + sA * sB) := by ring
          rw [h1, hsq1, hprod]; field_simp; ring
        have htarget : -d / x ^ 2 / (2 * sA) = -(sA + sB) / (2 * x) := by
          field_simp
          rw [← hsum_sq]; ring
        simpa [sub_sub] using htarget
      rw [heq] at hs
      exact hs
    have hb_deriv : HasDerivAt b (-(a x - b x) / (2 * (n - x))) x := by
      have hs := (hB_diff.sqrt hradB_pos.ne').const_sub n⁻¹
      have heq : -(d / (n - x) ^ 2 / (2 * sqrt (x / (n * (n - x)) * d))) =
          -(a x - b x) / (2 * (n - x)) := by
        dsimp only [a, b]
        set sA := sqrt ((n - x) / (n * x) * d)
        set sB := sqrt (x / (n * (n - x)) * d)
        have hs2 : sB ≠ 0 := (sqrt_pos.2 hradB_pos).ne'
        have hprod : sA * sB = d / n := by
          dsimp only [sA, sB]
          rw [← sqrt_mul hradA_pos.le]
          have hsimp : (n - x) / (n * x) * d * (x / (n * (n - x)) * d) = (d / n) ^ 2 := by
            field_simp
          rw [hsimp, sqrt_sq (div_pos hd0 hn0).le]
        have hsq2 : sB ^ 2 = x / (n * (n - x)) * d := sq_sqrt hradB_pos.le
        have hsum_sq : (n - x) * (sB * (sA + sB)) = d := by
          have h1 : (n - x) * (sB * (sA + sB)) = (n - x) * (sA * sB + sB ^ 2) := by ring
          rw [h1, hprod, hsq2]; field_simp; ring
        have htarget : -(d / (n - x) ^ 2 / (2 * sB)) = -(sA + sB) / (2 * (n - x)) := by
          field_simp
          rw [← hsum_sq]; ring
        simpa [sub_sub] using htarget
      rw [heq] at hs
      exact hs
    have hna : HasDerivAt (fun y => negMulLog (a y))
        ((-log (a x) - 1) * (-(a x - b x) / (2 * x))) x :=
      HasDerivAt.comp x (hasDerivAt_negMulLog ha0.ne') ha_deriv
    have hnb : HasDerivAt (fun y => negMulLog (b y))
        ((-log (b x) - 1) * (-(a x - b x) / (2 * (n - x)))) x :=
      HasDerivAt.comp x (hasDerivAt_negMulLog hb0.ne') hb_deriv
    have ht1 := (hasDerivAt_id x).mul hna
    have ht2 := ((hasDerivAt_id x).const_sub n).mul hnb
    have hsum := ht1.add ht2
    dsimp only [id] at hsum
    have hval :
        1 * negMulLog (a x) + x * ((-log (a x) - 1) * (-(a x - b x) / (2 * x))) +
        ((-1) * negMulLog (b x) + (n - x) * ((-log (b x) - 1) * (-(a x - b x) / (2 * (n - x))))) =
        (a x - b x) - (a x + b x) / 2 * log (a x / b x) := by
      simp only [negMulLog]
      rw [log_div ha0.ne' hb0.ne']
      field_simp; ring
    rw [hval] at hsum
    exact hsum
  have hF_anti : AntitoneOn F (Icc 1 k) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 k) ?_ ?_ ?_
    · exact fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hmem : x ∈ Icc (1 : ℝ) k := interior_subset hx
      rw [(hF_deriv x hmem).deriv]
      have ⟨hb0, hba⟩ := hpos_ab x hmem
      have ht1 : 1 ≤ a x / b x := (one_le_div hb0).2 hba.le
      have hineq := two_sub_le_add_mul_log ht1
      have hscale : (a x - b x) - (a x + b x) / 2 * log (a x / b x) =
          (b x / 2) * (2 * (a x / b x - 1) - (a x / b x + 1) * log (a x / b x)) := by
        field_simp
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hineq
  exact hF_anti ⟨le_rfl, hk1⟩ ⟨hk1, le_rfl⟩ hk1

private lemma clause5_hb_cond {n k ε u v : ℝ} (hn0 : 0 < n) (_hk0 : 0 < k) (hnk0 : 0 < n - k)
    (hu1 : u < 1 - k / n) (hv1 : v < 1 - k / n) (hu0 : 0 < u) (_hv0 : 0 < v)
    (huv : u * v = k * (n - k) / n * (ε - n⁻¹)) :
    k / (n * (n - k)) * (ε - n⁻¹) < (n⁻¹) ^ 2 := by
  have h1 : u * v < (1 - k / n) ^ 2 := by nlinarith
  have h2 : 1 - k / n = (n - k) / n := by field_simp
  rw [huv, h2] at h1
  have hfactor : 0 < (n - k) / n := div_pos hnk0 hn0
  have h3 : k * (ε - n⁻¹) * ((n - k) / n) < ((n - k) / n) * ((n - k) / n) := by
    have heq : k * (n - k) / n * (ε - n⁻¹) = k * (ε - n⁻¹) * ((n - k) / n) := by ring
    linarith [sq ((n - k) / n)]
  have h4 : k * (ε - n⁻¹) < (n - k) / n := lt_of_mul_lt_mul_right h3 hfactor.le
  have h5 : k * (ε - n⁻¹) / (n * (n - k)) < ((n - k) / n) / (n * (n - k)) :=
    div_lt_div_of_pos_right h4 (mul_pos hn0 hnk0)
  have hL : k * (ε - n⁻¹) / (n * (n - k)) = k / (n * (n - k)) * (ε - n⁻¹) := by ring
  have hR : ((n - k) / n) / (n * (n - k)) = (n⁻¹) ^ 2 := by field_simp
  linarith

private lemma clause5_Fk_eq {n k ε u v : ℝ} (hn0 : 0 < n) (hk0 : 0 < k) (hnk0 : 0 < n - k)
    (hεu : n⁻¹ < ε) (huv : u * v = k * (n - k) / n * (ε - n⁻¹)) :
    k * negMulLog ((k / n + sqrt (u * v)) / k) +
      (n - k) * negMulLog ((1 - k / n - sqrt (u * v)) / (n - k)) =
    k * negMulLog (n⁻¹ + sqrt ((n - k) / (n * k) * (ε - n⁻¹))) +
      (n - k) * negMulLog (n⁻¹ - sqrt (k / (n * (n - k)) * (ε - n⁻¹))) := by
  have hd0 : 0 < ε - n⁻¹ := by linarith
  have huv_nonneg : 0 ≤ u * v := by rw [huv]; positivity
  have h1 : (k / n + sqrt (u * v)) / k = n⁻¹ + sqrt ((n - k) / (n * k) * (ε - n⁻¹)) := by
    have hdiv : sqrt (u * v) / k = sqrt ((n - k) / (n * k) * (ε - n⁻¹)) := by
      have hsq : sqrt (u * v / k ^ 2) = sqrt (u * v) / k := by
        rw [sqrt_div huv_nonneg, sqrt_sq hk0.le]
      rw [← hsq]; congr 1; rw [huv]; field_simp
    have hkn : (k / n) / k = n⁻¹ := by field_simp
    rw [add_div, hkn, hdiv]
  have h2 : (1 - k / n - sqrt (u * v)) / (n - k) =
      n⁻¹ - sqrt (k / (n * (n - k)) * (ε - n⁻¹)) := by
    have hdiv : sqrt (u * v) / (n - k) = sqrt (k / (n * (n - k)) * (ε - n⁻¹)) := by
      have hsq : sqrt (u * v / (n - k) ^ 2) = sqrt (u * v) / (n - k) := by
        rw [sqrt_div huv_nonneg, sqrt_sq hnk0.le]
      rw [← hsq]; congr 1; rw [huv]; field_simp
    have h3 : (1 - k / n) / (n - k) = n⁻¹ := by field_simp
    rw [sub_div, h3, hdiv]
  rw [h1, h2]

private lemma heavyLaw_entropy_eq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hεu : (n : ℝ)⁻¹ < ε) (i₀ : Fin n) :
    1 * negMulLog ((n : ℝ)⁻¹ + sqrt (((n : ℝ) - 1) / ((n : ℝ) * 1) * (ε - (n : ℝ)⁻¹))) +
      ((n : ℝ) - 1) * negMulLog ((n : ℝ)⁻¹ - sqrt (1 / ((n : ℝ) * ((n : ℝ) - 1)) * (ε - (n : ℝ)⁻¹))) =
    entropy (heavyLaw i₀ ε) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1mn : 0 < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
    linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hd0 : 0 < ε - (n : ℝ)⁻¹ := by linarith
  have hfrac_nonneg : 0 ≤ (ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹) := div_nonneg hd0.le h1mn.le
  have ha1 : (n : ℝ)⁻¹ + sqrt (((n : ℝ) - 1) / ((n : ℝ) * 1) * (ε - (n : ℝ)⁻¹)) =
      heavyLaw i₀ ε i₀ := by
    unfold heavyLaw uniformMix heavyWeight uniform atom
    simp only [Pi.single_eq_same, mul_one]
    have h1 : (1 - sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹))) * (n : ℝ)⁻¹ +
        sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) =
        (n : ℝ)⁻¹ + sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) * (1 - (n : ℝ)⁻¹) := by ring
    rw [h1]
    congr 1
    have hmul : sqrt (((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) * (1 - (n : ℝ)⁻¹) ^ 2) =
        sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) * (1 - (n : ℝ)⁻¹) := by
      rw [sqrt_mul hfrac_nonneg, sqrt_sq h1mn.le]
    rw [← hmul]
    congr 1; field_simp
  have hb1 : ∀ j : Fin n, j ≠ i₀ →
      (n : ℝ)⁻¹ - sqrt (1 / ((n : ℝ) * ((n : ℝ) - 1)) * (ε - (n : ℝ)⁻¹)) =
      heavyLaw i₀ ε j := by
    intro j hj
    unfold heavyLaw uniformMix heavyWeight uniform atom
    simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero]
    have h1 : (1 - sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹))) * (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ - sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) / (n : ℝ) := by ring
    rw [h1]
    congr 1
    have hdiv : sqrt (((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) / (n : ℝ) ^ 2) =
        sqrt ((ε - (n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) / (n : ℝ) := by
      rw [sqrt_div hfrac_nonneg, sqrt_sq hnpos.le]
    rw [← hdiv]
    congr 1; field_simp
  unfold entropy
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : ∑ j ∈ Finset.univ.erase i₀, negMulLog (heavyLaw i₀ ε j) =
      ((n : ℝ) - 1) * negMulLog ((n : ℝ)⁻¹ - sqrt (1 / ((n : ℝ) * ((n : ℝ) - 1)) * (ε - (n : ℝ)⁻¹))) := by
    have hconst : ∀ j ∈ Finset.univ.erase i₀,
        negMulLog (heavyLaw i₀ ε j) =
        negMulLog ((n : ℝ)⁻¹ - sqrt (1 / ((n : ℝ) * ((n : ℝ) - 1)) * (ε - (n : ℝ)⁻¹))) := fun j hj => by
      rw [hb1 j (Finset.mem_erase.1 hj).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hrest, ha1, one_mul]

private lemma clause5 :
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, (n : ℝ)⁻¹ < ε → ε < 1 → ∀ i : Fin n,
      (heavyLaw i ε, heavyLaw i ε) ∈ feasible n ε ∧
      IsMaxOn jointEntropy (feasible n ε) (heavyLaw i ε, heavyLaw i ε) := by
  classical
  intro n hn ε hεu hε1 i₀
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hε0 : 0 < ε := lt_trans (inv_pos.2 hnpos) hεu
  have hheavy_feas := heavyLaw_mem_feasible hn hεu hε1 i₀
  refine ⟨hheavy_feas, ?_⟩
  -- Existence of a global maximizer (p, q) on compact nonempty feasible n ε
  rcases (isCompact_feasible n ε).exists_isMaxOn ⟨_, hheavy_feas⟩ continuous_jointEntropy.continuousOn
    with ⟨⟨p, q⟩, hfeas, hmax⟩
  -- Show jointEntropy (p, q) ≤ jointEntropy (heavyLaw i₀ ε, heavyLaw i₀ ε), which gives IsMaxOn
  suffices hgoal : jointEntropy (p, q) ≤ jointEntropy (heavyLaw i₀ ε, heavyLaw i₀ ε) by
    intro rs hrs
    exact (hmax hrs).trans hgoal
  rcases maximizer_stationary hn hε0 hε1 hεu.ne' hfeas hmax
    with ⟨A, B, c, hpos, hstat_p, hstat_q⟩
  have hq_exp : ∀ i : Fin n, q i = exp (B - c * p i) := by
    intro i
    have hlog : log (q i) = B - c * p i := by linarith [hstat_q i]
    rw [← exp_log (hpos i).2, hlog]
  -- Show c < 0 (since 0 ≤ c gives overlap ≤ 1/n via Chebyshev)
  have hc_neg : c < 0 := by
    by_contra hge; push Not at hge
    have hprod_nonpos : ∀ i j : Fin n, (p i - p j) * (q i - q j) ≤ 0 := by
      intro i j; rw [hq_exp i, hq_exp j]
      by_cases hij : p i ≤ p j
      · have hexp : exp (B - c * p j) ≤ exp (B - c * p i) := exp_le_exp.2 (by nlinarith)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have hexp : exp (B - c * p i) ≤ exp (B - c * p j) := exp_le_exp.2 (by nlinarith)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hsum_nonpos : ∑ i : Fin n, ∑ j : Fin n, (p i - p j) * (q i - q j) ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hprod_nonpos i j
    have hcheb := chebyshev_overlap hfeas.1.1 hfeas.1.2
    rw [hfeas.2] at hcheb
    have : 1 < (n : ℝ) * ε := by
      calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hnpos.ne').symm
        _ < (n : ℝ) * ε := mul_lt_mul_of_pos_left hεu hnpos
    linarith
  -- Image S of p has cardinality ≤ 2, and cannot have cardinality ≤ 1 (else p is constant)
  let S : Finset ℝ := Finset.univ.image p
  have hS : ∀ x ∈ S, 0 < x ∧ stationaryRoot B c x = A := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    refine ⟨(hpos i).1, ?_⟩
    unfold stationaryRoot; rw [← hq_exp i]; exact hstat_p i
  have hScard_le : S.card ≤ 2 := stationaryRoot_card_le_two_neg hc_neg hS
  have hScard_gt1 : 1 < S.card := by
    by_contra hle
    have hconst : ∀ i j : Fin n, p i = p j := by
      intro i j
      have hi : p i ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ i)
      have hj : p j ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ j)
      exact Finset.card_le_one.1 (show S.card ≤ 1 by omega) (p i) hi (p j) hj
    have i1 : Fin n := ⟨0, by omega⟩
    have hsum : ∑ i : Fin n, p i = (n : ℝ) * p i1 := by simp [hconst _ i1]
    have hpi1 : p i1 = (n : ℝ)⁻¹ := by
      rw [hfeas.1.1.2] at hsum; field_simp at hsum ⊢; linarith
    have hov' : overlap p q = (n : ℝ)⁻¹ := by
      unfold overlap; simp_rw [hconst _ i1, hpi1, ← Finset.mul_sum, hfeas.1.2.2, mul_one]
    have hov_eq : overlap p q = ε := hfeas.2
    linarith
  have hScard : S.card = 2 := by omega
  let e := S.orderEmbOfFin hScard
  let bVal := e ⟨0, by omega⟩
  let aVal := e ⟨1, by omega⟩
  have hba : bVal < aVal := e.strictMono (Fin.mk_lt_mk.2 (by omega))
  have hb_mem : bVal ∈ S := Finset.orderEmbOfFin_mem S hScard ⟨0, by omega⟩
  have ha_mem : aVal ∈ S := Finset.orderEmbOfFin_mem S hScard ⟨1, by omega⟩
  have hb_pos : 0 < bVal := (hS bVal hb_mem).1
  have ha_pos : 0 < aVal := lt_trans hb_pos hba
  have hp_two : ∀ i : Fin n, p i = aVal ∨ p i = bVal := by
    intro i
    have hi : p i ∈ S := Finset.mem_image_of_mem p (Finset.mem_univ i)
    have hrange : p i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
    rcases hrange with ⟨idx, hidx⟩
    fin_cases idx
    · exact Or.inr hidx.symm
    · exact Or.inl hidx.symm
  let Ia : Finset (Fin n) := Finset.univ.filter fun i => p i = aVal
  let kNat : ℕ := Ia.card
  have hk_pos : 0 < kNat := by
    rcases Finset.mem_image.1 ha_mem with ⟨i, _, hi⟩
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hk_lt : kNat < n := by
    rcases Finset.mem_image.1 hb_mem with ⟨i, _, hi⟩
    have hnot : i ∉ Ia := by simp [Ia, hi, hba.ne]
    have hsub : Ia ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h => hnot (h ▸ Finset.mem_univ i)
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub
  have hp_on_Ia : ∀ i : Fin n, p i = if i ∈ Ia then aVal else bVal := by
    intro i
    by_cases hi : i ∈ Ia
    · simp only [hi, ite_true]; exact (Finset.mem_filter.1 hi).2
    · simp only [hi, ite_false]
      have hne : p i ≠ aVal := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      exact (hp_two i).resolve_left hne
  let qa := exp (B - c * aVal)
  let qb := exp (B - c * bVal)
  have hqba : qb < qa := exp_lt_exp.2 (by nlinarith)
  have hqb_pos : 0 < qb := exp_pos _
  have hq_on_Ia : ∀ i : Fin n, q i = if i ∈ Ia then qa else qb := by
    intro i; rw [hq_exp i, hp_on_Ia i]; split_ifs <;> rfl
  -- Compute sums in terms of k := (kNat : ℝ)
  set k : ℝ := (kNat : ℝ)
  have hk_rpos : 0 < k := Nat.cast_pos.2 hk_pos
  have hk_rge1 : 1 ≤ k := by dsimp [k]; exact_mod_cast (by omega : 1 ≤ kNat)
  have hk_rlt : k < (n : ℝ) := Nat.cast_lt.2 hk_lt
  have hnk_rpos : 0 < (n : ℝ) - k := by linarith
  have hIc_card : (Iaᶜ.card : ℝ) = (n : ℝ) - k := by
    have hnat : Iaᶜ.card + Ia.card = n := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hcast : (Iaᶜ.card : ℝ) + (Ia.card : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    have hk_eq : k = (Ia.card : ℝ) := rfl
    linarith
  have hsum_two : ∀ (x y : ℝ), ∑ i : Fin n, (if i ∈ Ia then x else y) = k * x + ((n : ℝ) - k) * y := by
    intro x y
    rw [← Finset.sum_add_sum_compl Ia]
    have h1 : ∑ i ∈ Ia, (if i ∈ Ia then x else y) = k * x := by
      have : ∀ i ∈ Ia, (if i ∈ Ia then x else y) = x := fun i hi => if_pos hi
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Iaᶜ, (if i ∈ Ia then x else y) = ((n : ℝ) - k) * y := by
      have : ∀ i ∈ Iaᶜ, (if i ∈ Ia then x else y) = y := fun i hi => if_neg (Finset.mem_compl.1 hi)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hIc_card]
    rw [h1, h2]
  have hp_sum : k * aVal + ((n : ℝ) - k) * bVal = 1 := by
    have := hfeas.1.1.2; simp_rw [hp_on_Ia] at this; rwa [hsum_two] at this
  have hq_sum : k * qa + ((n : ℝ) - k) * qb = 1 := by
    have := hfeas.1.2.2; simp_rw [hq_on_Ia] at this; rwa [hsum_two] at this
  have hpq_ov : k * (aVal * qa) + ((n : ℝ) - k) * (bVal * qb) = ε := by
    have h1 : ∑ i : Fin n, p i * q i = ε := hfeas.2
    have hterm : ∀ i : Fin n, p i * q i = if i ∈ Ia then aVal * qa else bVal * qb := by
      intro i; rw [hp_on_Ia i, hq_on_Ia i]; split_ifs <;> rfl
    simp_rw [hterm] at h1
    rwa [hsum_two] at h1
  -- Reparametrize by u = k * aVal - k / n and v = k * qa - k / n
  let u : ℝ := k * aVal - k / (n : ℝ)
  let v : ℝ := k * qa - k / (n : ℝ)
  have hu0 : 0 < u := by
    dsimp [u]
    have h1 : (n : ℝ) * aVal > 1 := by nlinarith
    have : 0 < k * (aVal - (n : ℝ)⁻¹) := mul_pos hk_rpos (by rw [sub_pos, inv_lt_iff_one_lt_mul₀ hnpos]; linarith)
    have heq : k * aVal - k / (n : ℝ) = k * (aVal - (n : ℝ)⁻¹) := by ring
    linarith
  have hv0 : 0 < v := by
    dsimp [v]
    have h1 : (n : ℝ) * qa > 1 := by nlinarith
    have : 0 < k * (qa - (n : ℝ)⁻¹) := mul_pos hk_rpos (by rw [sub_pos, inv_lt_iff_one_lt_mul₀ hnpos]; linarith)
    have heq : k * qa - k / (n : ℝ) = k * (qa - (n : ℝ)⁻¹) := by ring
    linarith
  have hu1 : u < 1 - k / (n : ℝ) := by dsimp [u]; nlinarith
  have hv1 : v < 1 - k / (n : ℝ) := by dsimp [v]; nlinarith
  have ha_eq : aVal = (k / (n : ℝ) + u) / k := by
    rw [eq_div_iff hk_rpos.ne']; dsimp [u]; ring
  have hb_eq : bVal = (1 - k / (n : ℝ) - u) / ((n : ℝ) - k) := by
    rw [eq_div_iff hnk_rpos.ne']; dsimp [u]; linarith [hp_sum]
  have hqa_eq : qa = (k / (n : ℝ) + v) / k := by
    rw [eq_div_iff hk_rpos.ne']; dsimp [v]; ring
  have hqb_eq : qb = (1 - k / (n : ℝ) - v) / ((n : ℝ) - k) := by
    rw [eq_div_iff hnk_rpos.ne']; dsimp [v]; linarith [hq_sum]
  have huv : u * v = k * ((n : ℝ) - k) / (n : ℝ) * (ε - (n : ℝ)⁻¹) := by
    have hov2 := hpq_ov
    rw [ha_eq, hb_eq, hqa_eq, hqb_eq] at hov2
    field_simp at hov2 ⊢
    have hmul : (n : ℝ) * ((n : ℝ) ^ 2 * (u * v)) =
        (n : ℝ) * (k * ((n : ℝ) - k) * ((n : ℝ) * ε - 1)) := by
      linear_combination hov2
    have hcancel := mul_left_cancel₀ hnpos.ne' hmul
    linear_combination hcancel
  -- Apply Step 5A (twoLevel_sym_le)
  have h5A := twoLevel_sym_le hk_rpos hk_rlt hu0 hv0 hu1 hv1
  have hent_p : entropy p =
      k * negMulLog ((k / (n : ℝ) + u) / k) + ((n : ℝ) - k) * negMulLog ((1 - k / (n : ℝ) - u) / ((n : ℝ) - k)) := by
    unfold entropy
    have hterm : ∀ i : Fin n, negMulLog (p i) = if i ∈ Ia then negMulLog aVal else negMulLog bVal := by
      intro i; rw [hp_on_Ia i]; split_ifs <;> rfl
    simp_rw [hterm, hsum_two, ha_eq, hb_eq]
  have hent_q : entropy q =
      k * negMulLog ((k / (n : ℝ) + v) / k) + ((n : ℝ) - k) * negMulLog ((1 - k / (n : ℝ) - v) / ((n : ℝ) - k)) := by
    unfold entropy
    have hterm : ∀ i : Fin n, negMulLog (q i) = if i ∈ Ia then negMulLog qa else negMulLog qb := by
      intro i; rw [hq_on_Ia i]; split_ifs <;> rfl
    simp_rw [hterm, hsum_two, hqa_eq, hqb_eq]
  -- Apply Step 5B (twoLevel_sym_antitone) via modular helpers
  have hb_cond := clause5_hb_cond hnpos hk_rpos hnk_rpos hu1 hv1 hu0 hv0 huv
  have h5B := twoLevel_sym_antitone (by exact_mod_cast hn : (2 : ℝ) ≤ (n : ℝ)) hk_rge1 hk_rlt hεu hb_cond
  have hFk_eq := clause5_Fk_eq hnpos hk_rpos hnk_rpos hεu huv
  have hF1_eq := heavyLaw_entropy_eq hn hεu i₀
  unfold jointEntropy
  linarith

theorem main_proof :
    (∀ (ε : ℝ) (p q : Law 1), (p,q) ∈ feasible 1 ε → ε = 1 ∧ jointEntropy (p,q) = 0) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ S : Finset (Fin n), S.card = n / 2 ∧
      (uniformOn S, uniformOn Sᶜ) ∈ feasible n 0 ∧
      jointEntropy (uniformOn S, uniformOn Sᶜ) =
        log (((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ)) ∧
      IsMaxOn jointEntropy (feasible n 0) (uniformOn S, uniformOn Sᶜ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < (n : ℝ)⁻¹ →
      ∃ v, IsGreatest (stationaryCandidates n ε) v ∧
        ∃ pq ∈ feasible n ε, jointEntropy pq = v ∧ IsMaxOn jointEntropy (feasible n ε) pq) ∧
    (∀ n : ℕ, 2 ≤ n → (uniform n, uniform n) ∈ feasible n ((n : ℝ)⁻¹) ∧
      jointEntropy (uniform n, uniform n) = 2 * log (n : ℝ) ∧
      IsMaxOn jointEntropy (feasible n ((n : ℝ)⁻¹)) (uniform n, uniform n)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, (n : ℝ)⁻¹ < ε → ε < 1 → ∀ i : Fin n,
      (heavyLaw i ε, heavyLaw i ε) ∈ feasible n ε ∧
      IsMaxOn jointEntropy (feasible n ε) (heavyLaw i ε, heavyLaw i ε)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ i : Fin n, (atom i, atom i) ∈ feasible n 1 ∧
      jointEntropy (atom i, atom i) = 0 ∧ IsMaxOn jointEntropy (feasible n 1) (atom i, atom i)) :=
  ⟨clause1, clause2, clause3, clause4, clause5, clause6⟩

end MO293913Proof

theorem OMA.solution : type_of% @OMA.S_mo_293913.main :=
  MO293913Proof.main_proof
