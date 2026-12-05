import OMAStatements.S_mo_374116

namespace OMA.S_mo_374116_proof

section Helpers

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

private lemma isAlg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K

private lemma sn_mul (x y : K) :
    spectralNorm ℚ_[p] K (x * y) = spectralNorm ℚ_[p] K x * spectralNorm ℚ_[p] K y := by
  have : Algebra.IsAlgebraic ℚ_[p] K := isAlg
  simpa only [spectralAlgNorm_def] using spectralAlgNorm_mul (K := ℚ_[p]) (L := K) x y

private lemma sn_pow (x : K) (m : ℕ) :
    spectralNorm ℚ_[p] K (x ^ m) = spectralNorm ℚ_[p] K x ^ m := by
  induction m with
  | zero => simp [spectralNorm_one]
  | succ m ih => rw [pow_succ, pow_succ, sn_mul, ih]

private lemma sn_zpow {x : K} (hx : x ≠ 0) (m : ℤ) :
    spectralNorm ℚ_[p] K (x ^ m) = spectralNorm ℚ_[p] K x ^ m := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact sn_pow x k
  | negSucc k =>
    simp only [zpow_negSucc]
    have hmul := sn_mul (p := p) (x ^ (k + 1)) (x ^ (k + 1))⁻¹
    have hne : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
    rw [mul_inv_cancel₀ hne, spectralNorm_one, sn_pow] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm

private lemma sn_div {x y : K} (hy : y ≠ 0) :
    spectralNorm ℚ_[p] K (x / y) = spectralNorm ℚ_[p] K x / spectralNorm ℚ_[p] K y := by
  rw [div_eq_mul_inv, sn_mul, div_eq_mul_inv]
  congr 1
  have h1 := sn_zpow (p := p) (K := K) hy (-1)
  simpa using h1

private lemma sn_neg (x : K) :
    spectralNorm ℚ_[p] K (-x) = spectralNorm ℚ_[p] K x :=
  spectralNorm_neg (isAlg.isAlgebraic x)

private lemma sn_nonarch (x y : K) :
    spectralNorm ℚ_[p] K (x + y) ≤ max (spectralNorm ℚ_[p] K x) (spectralNorm ℚ_[p] K y) := by
  have : Algebra.IsAlgebraic ℚ_[p] K := isAlg
  exact isNonarchimedean_spectralNorm x y

private lemma sn_sub_le (x y : K) :
    spectralNorm ℚ_[p] K (x - y) ≤ max (spectralNorm ℚ_[p] K x) (spectralNorm ℚ_[p] K y) := by
  rw [sub_eq_add_neg]
  simpa only [sn_neg (p := p)] using sn_nonarch (p := p) x (-y)

omit [FiniteDimensional ℚ_[p] K] in
private lemma sn_natCast_le_one (m : ℕ) :
    spectralNorm ℚ_[p] K (m : K) ≤ 1 := by
  have h : (m : K) = algebraMap ℚ_[p] K ((m : ℤ_[p]) : ℚ_[p]) := by simp
  rw [h, spectralNorm_extends]
  exact PadicInt.norm_le_one (m : ℤ_[p])

private lemma sn_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, spectralNorm ℚ_[p] K (f i) ≤ B) :
    spectralNorm ℚ_[p] K (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [spectralNorm_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (sn_nonarch _ _) (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sn_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) (B : ℝ) (hB : 0 < B)
    (hf : ∀ i ∈ s, spectralNorm ℚ_[p] K (f i) < B) :
    spectralNorm ℚ_[p] K (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [spectralNorm_zero] using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (sn_nonarch _ _) (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sn_add_eq_left {x y : K}
    (hlt : spectralNorm ℚ_[p] K y < spectralNorm ℚ_[p] K x) :
    spectralNorm ℚ_[p] K (x + y) = spectralNorm ℚ_[p] K x := by
  apply le_antisymm
  · exact le_trans (sn_nonarch x y) (max_le le_rfl hlt.le)
  · have h1 : spectralNorm ℚ_[p] K x ≤
        max (spectralNorm ℚ_[p] K (x + y)) (spectralNorm ℚ_[p] K y) := by
      have hx : x = (x + y) - y := by ring
      conv_lhs => rw [hx]
      exact sn_sub_le (x + y) y
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · linarith

private lemma sn_sum_eq_max_of_distinct {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 →
      spectralNorm ℚ_[p] K (f i) = spectralNorm ℚ_[p] K (f j) → i = j)
    (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i₀ ∈ s, f i₀ ≠ 0 ∧
      spectralNorm ℚ_[p] K (∑ j ∈ s, f j) = spectralNorm ℚ_[p] K (f i₀) ∧
      ∀ j ∈ s, spectralNorm ℚ_[p] K (f j) ≤ spectralNorm ℚ_[p] K (f i₀) := by
  rcases hne with ⟨i₁, hi₁, hfi₁⟩
  have hsne : s.Nonempty := ⟨i₁, hi₁⟩
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => spectralNorm ℚ_[p] K (f i)) hsne
  have hpos_i₁ : 0 < spectralNorm ℚ_[p] K (f i₁) :=
    spectralNorm_zero_lt hfi₁ (isAlg.isAlgebraic (f i₁))
  have hpos_i₀ : 0 < spectralNorm ℚ_[p] K (f i₀) :=
    lt_of_lt_of_le hpos_i₁ (hmax i₁ hi₁)
  have hfi₀ : f i₀ ≠ 0 := by
    intro h0
    rw [h0, spectralNorm_zero] at hpos_i₀
    exact lt_irrefl 0 hpos_i₀
  have hrest_lt : spectralNorm ℚ_[p] K (∑ j ∈ s.erase i₀, f j) < spectralNorm ℚ_[p] K (f i₀) := by
    refine sn_sum_lt (s.erase i₀) f (spectralNorm ℚ_[p] K (f i₀)) hpos_i₀ ?_
    intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    refine lt_of_le_of_ne (hmax j hjs) ?_
    intro heq
    have hfj : f j ≠ 0 := by
      intro h0
      rw [h0, spectralNorm_zero] at heq
      linarith
    exact hjne (hdist j hjs i₀ hi₀ hfj hfi₀ heq)
  refine ⟨i₀, hi₀, hfi₀, ?_, hmax⟩
  rw [← Finset.add_sum_erase s f hi₀]
  exact sn_add_eq_left hrest_lt

omit [FiniteDimensional ℚ_[p] K] in
private lemma padic_norm_eq_sn_zpow {π : K} {n : ℕ} (hn : 0 < n)
    (hπ : spectralNorm ℚ_[p] K π ^ n = (p : ℝ)⁻¹)
    {c : ℚ_[p]} (hc : c ≠ 0) :
    ‖c‖ = spectralNorm ℚ_[p] K π ^ ((n : ℤ) * c.valuation) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hvπ_pos : 0 < spectralNorm ℚ_[p] K π := by
    by_contra hle
    push Not at hle
    have h0 : spectralNorm ℚ_[p] K π = 0 := le_antisymm hle (spectralNorm_nonneg _)
    rw [h0, zero_pow hn.ne'] at hπ
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
    linarith
  rw [Padic.norm_eq_zpow_neg_valuation hc]
  have h1 : (p : ℝ) ^ (-c.valuation) = ((p : ℝ)⁻¹) ^ c.valuation := by
    rw [inv_zpow']
  rw [h1, ← hπ, ← zpow_natCast (spectralNorm ℚ_[p] K π) n, ← zpow_mul]

private lemma distinct_term_norms {π : K} {n : ℕ} (hn : 0 < n)
    (hπ : spectralNorm ℚ_[p] K π ^ n = (p : ℝ)⁻¹)
    (c : Fin n → ℚ_[p]) (i j : Fin n) (hci : c i ≠ 0) (hcj : c j ≠ 0)
    (heq : spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) =
      spectralNorm ℚ_[p] K (c j • π ^ (j : ℕ))) : i = j := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hvπ_pos : 0 < spectralNorm ℚ_[p] K π := by
    by_contra hle
    push Not at hle
    have h0 : spectralNorm ℚ_[p] K π = 0 := le_antisymm hle (spectralNorm_nonneg _)
    rw [h0, zero_pow hn.ne'] at hπ
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hvπ_lt : spectralNorm ℚ_[p] K π < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ spectralNorm ℚ_[p] K π ^ n := one_le_pow₀ hge
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    linarith
  have hterm : ∀ k : Fin n, c k ≠ 0 →
      spectralNorm ℚ_[p] K (c k • π ^ (k : ℕ)) =
        spectralNorm ℚ_[p] K π ^ ((n : ℤ) * (c k).valuation + (k : ℤ)) := by
    intro k hck
    rw [Algebra.smul_def, sn_mul, spectralNorm_extends, sn_pow,
      padic_norm_eq_sn_zpow hn hπ hck, ← zpow_natCast (spectralNorm ℚ_[p] K π) (k : ℕ),
      ← zpow_add₀ hvπ_pos.ne']
  rw [hterm i hci, hterm j hcj] at heq
  have hexp : (n : ℤ) * (c i).valuation + (i : ℤ) = (n : ℤ) * (c j).valuation + (j : ℤ) := by
    have hinj : StrictAnti (fun m : ℤ => spectralNorm ℚ_[p] K π ^ m) :=
      zpow_right_strictAnti₀ hvπ_pos hvπ_lt
    exact hinj.injective heq
  have hmod : ((i : ℤ) - (j : ℤ)) = (n : ℤ) * ((c j).valuation - (c i).valuation) := by
    linarith
  have hi_lt : (i : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  have hj_lt : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
  have hi_ge : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg _
  have hj_ge : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hval_eq : (c j).valuation = (c i).valuation := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (c j).valuation - (c i).valuation ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ (c j).valuation - (c i).valuation := by omega
      nlinarith
  have hij : (i : ℤ) = (j : ℤ) := by
    rw [hval_eq, sub_self, mul_zero] at hmod
    linarith
  exact Fin.ext (by exact_mod_cast hij)

private lemma padic_norm_prime_ne {q : ℕ} [Fact q.Prime] (hqp : q ≠ p) :
    ‖(q : ℚ_[p])‖ = 1 := by
  have hle : ‖(q : ℚ_[p])‖ ≤ 1 := by
    rw [show (q : ℚ_[p]) = ((q : ℤ_[p]) : ℚ_[p]) by simp]
    exact PadicInt.norm_le_one (q : ℤ_[p])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  let qz : ℤ_[p] := (q : ℤ_[p])
  have hltz : ‖qz‖ < 1 := by
    simpa [qz] using hlt
  have hdvd : (p : ℤ_[p]) ∣ qz := (PadicInt.norm_lt_one_iff_dvd qz).mp hltz
  have hker : PadicInt.toZMod qz = 0 := by
    rcases hdvd with ⟨r, hr⟩
    rw [hr, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hq0 : (q : ZMod p) = 0 := by simpa [qz] using hker
  have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hq0
  have hprime_p : p.Prime := Fact.out
  have hprime_q : q.Prime := Fact.out
  exact hqp (((Nat.prime_dvd_prime_iff_eq hprime_p hprime_q).mp hpq).symm)

private lemma padicInt_toZMod_eq_zero_iff (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, PadicInt.isUnit_iff]
  have hle : ‖z‖ ≤ 1 := PadicInt.norm_le_one z
  constructor
  · intro hne
    exact lt_of_le_of_ne hle hne
  · intro hlt
    exact hlt.ne

private lemma not_cyclic_zmod_prod (q : ℕ) [Fact q.Prime] :
    ¬ IsCyclic (Multiplicative (ZMod q × ZMod q)) := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc
  have hord_dvd : orderOf g ∣ q := by
    refine orderOf_dvd_of_pow_eq_one ?_
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext <;> simp
  have hord_eq : orderOf g = Nat.card (Multiplicative (ZMod q × ZMod q)) := by
    rw [← Nat.card_zpowers g]
    have htop : Subgroup.zpowers g = ⊤ := by
      ext x
      simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]
      exact hg x
    rw [htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hcard : Nat.card (Multiplicative (ZMod q × ZMod q)) = q * q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
      Fintype.card_prod, ZMod.card]
  rw [hord_eq, hcard] at hord_dvd
  have hle : q * q ≤ q := Nat.le_of_dvd (Fact.out : q.Prime).pos hord_dvd
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  nlinarith

end Helpers

end OMA.S_mo_374116_proof

theorem OMA.solution : type_of% @OMA.S_mo_374116.main := by
  intro p q _ _ hqp hEx
  rcases hEx with ⟨K, _, _, _, _, ⟨π, hπ⟩, ⟨eGal⟩⟩
  let n : ℕ := Module.finrank ℚ_[p] K
  have hn_eq : n = q * q := by
    have h1 : Nat.card (K ≃ₐ[ℚ_[p]] K) = n := IsGalois.card_aut_eq_finrank ℚ_[p] K
    have h2 : Nat.card (K ≃ₐ[ℚ_[p]] K) = Nat.card (Multiplicative (ZMod q × ZMod q)) :=
      Nat.card_congr eGal.toEquiv
    have h3 : Nat.card (Multiplicative (ZMod q × ZMod q)) = q * q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
        Fintype.card_prod, ZMod.card]
    omega
  have hn_pos : 0 < n := by
    have hq_pos : 0 < q := (Fact.out : q.Prime).pos
    rw [hn_eq]
    exact Nat.mul_pos hq_pos hq_pos
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hvπ_pos : 0 < spectralNorm ℚ_[p] K π := by
    by_contra hle
    push Not at hle
    have h0 : spectralNorm ℚ_[p] K π = 0 := le_antisymm hle (spectralNorm_nonneg _)
    rw [h0, zero_pow hn_pos.ne'] at hπ
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hvπ_lt : spectralNorm ℚ_[p] K π < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ spectralNorm ℚ_[p] K π ^ n := one_le_pow₀ hge
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    linarith
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, spectralNorm_zero] at hvπ_pos
    exact lt_irrefl 0 hvπ_pos
  have hli : LinearIndependent ℚ_[p] (fun i : Fin n => π ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    rcases hne with ⟨i₁, hci₁⟩
    have hterm_ne : c i₁ • π ^ (i₁ : ℕ) ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero_iff (algebraMap ℚ_[p] K) (algebraMap ℚ_[p] K).injective).mpr hci₁)
        (pow_ne_zero _ hπ_ne)
    have hdist : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
        c i • π ^ (i : ℕ) ≠ 0 → c j • π ^ (j : ℕ) ≠ 0 →
        spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) = spectralNorm ℚ_[p] K (c j • π ^ (j : ℕ)) →
        i = j := by
      intro i _ j _ hi hj heq
      have hci : c i ≠ 0 := by intro h0; apply hi; simp [h0]
      have hcj : c j ≠ 0 := by intro h0; apply hj; simp [h0]
      exact OMA.S_mo_374116_proof.distinct_term_norms hn_pos hπ c i j hci hcj heq
    obtain ⟨i₀, _, hfi₀, hsum_eq, _⟩ :=
      OMA.S_mo_374116_proof.sn_sum_eq_max_of_distinct Finset.univ (fun i => c i • π ^ (i : ℕ))
        hdist ⟨i₁, Finset.mem_univ i₁, hterm_ne⟩
    rw [hc, spectralNorm_zero] at hsum_eq
    have hpos : 0 < spectralNorm ℚ_[p] K (c i₀ • π ^ (i₀ : ℕ)) :=
      spectralNorm_zero_lt hfi₀ ((OMA.S_mo_374116_proof.isAlg (p := p)).isAlgebraic _)
    linarith
  let b : Module.Basis (Fin n) ℚ_[p] K :=
    basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin n => π ^ (i : ℕ)) hli (Fintype.card_fin n)
  have hb_apply : ∀ i : Fin n, b i = π ^ (i : ℕ) := fun i => by
    simp [b]
  have hnorm_zpow : ∀ x : K, x ≠ 0 →
      ∃ m : ℤ, spectralNorm ℚ_[p] K x = spectralNorm ℚ_[p] K π ^ m := by
    intro x hx
    let c : Fin n → ℚ_[p] := b.repr x
    have hx_sum : x = ∑ i : Fin n, c i • π ^ (i : ℕ) := by
      have h := (b.sum_repr x).symm
      simpa only [c, hb_apply] using h
    have hne_c : ∃ i ∈ (Finset.univ : Finset (Fin n)), c i • π ^ (i : ℕ) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      rw [hx_sum]
      exact Finset.sum_eq_zero hall
    have hdist : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
        c i • π ^ (i : ℕ) ≠ 0 → c j • π ^ (j : ℕ) ≠ 0 →
        spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) = spectralNorm ℚ_[p] K (c j • π ^ (j : ℕ)) →
        i = j := by
      intro i _ j _ hi hj heq
      have hci : c i ≠ 0 := by intro h0; apply hi; simp [h0]
      have hcj : c j ≠ 0 := by intro h0; apply hj; simp [h0]
      exact OMA.S_mo_374116_proof.distinct_term_norms hn_pos hπ c i j hci hcj heq
    obtain ⟨i₀, _, hfi₀, hsum_eq, _⟩ :=
      OMA.S_mo_374116_proof.sn_sum_eq_max_of_distinct Finset.univ (fun i => c i • π ^ (i : ℕ))
        hdist hne_c
    have hci₀ : c i₀ ≠ 0 := by intro h0; apply hfi₀; simp [h0]
    refine ⟨(n : ℤ) * (c i₀).valuation + (i₀ : ℤ), ?_⟩
    rw [hx_sum, hsum_eq, Algebra.smul_def, OMA.S_mo_374116_proof.sn_mul,
      spectralNorm_extends, OMA.S_mo_374116_proof.sn_pow,
      OMA.S_mo_374116_proof.padic_norm_eq_sn_zpow hn_pos hπ hci₀,
      ← zpow_natCast (spectralNorm ℚ_[p] K π) (i₀ : ℕ), ← zpow_add₀ hvπ_pos.ne']
  have happrox : ∀ x : K, spectralNorm ℚ_[p] K x ≤ 1 →
      ∃ c₀ : ℤ_[p], spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) < 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0, spectralNorm_zero]⟩
    · let c : Fin n → ℚ_[p] := b.repr x
      have hx_sum : x = ∑ i : Fin n, c i • π ^ (i : ℕ) := by
        have h := (b.sum_repr x).symm
        simpa only [c, hb_apply] using h
      have hne_c : ∃ i ∈ (Finset.univ : Finset (Fin n)), c i • π ^ (i : ℕ) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx0
        rw [hx_sum]
        exact Finset.sum_eq_zero hall
      have hdist : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
          c i • π ^ (i : ℕ) ≠ 0 → c j • π ^ (j : ℕ) ≠ 0 →
          spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) = spectralNorm ℚ_[p] K (c j • π ^ (j : ℕ)) →
          i = j := by
        intro i _ j _ hi hj heq
        have hci : c i ≠ 0 := by intro h0; apply hi; simp [h0]
        have hcj : c j ≠ 0 := by intro h0; apply hj; simp [h0]
        exact OMA.S_mo_374116_proof.distinct_term_norms hn_pos hπ c i j hci hcj heq
      obtain ⟨i₀, _, _, hsum_eq, hmax⟩ :=
        OMA.S_mo_374116_proof.sn_sum_eq_max_of_distinct Finset.univ (fun i => c i • π ^ (i : ℕ))
          hdist hne_c
      have hterm_le : ∀ i : Fin n, spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) ≤ 1 := by
        intro i
        calc spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ))
            ≤ spectralNorm ℚ_[p] K (c i₀ • π ^ (i₀ : ℕ)) := hmax i (Finset.mem_univ i)
          _ = spectralNorm ℚ_[p] K x := by rw [← hsum_eq, ← hx_sum]
          _ ≤ 1 := hx
      let i_zero : Fin n := ⟨0, hn_pos⟩
      have hc0_le : ‖c i_zero‖ ≤ 1 := by
        have h := hterm_le i_zero
        simpa [i_zero, Algebra.smul_def, spectralNorm_extends] using h
      refine ⟨⟨c i_zero, hc0_le⟩, ?_⟩
      have hdiff : x - algebraMap ℚ_[p] K (c i_zero) =
          ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i_zero, c i • π ^ (i : ℕ) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n => c i • π ^ (i : ℕ))
          (Finset.mem_univ i_zero)
        have hz : c i_zero • π ^ (i_zero : ℕ) = algebraMap ℚ_[p] K (c i_zero) := by
          simp [i_zero, Algebra.smul_def]
        rw [hx_sum, ← hsplit, hz]
        ring
      rw [show (⟨c i_zero, hc0_le⟩ : ℤ_[p]).1 = c i_zero from rfl, hdiff]
      refine OMA.S_mo_374116_proof.sn_sum_lt _ _ 1 zero_lt_one ?_
      intro i hi
      by_cases hci : c i = 0
      · simp [hci, spectralNorm_zero]
      · have hne0 : (i : ℕ) ≠ 0 := by
          intro h0
          exact Finset.ne_of_mem_erase hi (Fin.ext h0)
        have hle1 : spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) ≤ 1 := hterm_le i
        have hval : spectralNorm ℚ_[p] K (c i • π ^ (i : ℕ)) =
            spectralNorm ℚ_[p] K π ^ ((n : ℤ) * (c i).valuation + (i : ℤ)) := by
          rw [Algebra.smul_def, OMA.S_mo_374116_proof.sn_mul, spectralNorm_extends,
            OMA.S_mo_374116_proof.sn_pow,
            OMA.S_mo_374116_proof.padic_norm_eq_sn_zpow hn_pos hπ hci,
            ← zpow_natCast (spectralNorm ℚ_[p] K π) (i : ℕ), ← zpow_add₀ hvπ_pos.ne']
        rw [hval] at hle1 ⊢
        have hexp_ge : (0 : ℤ) ≤ (n : ℤ) * (c i).valuation + (i : ℤ) := by
          by_contra hlt
          push Not at hlt
          have hgt : (1 : ℝ) < spectralNorm ℚ_[p] K π ^ ((n : ℤ) * (c i).valuation + (i : ℤ)) := by
            have := zpow_right_strictAnti₀ hvπ_pos hvπ_lt hlt
            simpa using this
          linarith
        have hexp_pos : (0 : ℤ) < (n : ℤ) * (c i).valuation + (i : ℤ) := by
          have hi_pos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
          have hi_lt : (i : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
          have hval_nonneg : (0 : ℤ) ≤ (c i).valuation := by
            by_contra hneg
            push Not at hneg
            have : (c i).valuation ≤ -1 := by omega
            nlinarith
          nlinarith
        have := zpow_right_strictAnti₀ hvπ_pos hvπ_lt hexp_pos
        simpa using this
  have hgal_sub_lt : ∀ (σ : K ≃ₐ[ℚ_[p]] K) (x : K),
      spectralNorm ℚ_[p] K x ≤ 1 → spectralNorm ℚ_[p] K (σ x - x) < 1 := by
    intro σ x hx
    obtain ⟨c₀, hc₀⟩ := happrox x hx
    have h1 : spectralNorm ℚ_[p] K (σ x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) < 1 := by
      have hcomm : σ x - algebraMap ℚ_[p] K (c₀ : ℚ_[p]) =
          σ (x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) := by
        simp [map_sub, AlgEquiv.commutes]
      rw [hcomm, ← spectralNorm_eq_of_equiv σ]
      exact hc₀
    have hsplit : σ x - x =
        (σ x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) - (x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) := by
      ring
    rw [hsplit]
    exact lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_sub_le _ _) (max_lt h1 hc₀)
  let res : {x : K // spectralNorm ℚ_[p] K x ≤ 1} → ZMod p :=
    fun x => PadicInt.toZMod (Classical.choose (happrox x.1 x.2))
  have hres_spec : ∀ (x : K) (hx : spectralNorm ℚ_[p] K x ≤ 1) (c₀ : ℤ_[p]),
      spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) < 1 →
      res ⟨x, hx⟩ = PadicInt.toZMod c₀ := by
    intro x hx c₀ hc₀
    let c₁ : ℤ_[p] := Classical.choose (happrox x hx)
    have hc₁ : spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 :=
      Classical.choose_spec (happrox x hx)
    have hdiff_lt : ‖c₁ - c₀‖ < 1 := by
      have hnorm : ‖(c₁ - c₀ : ℤ_[p])‖ =
          spectralNorm ℚ_[p] K (algebraMap ℚ_[p] K ((c₁ - c₀ : ℤ_[p]) : ℚ_[p])) := by
        rw [spectralNorm_extends]; rfl
      rw [hnorm]
      have hrew : algebraMap ℚ_[p] K ((c₁ - c₀ : ℤ_[p]) : ℚ_[p]) =
          (x - algebraMap ℚ_[p] K (c₀ : ℚ_[p])) - (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) := by
        simp [map_sub]
      rw [hrew]
      exact lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_sub_le _ _) (max_lt hc₀ hc₁)
    have hsub0 : PadicInt.toZMod (c₁ - c₀) = 0 :=
      (OMA.S_mo_374116_proof.padicInt_toZMod_eq_zero_iff (c₁ - c₀)).mpr hdiff_lt
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0
  have hres_one : res ⟨1, by rw [spectralNorm_one]⟩ = 1 := by
    have h := hres_spec 1 (by rw [spectralNorm_one]) 1 (by simp [spectralNorm_zero])
    simpa using h
  have hres_zero_iff : ∀ (x : K) (hx : spectralNorm ℚ_[p] K x ≤ 1),
      res ⟨x, hx⟩ = 0 ↔ spectralNorm ℚ_[p] K x < 1 := by
    intro x hx
    constructor
    · intro h0
      let c₁ : ℤ_[p] := Classical.choose (happrox x hx)
      have hc₁ : spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 :=
        Classical.choose_spec (happrox x hx)
      have hc₁_lt : ‖c₁‖ < 1 :=
        (OMA.S_mo_374116_proof.padicInt_toZMod_eq_zero_iff c₁).mp h0
      have hc₁_sn : spectralNorm ℚ_[p] K (algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 := by
        rw [spectralNorm_extends]; exact hc₁_lt
      have hx_eq : x = (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) + algebraMap ℚ_[p] K (c₁ : ℚ_[p]) := by
        ring
      rw [hx_eq]
      exact lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_nonarch _ _) (max_lt hc₁ hc₁_sn)
    · intro hlt
      have h := hres_spec x hx 0 (by simpa using hlt)
      simpa using h
  have hres_mul : ∀ (x y : K) (hx : spectralNorm ℚ_[p] K x ≤ 1)
      (hy : spectralNorm ℚ_[p] K y ≤ 1),
      res ⟨x * y, by rw [OMA.S_mo_374116_proof.sn_mul]; nlinarith [spectralNorm_nonneg (K := ℚ_[p]) x, spectralNorm_nonneg (K := ℚ_[p]) y]⟩ =
        res ⟨x, hx⟩ * res ⟨y, hy⟩ := by
    intro x y hx hy
    let c₁ : ℤ_[p] := Classical.choose (happrox x hx)
    have hc₁ : spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 :=
      Classical.choose_spec (happrox x hx)
    let c₂ : ℤ_[p] := Classical.choose (happrox y hy)
    have hc₂ : spectralNorm ℚ_[p] K (y - algebraMap ℚ_[p] K (c₂ : ℚ_[p])) < 1 :=
      Classical.choose_spec (happrox y hy)
    have hprod_lt : spectralNorm ℚ_[p] K (x * y - algebraMap ℚ_[p] K ((c₁ * c₂ : ℤ_[p]) : ℚ_[p])) < 1 := by
      have hrew : x * y - algebraMap ℚ_[p] K ((c₁ * c₂ : ℤ_[p]) : ℚ_[p]) =
          (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) * y +
            algebraMap ℚ_[p] K (c₁ : ℚ_[p]) * (y - algebraMap ℚ_[p] K (c₂ : ℚ_[p])) := by
        simp only [PadicInt.coe_mul, map_mul]
        ring
      rw [hrew]
      refine lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_nonarch _ _) (max_lt ?_ ?_)
      · rw [OMA.S_mo_374116_proof.sn_mul]
        nlinarith [spectralNorm_nonneg (K := ℚ_[p]) (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])),
          spectralNorm_nonneg (K := ℚ_[p]) y]
      · rw [OMA.S_mo_374116_proof.sn_mul, spectralNorm_extends]
        have hc₁_le : ‖(c₁ : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one c₁
        nlinarith [norm_nonneg (c₁ : ℚ_[p]),
          spectralNorm_nonneg (K := ℚ_[p]) (y - algebraMap ℚ_[p] K (c₂ : ℚ_[p]))]
    have h := hres_spec (x * y)
      (by rw [OMA.S_mo_374116_proof.sn_mul]; nlinarith [spectralNorm_nonneg (K := ℚ_[p]) x, spectralNorm_nonneg (K := ℚ_[p]) y])
      (c₁ * c₂) hprod_lt
    simpa [res, map_mul] using h
  have hres_gal : ∀ (σ : K ≃ₐ[ℚ_[p]] K) (x : K) (hx : spectralNorm ℚ_[p] K x ≤ 1),
      res ⟨σ x, by rw [← spectralNorm_eq_of_equiv σ]; exact hx⟩ = res ⟨x, hx⟩ := by
    intro σ x hx
    let c₁ : ℤ_[p] := Classical.choose (happrox x hx)
    have hc₁ : spectralNorm ℚ_[p] K (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 :=
      Classical.choose_spec (happrox x hx)
    have hσc₁ : spectralNorm ℚ_[p] K (σ x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 := by
      have hcomm : σ x - algebraMap ℚ_[p] K (c₁ : ℚ_[p]) =
          σ (x - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) := by
        simp [map_sub, AlgEquiv.commutes]
      rw [hcomm, ← spectralNorm_eq_of_equiv σ]
      exact hc₁
    exact hres_spec (σ x) (by rw [← spectralNorm_eq_of_equiv σ]; exact hx) c₁ hσc₁
  have hratio_sn : ∀ σ : K ≃ₐ[ℚ_[p]] K, spectralNorm ℚ_[p] K (σ π / π) = 1 := by
    intro σ
    rw [OMA.S_mo_374116_proof.sn_div hπ_ne, ← spectralNorm_eq_of_equiv σ, div_self hvπ_pos.ne']
  have hratio_ne : ∀ σ : K ≃ₐ[ℚ_[p]] K,
      res ⟨σ π / π, (hratio_sn σ).le⟩ ≠ 0 := by
    intro σ h0
    have hlt := (hres_zero_iff (σ π / π) (hratio_sn σ).le).mp h0
    rw [hratio_sn σ] at hlt
    exact lt_irrefl 1 hlt
  let θ : (K ≃ₐ[ℚ_[p]] K) →* (ZMod p)ˣ :=
    { toFun := fun σ => Units.mk0 (res ⟨σ π / π, (hratio_sn σ).le⟩) (hratio_ne σ)
      map_one' := by
        ext
        simp only [Units.val_mk0, Units.val_one]
        have h1 : ((1 : K ≃ₐ[ℚ_[p]] K) π / π) = 1 := div_self hπ_ne
        have h2 : (⟨(1 : K ≃ₐ[ℚ_[p]] K) π / π, (hratio_sn 1).le⟩ :
            {x : K // spectralNorm ℚ_[p] K x ≤ 1}) = ⟨1, by rw [spectralNorm_one]⟩ := by
          ext; exact h1
        rw [h2, hres_one]
      map_mul' := by
        intro σ τ
        ext
        simp only [Units.val_mk0, Units.val_mul]
        have hmul_eq : (σ * τ) π / π = σ (τ π / π) * (σ π / π) := by
          change σ (τ π) / π = σ (τ π / π) * (σ π / π)
          rw [map_div₀]
          field_simp [hπ_ne, (σ.map_ne_zero_iff.mpr hπ_ne)]
        have hle1 : spectralNorm ℚ_[p] K (σ (τ π / π)) ≤ 1 := by
          rw [← spectralNorm_eq_of_equiv σ, hratio_sn τ]
        have hle2 : spectralNorm ℚ_[p] K (σ π / π) ≤ 1 := (hratio_sn σ).le
        have hsub : (⟨(σ * τ) π / π, (hratio_sn (σ * τ)).le⟩ :
            {x : K // spectralNorm ℚ_[p] K x ≤ 1}) =
            ⟨σ (τ π / π) * (σ π / π), by
              rw [OMA.S_mo_374116_proof.sn_mul]
              nlinarith [spectralNorm_nonneg (K := ℚ_[p]) (σ (τ π / π)),
                spectralNorm_nonneg (K := ℚ_[p]) (σ π / π)]⟩ := by
          ext; exact hmul_eq
        rw [hsub, hres_mul (σ (τ π / π)) (σ π / π) hle1 hle2, hres_gal σ (τ π / π) (hratio_sn τ).le,
          mul_comm] }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro σ hθσ
    by_contra hσ1
    have hσπ_ne : σ π ≠ π := by
      intro hfix
      apply hσ1
      ext x
      have hx_sum : x = ∑ i : Fin n, b.repr x i • π ^ (i : ℕ) := by
        have h := (b.sum_repr x).symm
        simpa only [hb_apply] using h
      conv_lhs => rw [hx_sum]
      conv_rhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_pow, hfix]
    let u : K := σ π - π
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hσπ_ne
    have hu_pos : 0 < spectralNorm ℚ_[p] K u :=
      spectralNorm_zero_lt hu_ne ((OMA.S_mo_374116_proof.isAlg (p := p)).isAlgebraic u)
    have hres_eq1 : res ⟨σ π / π, (hratio_sn σ).le⟩ = 1 := by
      have := congr_arg Units.val hθσ
      simpa [θ] using this
    have hu_div_lt : spectralNorm ℚ_[p] K (u / π) < 1 := by
      have hdiv_eq : u / π = σ π / π - 1 := by
        dsimp only [u]
        rw [sub_div, div_self hπ_ne]
      have hle : spectralNorm ℚ_[p] K (u / π) ≤ 1 := by
        rw [hdiv_eq]
        exact le_trans (OMA.S_mo_374116_proof.sn_sub_le _ _)
          (max_le (hratio_sn σ).le (by rw [spectralNorm_one]))
      rw [← hres_zero_iff (u / π) hle]
      let c₁ : ℤ_[p] := Classical.choose (happrox (σ π / π) (hratio_sn σ).le)
      have hc₁ : spectralNorm ℚ_[p] K (σ π / π - algebraMap ℚ_[p] K (c₁ : ℚ_[p])) < 1 :=
        Classical.choose_spec (happrox (σ π / π) (hratio_sn σ).le)
      have hspec : res ⟨u / π, hle⟩ = PadicInt.toZMod (c₁ - 1) := by
        refine hres_spec (u / π) hle (c₁ - 1) ?_
        have hrew : u / π - algebraMap ℚ_[p] K ((c₁ - 1 : ℤ_[p]) : ℚ_[p]) =
            σ π / π - algebraMap ℚ_[p] K (c₁ : ℚ_[p]) := by
          rw [hdiv_eq]
          simp [map_sub]
        rw [hrew]
        exact hc₁
      rw [hspec, map_sub, map_one, sub_eq_zero]
      exact hres_eq1
    obtain ⟨m, hm⟩ := hnorm_zpow u hu_ne
    have hm_ge2 : (2 : ℤ) ≤ m := by
      have hlt : spectralNorm ℚ_[p] K π ^ (m - 1) < 1 := by
        have h1 : spectralNorm ℚ_[p] K (u / π) = spectralNorm ℚ_[p] K π ^ (m - 1) := by
          rw [OMA.S_mo_374116_proof.sn_div hπ_ne, hm, zpow_sub₀ hvπ_pos.ne', zpow_one]
        rw [← h1]
        exact hu_div_lt
      have hm1_pos : (0 : ℤ) < m - 1 := by
        by_contra hle
        push Not at hle
        have hge : (1 : ℝ) ≤ spectralNorm ℚ_[p] K π ^ (m - 1) := by
          have := (zpow_right_strictAnti₀ hvπ_pos hvπ_lt).antitone hle
          simpa using this
        linarith
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk_ge2 : 2 ≤ k := by omega
    have hu_sn : spectralNorm ℚ_[p] K u = spectralNorm ℚ_[p] K π ^ k := by
      simpa using hm
    let a : K := u / π ^ k
    have ha_sn : spectralNorm ℚ_[p] K a = 1 := by
      rw [OMA.S_mo_374116_proof.sn_div (pow_ne_zero k hπ_ne), hu_sn,
        OMA.S_mo_374116_proof.sn_pow, div_self (pow_ne_zero k hvπ_pos.ne')]
    have hu_eq : u = a * π ^ k := (div_mul_cancel₀ u (pow_ne_zero k hπ_ne)).symm
    have hσu_lt : spectralNorm ℚ_[p] K (σ u - u) < spectralNorm ℚ_[p] K u := by
      have hrew : σ u - u = (σ a - a) * (σ π) ^ k + a * ((π + u) ^ k - π ^ k) := by
        have hσπ : σ π = π + u := by dsimp only [u]; ring
        calc σ u - u = σ (a * π ^ k) - a * π ^ k := by rw [← hu_eq]
          _ = σ a * (σ π) ^ k - a * π ^ k := by rw [map_mul, map_pow]
          _ = (σ a - a) * (σ π) ^ k + a * ((σ π) ^ k - π ^ k) := by ring
          _ = (σ a - a) * (σ π) ^ k + a * ((π + u) ^ k - π ^ k) := by rw [hσπ]
      rw [hrew]
      refine lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_nonarch _ _) (max_lt ?_ ?_)
      · rw [OMA.S_mo_374116_proof.sn_mul, OMA.S_mo_374116_proof.sn_pow,
          ← spectralNorm_eq_of_equiv σ, ← hu_sn]
        have h1 : spectralNorm ℚ_[p] K (σ a - a) < 1 := hgal_sub_lt σ a ha_sn.le
        nlinarith [hu_pos]
      · rw [OMA.S_mo_374116_proof.sn_mul, ha_sn, one_mul]
        have hbinom : (π + u) ^ k - π ^ k =
            ∑ j ∈ (Finset.range (k + 1)).erase 0, (k.choose j : K) * π ^ (k - j) * u ^ j := by
          rw [add_comm, add_pow]
          have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0]
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hbinom]
        refine OMA.S_mo_374116_proof.sn_sum_lt _ _ (spectralNorm ℚ_[p] K u) hu_pos ?_
        intro j hj
        have hj_mem : j ∈ Finset.range (k + 1) := Finset.mem_of_mem_erase hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
        rw [OMA.S_mo_374116_proof.sn_mul, OMA.S_mo_374116_proof.sn_mul,
          OMA.S_mo_374116_proof.sn_pow, OMA.S_mo_374116_proof.sn_pow, hu_sn, ← pow_mul,
          mul_assoc, ← pow_add]
        have hcoeff : spectralNorm ℚ_[p] K ((k.choose j : ℕ) : K) ≤ 1 :=
          OMA.S_mo_374116_proof.sn_natCast_le_one (k.choose j)
        have hexp_gt : k < (k - j) + k * j := by
          have : 2 * j ≤ k * j := Nat.mul_le_mul_right j hk_ge2
          omega
        have hpow_lt : spectralNorm ℚ_[p] K π ^ ((k - j) + k * j) < spectralNorm ℚ_[p] K π ^ k :=
          pow_lt_pow_right_of_lt_one₀ hvπ_pos hvπ_lt hexp_gt
        calc spectralNorm ℚ_[p] K ((k.choose j : ℕ) : K) *
              spectralNorm ℚ_[p] K π ^ (k - j + k * j)
            ≤ 1 * spectralNorm ℚ_[p] K π ^ (k - j + k * j) :=
              mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hvπ_pos.le _)
          _ = spectralNorm ℚ_[p] K π ^ (k - j + k * j) := one_mul _
          _ < spectralNorm ℚ_[p] K π ^ k := hpow_lt
    have hind : ∀ r : ℕ,
        spectralNorm ℚ_[p] K ((σ ^ r) π - π - (r : K) * u) < spectralNorm ℚ_[p] K u := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero, AlgEquiv.one_apply, sub_self, Nat.cast_zero, zero_mul,
          spectralNorm_zero]
        exact hu_pos
      | succ r ih =>
        have hstep : (σ ^ (r + 1)) π - π - ((r + 1 : ℕ) : K) * u =
            σ ((σ ^ r) π - π - (r : K) * u) + (r : K) * (σ u - u) := by
          have hpow_app : (σ ^ (r + 1)) π = σ ((σ ^ r) π) := by
            rw [pow_succ']
            rfl
          have hnat : σ ((r : K)) = (r : K) := map_natCast σ r
          rw [hpow_app, map_sub, map_sub, map_mul, hnat]
          push_cast
          dsimp only [u]
          ring
        rw [hstep]
        refine lt_of_le_of_lt (OMA.S_mo_374116_proof.sn_nonarch _ _) (max_lt ?_ ?_)
        · rw [← spectralNorm_eq_of_equiv σ]
          exact ih
        · rw [OMA.S_mo_374116_proof.sn_mul]
          have hnat : spectralNorm ℚ_[p] K (r : K) ≤ 1 :=
            OMA.S_mo_374116_proof.sn_natCast_le_one r
          calc spectralNorm ℚ_[p] K (r : K) * spectralNorm ℚ_[p] K (σ u - u)
              ≤ 1 * spectralNorm ℚ_[p] K (σ u - u) :=
                mul_le_mul_of_nonneg_right hnat (spectralNorm_nonneg _)
            _ = spectralNorm ℚ_[p] K (σ u - u) := one_mul _
            _ < spectralNorm ℚ_[p] K u := hσu_lt
    have hσq : σ ^ q = 1 := by
      apply eGal.injective
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      ext <;> simp
    have hq_lt := hind q
    rw [hσq, AlgEquiv.one_apply, sub_self, zero_sub, OMA.S_mo_374116_proof.sn_neg,
      OMA.S_mo_374116_proof.sn_mul] at hq_lt
    have hq_sn : spectralNorm ℚ_[p] K (q : K) = 1 := by
      have hcast : (q : K) = algebraMap ℚ_[p] K (q : ℚ_[p]) := by simp
      rw [hcast, spectralNorm_extends]
      exact OMA.S_mo_374116_proof.padic_norm_prime_ne hqp
    rw [hq_sn, one_mul] at hq_lt
    exact lt_irrefl _ hq_lt
  have hcyc_gal : IsCyclic (K ≃ₐ[ℚ_[p]] K) := isCyclic_of_injective θ hθ_inj
  have hcyc_prod : IsCyclic (Multiplicative (ZMod q × ZMod q)) :=
    isCyclic_of_surjective eGal eGal.surjective
  exact OMA.S_mo_374116_proof.not_cyclic_zmod_prod q hcyc_prod
