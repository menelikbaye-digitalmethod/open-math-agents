import OMAStatements.S_mo_417959

open OMA.S_mo_417959
open scoped BigOperators

namespace Mo417959Proof

private noncomputable def toFinsupp {N : ℕ} (f : Fin N → ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

@[simp]
private lemma toFinsupp_apply {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    toFinsupp f i = f i := rfl

private lemma toFinsupp_injective {N : ℕ} : Function.Injective (@toFinsupp N) :=
  Finsupp.equivFunOnFinite.symm.injective

private lemma toFinsupp_comp_perm {N : ℕ} (f : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    toFinsupp (fun i => f (σ i)) = (toFinsupp f).equivMapDomain σ.symm := by
  ext i
  simp [toFinsupp, Finsupp.equivMapDomain_apply]

private lemma eval_smul_real {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (c • P) = c * MvPolynomial.eval x P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma pderiv_smul_real {N : ℕ} (i : Fin N) (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv i (c • P) = c • MvPolynomial.pderiv i P := by
  rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
    add_zero, MvPolynomial.smul_eq_C_mul, smul_eq_mul]

/-! ### Section 1: Partitions, sorting, orbits, and monomial symmetric polynomials -/

private noncomputable def orbit {N : ℕ} (lam : Fin N → ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).image
    (fun (σ : Equiv.Perm (Fin N)) => toFinsupp (fun i => lam (σ i)))

private lemma monomialSym_eq_sum_orbit {N : ℕ} (lam : Fin N → ℕ) :
    monomialSym lam = ∑ β ∈ orbit lam, MvPolynomial.monomial β (1 : ℝ) := rfl

private lemma mem_orbit_iff {N : ℕ} (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    β ∈ orbit lam ↔ ∃ σ : Equiv.Perm (Fin N), toFinsupp (fun i => lam (σ i)) = β := by
  simp [orbit]

private lemma toFinsupp_mem_orbit {N : ℕ} (lam : Fin N → ℕ) :
    toFinsupp lam ∈ orbit lam :=
  (mem_orbit_iff lam _).2 ⟨1, rfl⟩

private lemma orbit_perm_closed {N : ℕ} {lam : Fin N → ℕ} {β : Fin N →₀ ℕ}
    (hβ : β ∈ orbit lam) (τ : Equiv.Perm (Fin N)) :
    toFinsupp (fun i => β (τ i)) ∈ orbit lam := by
  rcases (mem_orbit_iff lam β).1 hβ with ⟨σ, rfl⟩
  exact (mem_orbit_iff lam _).2 ⟨τ.trans σ, by ext i; simp⟩

private def sortPerm {N : ℕ} (β : Fin N → ℕ) : Equiv.Perm (Fin N) :=
  Fin.revPerm.trans (Tuple.sort β)

private def sortDesc {N : ℕ} (β : Fin N → ℕ) : Fin N → ℕ :=
  fun i => β (sortPerm β i)

private lemma isPartition_sortDesc {N : ℕ} (β : Fin N → ℕ) : IsPartition (sortDesc β) := by
  intro i j hij
  exact Tuple.monotone_sort β (Fin.rev_le_rev.2 hij)

private lemma toFinsupp_mem_orbit_sortDesc {N : ℕ} (β : Fin N → ℕ) :
    toFinsupp β ∈ orbit (sortDesc β) := by
  rw [mem_orbit_iff]
  refine ⟨(sortPerm β).symm, ?_⟩
  ext i
  simp [sortDesc]

private lemma card_filter_le_iff {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (c : ℕ) (i : Fin N) :
    c ≤ μ i ↔ (i : ℕ) < (Finset.univ.filter (fun j : Fin N => c ≤ μ j)).card := by
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ)) ⊆
        Finset.univ.filter (fun j : Fin N => c ≤ μ j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hi.trans (hμ (show j ≤ i from hj))
    have hcard : (Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ))).card = (i : ℕ) + 1 := by
      have : Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ)) = Finset.Iic i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      rw [this, Fin.card_Iic]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter (fun j : Fin N => c ≤ μ j) ⊆
        Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := Fin.le_def.2 (Nat.le_of_not_lt hge)
      exact hnot (hj.trans (hμ hij))
    have hcard : (Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ))).card = (i : ℕ) := by
      have : Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ)) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rw [this, Fin.card_Iio]
    have hle := Finset.card_le_card hsub
    omega

private lemma eq_of_isPartition_perm {N : ℕ} {μ ν : Fin N → ℕ}
    (hμ : IsPartition μ) (hν : IsPartition ν)
    (σ : Equiv.Perm (Fin N)) (h : ∀ i, μ i = ν (σ i)) : μ = ν := by
  funext i
  apply le_antisymm
  · have hcard : (Finset.univ.filter (fun j : Fin N => μ i ≤ μ j)).card =
        (Finset.univ.filter (fun j : Fin N => μ i ≤ ν j)).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← h j]
      · intro j₁ _ j₂ _ heq; exact σ.injective heq
      · intro k hk
        refine ⟨σ.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [h] using hk
    rw [card_filter_le_iff hν (μ i) i, ← hcard, ← card_filter_le_iff hμ (μ i) i]
  · have hcard : (Finset.univ.filter (fun j : Fin N => ν i ≤ μ j)).card =
        (Finset.univ.filter (fun j : Fin N => ν i ≤ ν j)).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← h j]
      · intro j₁ _ j₂ _ heq; exact σ.injective heq
      · intro k hk
        refine ⟨σ.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [h] using hk
    rw [card_filter_le_iff hμ (ν i) i, hcard, ← card_filter_le_iff hν (ν i) i]

private lemma sortDesc_eq_of_mem_orbit {N : ℕ} {μ : Fin N → ℕ} {β : Fin N →₀ ℕ}
    (hμ : IsPartition μ) (hβ : β ∈ orbit μ) : sortDesc (fun i => β i) = μ := by
  rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
  apply eq_of_isPartition_perm (isPartition_sortDesc _) hμ ((sortPerm (fun i => μ (σ i))).trans σ)
  intro i
  simp [sortDesc]

private lemma mem_orbit_iff_sortDesc_eq {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (β : Fin N →₀ ℕ) : β ∈ orbit μ ↔ sortDesc (fun i => β i) = μ := by
  constructor
  · exact sortDesc_eq_of_mem_orbit hμ
  · intro h
    have hm := toFinsupp_mem_orbit_sortDesc (fun i => β i)
    rw [h] at hm
    convert hm using 1
    ext i; rfl

private lemma coeff_monomialSym {N : ℕ} (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    (monomialSym lam).coeff β = if β ∈ orbit lam then 1 else 0 := by
  rw [monomialSym_eq_sum_orbit, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : β ∈ orbit lam
  · rw [if_pos h, Finset.sum_eq_single β]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd h hnot
  · rw [if_neg h, Finset.sum_eq_zero]
    intro b hb
    have : b ≠ β := fun heq => h (heq ▸ hb)
    simp [this]

private lemma coeff_monomialSym_partition {N : ℕ} {μ ν : Fin N → ℕ}
    (hμ : IsPartition μ) (hν : IsPartition ν) :
    (monomialSym μ).coeff (toFinsupp ν) = if ν = μ then 1 else 0 := by
  have hsort : sortDesc (fun i => toFinsupp ν i) = ν :=
    sortDesc_eq_of_mem_orbit hν (toFinsupp_mem_orbit ν)
  simp only [coeff_monomialSym, mem_orbit_iff_sortDesc_eq hμ, hsort]

private lemma rename_monomialSym {N : ℕ} (lam : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (monomialSym lam) = monomialSym lam := by
  rw [monomialSym_eq_sum_orbit, map_sum]
  refine Finset.sum_bij (fun β _ => toFinsupp (fun i => β (σ.symm i))) ?_ ?_ ?_ ?_
  · intro β hβ
    exact orbit_perm_closed hβ σ.symm
  · intro β₁ _ β₂ _ heq
    ext i
    have := congrArg (fun f : Fin N →₀ ℕ => f (σ i)) heq
    simpa using this
  · intro γ hγ
    refine ⟨toFinsupp (fun i => γ (σ i)), orbit_perm_closed hγ σ, ?_⟩
    ext i; simp
  · intro β _
    rw [MvPolynomial.rename_monomial]
    apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl

private lemma coeff_rename_perm {N : ℕ} (F : MvPolynomial (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (β : Fin N →₀ ℕ) :
    (MvPolynomial.rename σ F).coeff (toFinsupp (fun i => β (σ.symm i))) = F.coeff β := by
  have hmap : toFinsupp (fun i => β (σ.symm i)) = Finsupp.mapDomain σ β := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  rw [hmap]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective F β

/-! ### Section 2: Dominance order, b(λ), b(λ'), and strict monotonicity of eigenvalues -/

private lemma dominates_refl {N : ℕ} (lam : Fin N → ℕ) : Dominates lam lam :=
  ⟨rfl, fun _ => le_rfl⟩

private lemma dominates_trans {N : ℕ} {a b c : Fin N → ℕ}
    (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c :=
  ⟨hab.1.trans hbc.1, fun k => (hab.2 k).trans (hbc.2 k)⟩

private def prefixSum {N : ℕ} (f : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin N, if (i : ℕ) < k then f i else 0

private def domWeight {N : ℕ} (f : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, prefixSum f k

private lemma prefixSum_zero {N : ℕ} (f : Fin N → ℕ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_ge {N : ℕ} (f : Fin N → ℕ) {k : ℕ} (hk : N ≤ k) :
    prefixSum f k = ∑ i : Fin N, f i := by
  simp only [prefixSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (lt_of_lt_of_le i.isLt hk)]

private lemma prefixSum_succ {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    prefixSum f ((i : ℕ) + 1) = prefixSum f (i : ℕ) + f i := by
  simp only [prefixSum]
  have h : ∀ j : Fin N,
      (if (j : ℕ) < (i : ℕ) + 1 then f j else 0) =
      (if (j : ℕ) < (i : ℕ) then f j else 0) + (if j = i then f j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
      have hiff : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by omega
      simp [hji, hiff]
  simp_rw [h, Finset.sum_add_distrib]
  simp

private lemma domWeight_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (h : Dominates μ lam) : domWeight μ ≤ domWeight lam :=
  Finset.sum_le_sum fun k _ => h.2 k

private lemma domWeight_lt_of_dominates_ne {N : ℕ} {μ lam : Fin N → ℕ}
    (h : Dominates μ lam) (hne : μ ≠ lam) : domWeight μ < domWeight lam := by
  have hall : ∀ k ∈ Finset.range N, prefixSum μ k ≤ prefixSum lam k := fun k _ => h.2 k
  suffices hex : ∃ k ∈ Finset.range N, prefixSum μ k < prefixSum lam k by
    exact Finset.sum_lt_sum hall hex
  by_contra hno
  push_neg at hno
  have heq_lt : ∀ k : ℕ, k ≤ N → prefixSum μ k = prefixSum lam k := by
    intro k hk
    by_cases hlt : k < N
    · exact le_antisymm (h.2 k) (hno k (Finset.mem_range.2 hlt))
    · have hkN : k = N := by omega
      subst hkN
      rw [prefixSum_ge μ le_rfl, prefixSum_ge lam le_rfl, h.1]
  apply hne
  funext i
  have h1 := heq_lt (i : ℕ) (le_of_lt i.isLt)
  have h2 := heq_lt ((i : ℕ) + 1) i.isLt
  rw [prefixSum_succ, prefixSum_succ] at h2
  omega

private lemma domWeight_eq_linear {N : ℕ} (f : Fin N → ℕ) :
    (domWeight f : ℝ) =
      ((N : ℝ) - 1) * (∑ i : Fin N, (f i : ℝ)) - (partitionB f : ℝ) := by
  have hnat : domWeight f + partitionB f = ∑ i : Fin N, (N - 1) * f i := by
    simp only [domWeight, prefixSum, partitionB]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N,
        (∑ k ∈ Finset.range N, if (i : ℕ) < k then f i else 0) = (N - 1 - (i : ℕ)) * f i := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hf : (Finset.range N).filter (fun k => (i : ℕ) < k) = Finset.Ioo (i : ℕ) N := by
        ext k; simp [Finset.mem_Ioo, and_comm]
      rw [hf, Nat.card_Ioo]; omega
    simp_rw [hinner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt i.isLt
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  cases N with
  | zero => simp [domWeight, partitionB]
  | succ m =>
    have hcast : ((domWeight f + partitionB f : ℕ) : ℝ) =
        ((∑ i : Fin (m + 1), m * f i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    rw [← Finset.mul_sum] at hcast
    linarith

private lemma two_mul_partitionBConj {N : ℕ} (lam : Fin N → ℕ) :
    2 * partitionBConj lam = ∑ i : Fin N, lam i * (lam i - 1) := by
  simp only [partitionBConj]
  have hcard : ∀ k : ℕ,
      k * (Finset.univ.filter (fun i : Fin N => k < lam i)).card =
      ∑ i : Fin N, if k < lam i then k else 0 := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [hcard]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : lam i ≤ ∑ j : Fin N, lam j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hfilt : (Finset.range (∑ j : Fin N, lam j)).filter (fun k => k < lam i) =
      Finset.range (lam i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilt]
  have hsum : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ k => simp [Nat.add_sub_cancel]; ring
  exact hsum (lam i)

private lemma partitionBConj_cast {N : ℕ} (lam : Fin N → ℕ) :
    (partitionBConj lam : ℝ) =
      ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) - 1) / 2 := by
  have h2 := two_mul_partitionBConj lam
  have hcast : (2 : ℝ) * (partitionBConj lam : ℝ) =
      ∑ i : Fin N, ((lam i * (lam i - 1) : ℕ) : ℝ) := by
    have h1 : ((2 * partitionBConj lam : ℕ) : ℝ) =
        ((∑ i : Fin N, lam i * (lam i - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ i : Fin N, ((lam i * (lam i - 1) : ℕ) : ℝ) =
      (lam i : ℝ) * ((lam i : ℝ) - 1) := by
    intro i
    cases h : lam i with
    | zero => simp
    | succ k => push_cast; ring
  have h2r : 2 * (partitionBConj lam : ℝ) =
      ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) - 1) := by
    rw [hcast]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [← Finset.sum_div]
  linarith

private lemma sum_sq_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (hμ : IsPartition μ) (hlam : IsPartition lam) (hdom : Dominates μ lam) :
    ∑ i : Fin N, (μ i : ℝ) ^ 2 ≤ ∑ i : Fin N, (lam i : ℝ) ^ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    let w : Fin (m + 1) → ℝ := fun i => (lam i : ℝ) + (μ i : ℝ)
    let d : Fin (m + 1) → ℝ := fun i => (lam i : ℝ) - (μ i : ℝ)
    have hsum_d : ∑ i : Fin (m + 1), d i = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin (m + 1), (μ i : ℝ)) = ∑ i : Fin (m + 1), (lam i : ℝ) := by
        exact_mod_cast hdom.1
      linarith
    let wNat : ℕ → ℝ := fun k => if hk : k < m + 1 then w ⟨k, hk⟩ else 0
    have habel : ∑ i : Fin (m + 1), w i * d i =
        ∑ k ∈ Finset.range m,
          (wNat k - wNat (k + 1)) *
            (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0) := by
      have hrhs :
          (∑ k ∈ Finset.range m,
            (wNat k - wNat (k + 1)) *
              (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0)) =
          ∑ i : Fin (m + 1),
            (∑ k ∈ Finset.range m,
              if (i : ℕ) < k + 1 then (wNat k - wNat (k + 1)) else 0) * d i := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hrhs]
      have htele : ∀ i : Fin (m + 1),
          (∑ k ∈ Finset.range m,
            if (i : ℕ) < k + 1 then (wNat k - wNat (k + 1)) else 0) =
          w i - w ⟨m, by omega⟩ := by
        intro i
        have hfilt : (Finset.range m).filter (fun k => (i : ℕ) < k + 1) =
            Finset.Ico (i : ℕ) m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfilt]
        have haux : ∀ a : ℕ, a ≤ m →
            ∑ k ∈ Finset.Ico a m, (wNat k - wNat (k + 1)) = wNat a - wNat m := by
          intro a ha
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
          induction t generalizing a with
          | zero =>
            have hma : a = m := by omega
            subst hma; simp
          | succ t ih =>
            have hlt : a < m := by omega
            rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (a + 1) (by omega) (by omega)]
            ring
        rw [haux (i : ℕ) (Nat.le_of_lt_succ i.isLt)]
        simp only [wNat, dif_pos i.isLt, dif_pos (Nat.lt_succ_self m), Fin.eta]
      simp_rw [htele, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d, mul_zero, sub_zero]
    have hnonneg : 0 ≤ ∑ i : Fin (m + 1), w i * d i := by
      rw [habel]
      refine Finset.sum_nonneg fun k hk => mul_nonneg ?_ ?_
      · have hklt : k < m := Finset.mem_range.1 hk
        have hle : (⟨k, by omega⟩ : Fin (m + 1)) ≤ ⟨k + 1, by omega⟩ := by
          simp [Fin.le_def]
        have h1 : (lam ⟨k + 1, by omega⟩ : ℝ) ≤ lam ⟨k, by omega⟩ := by
          exact_mod_cast hlam hle
        have h2 : (μ ⟨k + 1, by omega⟩ : ℝ) ≤ μ ⟨k, by omega⟩ := by
          exact_mod_cast hμ hle
        have hwk : wNat k = w ⟨k, by omega⟩ := dif_pos (by omega)
        have hwk1 : wNat (k + 1) = w ⟨k + 1, by omega⟩ := dif_pos (by omega)
        rw [hwk, hwk1]; simp only [w]; linarith
      · have hle : (prefixSum μ (k + 1) : ℝ) ≤ (prefixSum lam (k + 1) : ℝ) := by
          exact_mod_cast hdom.2 (k + 1)
        have hdiff : (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0) =
            (prefixSum lam (k + 1) : ℝ) - (prefixSum μ (k + 1) : ℝ) := by
          simp only [prefixSum, d]
          push_cast
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        linarith
    have hsq : ∑ i : Fin (m + 1), w i * d i =
        (∑ i : Fin (m + 1), (lam i : ℝ) ^ 2) - ∑ i : Fin (m + 1), (μ i : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, d]; ring
    linarith

private lemma partitionBConj_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (hμ : IsPartition μ) (hlam : IsPartition lam) (hdom : Dominates μ lam) :
    (partitionBConj μ : ℝ) ≤ (partitionBConj lam : ℝ) := by
  rw [partitionBConj_cast, partitionBConj_cast]
  have hsq := sum_sq_le_of_dominates hμ hlam hdom
  have hsum : (∑ i : Fin N, (μ i : ℝ)) = ∑ i : Fin N, (lam i : ℝ) := by
    exact_mod_cast hdom.1
  have hrew : ∀ f : Fin N → ℕ,
      ∑ i : Fin N, (f i : ℝ) * ((f i : ℝ) - 1) / 2 =
      ((∑ i : Fin N, (f i : ℝ) ^ 2) - ∑ i : Fin N, (f i : ℝ)) / 2 := by
    intro f
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, hrew]
  linarith

private lemma jackEigenvalue_eq_domWeight {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) :
    jackEigenvalue α lam = α * (partitionBConj lam : ℝ) + (domWeight lam : ℝ) := by
  rw [jackEigenvalue, domWeight_eq_linear]
  ring

private lemma jackEigenvalue_lt_of_dominates {N : ℕ} {α : ℝ} (hα : 0 < α)
    {μ lam : Fin N → ℕ} (hμ : IsPartition μ) (hlam : IsPartition lam)
    (hdom : Dominates μ lam) (hne : μ ≠ lam) :
    jackEigenvalue α μ < jackEigenvalue α lam := by
  rw [jackEigenvalue_eq_domWeight, jackEigenvalue_eq_domWeight]
  have h1 : (partitionBConj μ : ℝ) ≤ (partitionBConj lam : ℝ) :=
    partitionBConj_le_of_dominates hμ hlam hdom
  have h2 : (domWeight μ : ℝ) < (domWeight lam : ℝ) := by
    exact_mod_cast domWeight_lt_of_dominates_ne hdom hne
  nlinarith

/-! ### Section 3: Variational characterization of prefix sums and pinch dominance -/

private lemma sum_subset_le_prefixSum {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (A : Finset (Fin N)) :
    ∑ i ∈ A, μ i ≤ prefixSum μ A.card := by
  let k := A.card
  let I : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)
  have hI_sum : ∑ i ∈ I, μ i = prefixSum μ k := by
    simp [I, prefixSum, Finset.sum_filter]
  rw [← hI_sum]
  by_cases hempty : (A \ I).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hempty
    have hklt : k < N := by
      have haI : a₀ ∉ I := (Finset.mem_sdiff.1 ha₀).2
      have hge : k ≤ (a₀ : ℕ) := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haI
        exact haI
      exact lt_of_le_of_lt hge a₀.isLt
    have hI_card : I.card = k := by
      have : I = Finset.Iio ⟨k, hklt⟩ := by ext j; simp [I, Fin.lt_def]
      rw [this, Fin.card_Iio]
    have hcard_eq : (A \ I).card = (I \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A I
      have h2 := Finset.card_sdiff_add_card_inter I A
      rw [Finset.inter_comm] at h2
      omega
    let pivot : Fin N := ⟨k, hklt⟩
    have hleft : ∑ a ∈ A \ I, μ a ≤ (A \ I).card * μ pivot := by
      calc ∑ a ∈ A \ I, μ a ≤ ∑ _a ∈ A \ I, μ pivot := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haI : a ∉ I := (Finset.mem_sdiff.1 ha).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haI
            exact hμ (show pivot ≤ a from haI)
        _ = (A \ I).card * μ pivot := by simp
    have hright : (I \ A).card * μ pivot ≤ ∑ b ∈ I \ A, μ b := by
      calc (I \ A).card * μ pivot = ∑ _b ∈ I \ A, μ pivot := by simp
        _ ≤ ∑ b ∈ I \ A, μ b := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbI : b ∈ I := (Finset.mem_sdiff.1 hb).1
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hbI
            exact hμ (show b ≤ pivot from le_of_lt hbI)
    have hA_split : ∑ i ∈ A, μ i = (∑ i ∈ A \ I, μ i) + ∑ i ∈ A ∩ I, μ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A I), Finset.sdiff_union_inter]
    have hI_split : ∑ i ∈ I, μ i = (∑ i ∈ I \ A, μ i) + ∑ i ∈ I ∩ A, μ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I A), Finset.sdiff_union_inter]
    rw [hA_split, hI_split, Finset.inter_comm I A]
    rw [hcard_eq] at hleft
    omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact Finset.sum_le_sum_of_subset hempty

private noncomputable def pinch {N : ℕ} (β : Fin N →₀ ℕ) (i j : Fin N) (k : ℕ) : Fin N →₀ ℕ :=
  toFinsupp (fun r =>
    if r = i then max (β i) (β j) - k
    else if r = j then min (β i) (β j) + k
    else β r)

private lemma dominates_sortDesc_pinch {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    {β : Fin N →₀ ℕ} (hβ : β ∈ orbit μ) {i j : Fin N} (hij : i ≠ j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ max (β i) (β j) - min (β i) (β j)) :
    Dominates (sortDesc (fun r => pinch β i j k r)) μ ∧
    sortDesc (fun r => pinch β i j k r) ≠ μ := by
  let γ : Fin N → ℕ := fun r => pinch β i j k r
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  have hba : b ≤ a := min_le_max
  have hka : k ≤ a := by omega
  have hab_sum : a + b = β i + β j := max_add_min (β i) (β j)
  have hγi : γ i = a - k := by simp [γ, pinch, a]
  have hγj : γ j = b + k := by simp [γ, pinch, hij.symm, b]
  have hγother : ∀ r, r ≠ i → r ≠ j → γ r = β r := by
    intro r hri hrj; simp [γ, pinch, hri, hrj]
  rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, hσ⟩
  have hβ_eq : ∀ r, β r = μ (σ r) := fun r => by rw [← hσ]; rfl
  have hsum_γ_β : ∑ r : Fin N, γ r = ∑ r : Fin N, β r := by
    have hsplit : ∀ f : Fin N → ℕ,
        ∑ r : Fin N, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
      intro f
      have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
      ring
    rw [hsplit γ, hsplit β, hγi, hγj]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, γ r =
        ∑ r ∈ (Finset.univ.erase i).erase j, β r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
      have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      exact hγother r hri hrj
    rw [hrest]; omega
  have hsum_β_μ : ∑ r : Fin N, β r = ∑ r : Fin N, μ r := by
    simp_rw [hβ_eq]
    exact Equiv.sum_comp σ μ
  have hsum_sort : ∑ r : Fin N, sortDesc γ r = ∑ r : Fin N, μ r := by
    have h1 : ∑ r : Fin N, sortDesc γ r = ∑ r : Fin N, γ r :=
      Equiv.sum_comp (sortPerm γ) γ
    omega
  have hpref : ∀ m : ℕ, prefixSum (sortDesc γ) m ≤ prefixSum μ m := by
    intro m
    let I : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => (r : ℕ) < m)
    let A : Finset (Fin N) := I.image (sortPerm γ)
    have hcard_A : A.card = I.card := Finset.card_image_of_injective I (sortPerm γ).injective
    have hI_le : I.card ≤ m := by
      calc I.card ≤ (Finset.range m).card := by
            refine Finset.card_le_card_of_injOn (fun r : Fin N => (r : ℕ)) ?_ ?_
            · intro r hr
              simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_range.2 hr
            · intro r₁ _ r₂ _ heq; exact Fin.ext heq
        _ = m := Finset.card_range m
    have hsum_A : prefixSum (sortDesc γ) m = ∑ r ∈ A, γ r := by
      simp only [prefixSum, ← Finset.sum_filter]
      change ∑ r ∈ I, γ (sortPerm γ r) = ∑ r ∈ I.image (sortPerm γ), γ r
      rw [Finset.sum_image (fun x _ y _ h => (sortPerm γ).injective h)]
    rw [hsum_A]
    have hbound : ∃ B : Finset (Fin N), B.card = A.card ∧ ∑ r ∈ A, γ r ≤ ∑ r ∈ B, β r := by
      by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
      · refine ⟨A, rfl, le_of_eq ?_⟩
        have hsplit : ∀ f : Fin N → ℕ,
            ∑ r ∈ A, f r = f i + f j + ∑ r ∈ (A.erase i).erase j, f r := by
          intro f
          have hj' : j ∈ A.erase i := Finset.mem_erase.2 ⟨hij.symm, hjA⟩
          rw [← Finset.add_sum_erase _ _ hiA, ← Finset.add_sum_erase _ _ hj']
          ring
        rw [hsplit γ, hsplit β, hγi, hγj]
        have hrest : ∑ r ∈ (A.erase i).erase j, γ r = ∑ r ∈ (A.erase i).erase j, β r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          exact hγother r (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1 (Finset.mem_erase.1 hr).1
        rw [hrest]; omega
      · by_cases hmax : β i ≥ β j
        · refine ⟨A, rfl, ?_⟩
          refine Finset.sum_le_sum fun r hr => ?_
          by_cases hri : r = i
          · rw [hri, hγi]; have : a = β i := max_eq_left hmax; omega
          · have hrj : r ≠ j := fun h => hjA (h ▸ hr)
            rw [hγother r hri hrj]
        · refine ⟨insert j (A.erase i), ?_, ?_⟩
          · have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiA]
            have : 0 < A.card := Finset.card_pos.2 ⟨i, hiA⟩
            omega
          · have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
            rw [← Finset.add_sum_erase _ _ hiA, Finset.sum_insert hj_not]
            have hrest : ∑ r ∈ A.erase i, γ r = ∑ r ∈ A.erase i, β r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hri : r ≠ i := (Finset.mem_erase.1 hr).1
              have hrj : r ≠ j := fun h => hjA (h ▸ Finset.mem_of_mem_erase hr)
              exact hγother r hri hrj
            rw [hrest, hγi]
            have : a = β j := max_eq_right (le_of_not_ge hmax)
            omega
      · by_cases hmax : β j ≥ β i
        · refine ⟨A, rfl, ?_⟩
          refine Finset.sum_le_sum fun r hr => ?_
          by_cases hrj : r = j
          · rw [hrj, hγj]; have : a = β j := max_eq_right hmax; omega
          · have hri : r ≠ i := fun h => hiA (h ▸ hr)
            rw [hγother r hri hrj]
        · refine ⟨insert i (A.erase j), ?_, ?_⟩
          · have hi_not : i ∉ A.erase j := fun h => hiA (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hjA]
            have : 0 < A.card := Finset.card_pos.2 ⟨j, hjA⟩
            omega
          · have hi_not : i ∉ A.erase j := fun h => hiA (Finset.mem_of_mem_erase h)
            rw [← Finset.add_sum_erase _ _ hjA, Finset.sum_insert hi_not]
            have hrest : ∑ r ∈ A.erase j, γ r = ∑ r ∈ A.erase j, β r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
              have hri : r ≠ i := fun h => hiA (h ▸ Finset.mem_of_mem_erase hr)
              exact hγother r hri hrj
            rw [hrest, hγj]
            have : a = β i := max_eq_left (le_of_not_ge hmax)
            omega
      · refine ⟨A, rfl, le_of_eq ?_⟩
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := fun h => hiA (h ▸ hr)
        have hrj : r ≠ j := fun h => hjA (h ▸ hr)
        exact hγother r hri hrj
    rcases hbound with ⟨B, hBcard, hAB⟩
    have hB_img : ∑ r ∈ B, β r = ∑ r ∈ B.image σ, μ r := by
      simp_rw [hβ_eq]
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
    have hB_le := sum_subset_le_prefixSum hμ (B.image σ)
    have hcard_img : (B.image σ).card = I.card := by
      rw [Finset.card_image_of_injective B σ.injective, hBcard, hcard_A]
    have hmono : prefixSum μ I.card ≤ prefixSum μ m := by
      simp only [prefixSum]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hI_le) h2
      · exact Nat.zero_le _
      · exact le_rfl
    rw [hcard_img] at hB_le
    omega
  refine ⟨⟨hsum_sort, hpref⟩, ?_⟩
  intro heq
  have hsq_eq : ∑ r : Fin N, (γ r) ^ 2 = ∑ r : Fin N, (β r) ^ 2 := by
    have h1 : ∑ r : Fin N, (sortDesc γ r) ^ 2 = ∑ r : Fin N, (γ r) ^ 2 :=
      Equiv.sum_comp (sortPerm γ) (fun r => (γ r) ^ 2)
    have h2 : ∑ r : Fin N, (β r) ^ 2 = ∑ r : Fin N, (μ r) ^ 2 := by
      simp_rw [hβ_eq]
      exact Equiv.sum_comp σ (fun r => (μ r) ^ 2)
    rw [heq] at h1
    omega
  have hsplit : ∀ f : Fin N → ℕ,
      ∑ r : Fin N, (f r) ^ 2 = (f i) ^ 2 + (f j) ^ 2 + ∑ r ∈ (Finset.univ.erase i).erase j, (f r) ^ 2 := by
    intro f
    have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
    ring
  rw [hsplit γ, hsplit β, hγi, hγj] at hsq_eq
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (γ r) ^ 2 =
      ∑ r ∈ (Finset.univ.erase i).erase j, (β r) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hγother r (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1 (Finset.mem_erase.1 hr).1]
  have hab_sq : a ^ 2 + b ^ 2 = (β i) ^ 2 + (β j) ^ 2 := by
    rcases le_total (β i) (β j) with h | h
    · simp [a, b, max_eq_right h, min_eq_left h, add_comm]
    · simp [a, b, max_eq_left h, min_eq_right h]
  have h2 : (a - k) ^ 2 + (b + k) ^ 2 = a ^ 2 + b ^ 2 := by omega
  have h2z : ((a - k : ℕ) : ℤ) ^ 2 + ((b + k : ℕ) : ℤ) ^ 2 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    exact_mod_cast h2
  have hsub : ((a - k : ℕ) : ℤ) = (a : ℤ) - (k : ℤ) := Nat.cast_sub hka
  rw [hsub] at h2z
  push_cast at h2z
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hdiffz : (k : ℤ) + 1 ≤ (a : ℤ) - (b : ℤ) := by
    have : k + 1 + b ≤ a := by omega
    omega
  nlinarith

/-! ### Section 4: Polynomial action of D(α) on monomial symmetric polynomials -/

private lemma eval_pderiv_monomial {N : ℕ} (β : Fin N →₀ ℕ) (i : Fin N) (x : Fin N → ℝ) :
    x i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial β (1 : ℝ))) =
      (β i : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℝ)) := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h0 : β i = 0
  · simp [h0]
  · let β₁ : Fin N →₀ ℕ := β - Finsupp.single i 1
    change x i * MvPolynomial.eval x (MvPolynomial.monomial β₁ (1 * (β i : ℝ))) = _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset β₁ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [one_mul]
    have hprod : x i * ∏ r : Fin N, x r ^ β₁ r = ∏ r : Fin N, x r ^ β r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ r ∈ Finset.univ.erase i, x r ^ β₁ r =
          ∏ r ∈ Finset.univ.erase i, x r ^ β r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.1 hr).1
        simp [β₁, Finsupp.single_apply, hri.symm]
      rw [hrest, ← mul_assoc]
      congr 1
      have hi1 : β₁ i = β i - 1 := by simp [β₁]
      rw [hi1, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    calc x i * ((β i : ℝ) * ∏ r : Fin N, x r ^ β₁ r)
        = (β i : ℝ) * (x i * ∏ r : Fin N, x r ^ β₁ r) := by ring
      _ = (β i : ℝ) * ∏ r : Fin N, x r ^ β r := by rw [hprod]

private lemma eval_pderiv_pderiv_monomial {N : ℕ} (β : Fin N →₀ ℕ) (i : Fin N) (x : Fin N → ℝ) :
    (x i) ^ 2 *
        MvPolynomial.eval x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.monomial β (1 : ℝ)))) =
      (β i : ℝ) * ((β i : ℝ) - 1) * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℝ)) := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  by_cases hlt : β i < 2
  · have hcases : β i = 0 ∨ β i = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hge : 2 ≤ β i := by omega
    let β₁ : Fin N →₀ ℕ := β - Finsupp.single i 1
    let β₂ : Fin N →₀ ℕ := β₁ - Finsupp.single i 1
    change (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.monomial β₂ (1 * (β i : ℝ) * (β₁ i : ℝ))) = _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset β₂ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [one_mul]
    have hsub1 : β₁ i = β i - 1 := by simp [β₁]
    have hsub2 : β₂ i = β i - 2 := by simp [β₂, β₁]; omega
    have hprod : (x i) ^ 2 * ∏ r : Fin N, x r ^ β₂ r = ∏ r : Fin N, x r ^ β r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ r ∈ Finset.univ.erase i, x r ^ β₂ r =
          ∏ r ∈ Finset.univ.erase i, x r ^ β r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.1 hr).1
        simp [β₂, β₁, Finsupp.single_apply, hri.symm]
      rw [hrest, ← mul_assoc, hsub2]
      congr 1
      rw [← pow_add]
      congr 1
      omega
    have hcast : (β₁ i : ℝ) = (β i : ℝ) - 1 := by
      rw [hsub1, Nat.cast_sub (by omega)]; simp
    rw [hcast]
    calc (x i) ^ 2 * ((β i : ℝ) * ((β i : ℝ) - 1) * ∏ r : Fin N, x r ^ β₂ r)
        = (β i : ℝ) * ((β i : ℝ) - 1) * ((x i) ^ 2 * ∏ r : Fin N, x r ^ β₂ r) := by ring
      _ = (β i : ℝ) * ((β i : ℝ) - 1) * ∏ r : Fin N, x r ^ β r := by rw [hprod]

private noncomputable def pairQ {N : ℕ} (i j : Fin N) (β : Fin N →₀ ℕ) :
    MvPolynomial (Fin N) ℝ :=
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  let β' := toFinsupp (fun r => β (Equiv.swap i j r))
  (a : ℝ) • (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1) +
  ((a : ℝ) - (b : ℝ)) • ∑ k ∈ Finset.Ioo 0 (a - b), MvPolynomial.monomial (pinch β i j k) 1

private lemma eval_pairQ_mul_sub {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (β : Fin N →₀ ℕ) (x : Fin N → ℝ) :
    (x i - x j) * MvPolynomial.eval x (pairQ i j β) =
      (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 +
          MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) -
      (x j) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 +
          MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) := by
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  let β' := toFinsupp (fun r => β (Equiv.swap i j r))
  let R : ℝ := ∏ r ∈ (Finset.univ.erase i).erase j, x r ^ β r
  have hmem_j : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hprod_factor : ∀ (γ : Fin N →₀ ℕ),
      (∀ r, r ≠ i → r ≠ j → γ r = β r) →
      MvPolynomial.eval x (MvPolynomial.monomial γ (1 : ℝ)) =
        x i ^ γ i * x j ^ γ j * R := by
    intro γ hγ
    rw [MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
    have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
    rw [hγ r hri hrj]
  have hpderiv_factor : ∀ (γ : Fin N →₀ ℕ),
      (∀ r, r ≠ i → r ≠ j → γ r = β r) →
      (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ (1 : ℝ))) =
        (γ i : ℝ) * x i ^ (γ i + 1) * x j ^ γ j * R ∧
      (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ (1 : ℝ))) =
        (γ j : ℝ) * x i ^ γ i * x j ^ (γ j + 1) * R := by
    intro γ hγ
    constructor
    · calc (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ 1))
          = x i * (x i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ 1))) := by ring
        _ = x i * ((γ i : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial γ 1)) := by
            rw [eval_pderiv_monomial]
        _ = (γ i : ℝ) * (x i * (x i ^ γ i * x j ^ γ j * R)) := by
            rw [hprod_factor γ hγ]; ring
        _ = (γ i : ℝ) * x i ^ (γ i + 1) * x j ^ γ j * R := by rw [pow_succ']; ring
    · calc (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ 1))
          = x j * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ 1))) := by ring
        _ = x j * ((γ j : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial γ 1)) := by
            rw [eval_pderiv_monomial]
        _ = (γ j : ℝ) * (x j * (x i ^ γ i * x j ^ γ j * R)) := by
            rw [hprod_factor γ hγ]; ring
        _ = (γ j : ℝ) * x i ^ γ i * x j ^ (γ j + 1) * R := by rw [pow_succ']; ring
  have hβ_other : ∀ r, r ≠ i → r ≠ j → β r = β r := fun _ _ _ => rfl
  have hβ'_other : ∀ r, r ≠ i → r ≠ j → β' r = β r := by
    intro r hri hrj; simp [β', Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hβ'_i : β' i = β j := by simp [β']
  have hβ'_j : β' j = β i := by simp [β']
  have hab_cases : (β i = a ∧ β j = b) ∨ (β i = b ∧ β j = a) := by
    rcases le_total (β j) (β i) with h | h
    · left; exact ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
    · right; exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  have hrhs_eq :
      (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1)) -
      (x j) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1)) =
      ((a : ℝ) * x i ^ (a + 1) * x j ^ b + (b : ℝ) * x i ^ (b + 1) * x j ^ a -
       (b : ℝ) * x i ^ a * x j ^ (b + 1) - (a : ℝ) * x i ^ b * x j ^ (a + 1)) * R := by
    rw [map_add, map_add, map_add, map_add, mul_add, mul_add]
    have h1 := hpderiv_factor β hβ_other
    have h2 := hpderiv_factor β' hβ'_other
    rw [h1.1, h1.2, h2.1, h2.2, hβ'_i, hβ'_j]
    rcases hab_cases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj]; ring
    · rw [hi, hj]; ring
  rw [hrhs_eq]
  have hlhs_eval : MvPolynomial.eval x (pairQ i j β) =
      ((a : ℝ) * (x i ^ a * x j ^ b + x i ^ b * x j ^ a) +
       ((a : ℝ) - (b : ℝ)) * ∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k)) * R := by
    simp only [pairQ, map_add, eval_smul_real, map_sum]
    have hβ_eval : MvPolynomial.eval x (MvPolynomial.monomial β 1) +
        MvPolynomial.eval x (MvPolynomial.monomial β' 1) =
        (x i ^ a * x j ^ b + x i ^ b * x j ^ a) * R := by
      rw [hprod_factor β hβ_other, hprod_factor β' hβ'_other, hβ'_i, hβ'_j]
      rcases hab_cases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]; ring
      · rw [hi, hj]; ring
    have hpinch_eval : ∑ k ∈ Finset.Ioo 0 (a - b),
        MvPolynomial.eval x (MvPolynomial.monomial (pinch β i j k) 1) =
        (∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k)) * R := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpo : ∀ r, r ≠ i → r ≠ j → pinch β i j k r = β r := by
        intro r hri hrj; simp [pinch, hri, hrj]
      rw [hprod_factor (pinch β i j k) hpo]
      simp [pinch, hij.symm, a, b]
    rw [hβ_eval, hpinch_eval]; ring
  rw [hlhs_eval, ← mul_assoc]
  congr 1
  have htele : (x i - x j) * ∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k) =
      if a = b then 0 else x i ^ a * x j ^ (b + 1) - x i ^ (b + 1) * x j ^ a := by
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg hab]
      have hba : b < a := lt_of_le_of_ne min_le_max (Ne.symm hab)
      have hsub_ge : 1 ≤ a - b := by omega
      have haux : ∀ m : ℕ, 1 ≤ m → m ≤ a - b →
          (x i - x j) * ∑ k ∈ Finset.Ico 1 m, x i ^ (a - k) * x j ^ (b + k) =
            x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - m) * x j ^ (b + m) := by
        intro m hm1 hle
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m =>
            have h1 : 1 ≤ m + 1 := by omega
            rw [Finset.sum_Ico_succ_top h1, mul_add, ih h1 (by omega)]
            have ha1 : a - (m + 1) + 1 = a + 1 - (m + 1) := by omega
            have ha2 : a - (m + 1) = a + 1 - (m + 1 + 1) := by omega
            have hb1 : b + (m + 1) + 1 = b + (m + 1 + 1) := by omega
            calc x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1)) * x j ^ (b + (m + 1)) +
                  (x i - x j) * (x i ^ (a - (m + 1)) * x j ^ (b + (m + 1)))
                = x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1)) * x j ^ (b + (m + 1)) +
                  (x i ^ (a - (m + 1) + 1) * x j ^ (b + (m + 1)) -
                   x i ^ (a - (m + 1)) * x j ^ (b + (m + 1) + 1)) := by
                    rw [pow_succ, pow_succ]; ring
              _ = x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1 + 1)) * x j ^ (b + (m + 1 + 1)) := by
                    rw [ha1, ha2, hb1]; ring
      have hIoo : Finset.Ioo 0 (a - b) = Finset.Ico 1 (a - b) := rfl
      rw [hIoo, haux (a - b) hsub_ge le_rfl]
      have h1 : a + 1 - (a - b) = b + 1 := by omega
      have h2 : b + (a - b) = a := by omega
      rw [h1, h2]
  rw [mul_add, mul_left_comm (x i - x j) ((a : ℝ) - (b : ℝ)), htele]
  by_cases hab : a = b
  · rw [if_pos hab, hab]; simp only [pow_succ]; ring
  · rw [if_neg hab]; simp only [pow_succ]; ring

private noncomputable def firstOrderPoly {N : ℕ} (μ : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ((1 : ℝ) / 4) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ, pairQ i j β

private noncomputable def DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  (α * (partitionBConj μ : ℝ)) • monomialSym μ + firstOrderPoly μ

private lemma eval_DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) (x : Fin N → ℝ)
    (hx : Function.Injective x) :
    laplaceBeltramiEval α (monomialSym μ) x = MvPolynomial.eval x (DPoly α μ) := by
  simp only [laplaceBeltramiEval, DPoly, map_add, eval_smul_real]
  congr 1
  · -- Second-order term
    rw [monomialSym_eq_sum_orbit]
    have hstep : ∀ i : Fin N,
        (x i) ^ 2 * MvPolynomial.eval x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i
            (∑ β ∈ orbit μ, MvPolynomial.monomial β (1 : ℝ)))) =
        ∑ β ∈ orbit μ, (β i : ℝ) * ((β i : ℝ) - 1) *
          MvPolynomial.eval x (MvPolynomial.monomial β 1) := by
      intro i
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => eval_pderiv_pderiv_monomial β i x
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
    have hsum_eq : ∑ i : Fin N, (μ (σ i) : ℝ) * ((μ (σ i) : ℝ) - 1) =
        2 * (partitionBConj μ : ℝ) := by
      rw [Equiv.sum_comp σ (fun i => (μ i : ℝ) * ((μ i : ℝ) - 1)), partitionBConj_cast]
      rw [← Finset.sum_div]; ring
    rw [← Finset.sum_mul]
    simp only [toFinsupp_apply]
    rw [hsum_eq]; ring
  · -- First-order term
    simp only [firstOrderPoly, eval_smul_real, map_sum]
    have hpair :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
        ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
            (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) := by
      have hswap :
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (-((x j) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) := by
        have h1 : ∀ f : Fin N → Fin N → ℝ,
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f j i := by
          intro f
          have her : ∀ (g : Fin N → Fin N → ℝ),
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
              ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then g i j else 0 := by
            intro g
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext j; simp [Finset.mem_erase]
          rw [her f, her (fun i j => f j i), Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [ne_comm]
        rw [h1 (fun i j => ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hneg : x j - x i = -(x i - x j) := by ring
        rw [hneg, div_neg]
      have hdouble :
          (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
              (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) := by
        rw [two_mul]
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hpair]
    have hinner : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
         (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j) =
        ((1 : ℝ) / 2) * ∑ β ∈ orbit μ, MvPolynomial.eval x (pairQ i j β) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
      have hne : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
      have hdouble_orb :
          (2 : ℝ) * ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
                     (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) =
          ∑ β ∈ orbit μ,
            ((x i) ^ 2 * MvPolynomial.eval x
              (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 +
                MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) -
             (x j) ^ 2 * MvPolynomial.eval x
              (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 +
                MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1))) := by
        have hswap_orb : ∀ f : (Fin N →₀ ℕ) → ℝ,
            ∑ β ∈ orbit μ, f (toFinsupp (fun r => β (Equiv.swap i j r))) = ∑ β ∈ orbit μ, f β := by
          intro f
          refine Finset.sum_bij (fun β _ => toFinsupp (fun r => β (Equiv.swap i j r))) ?_ ?_ ?_ ?_
          · intro β hβ; exact orbit_perm_closed hβ (Equiv.swap i j)
          · intro β₁ _ β₂ _ heq
            ext r
            have := congrArg (fun g : Fin N →₀ ℕ => g (Equiv.swap i j r)) heq
            simpa using this
          · intro γ hγ
            refine ⟨toFinsupp (fun r => γ (Equiv.swap i j r)), orbit_perm_closed hγ (Equiv.swap i j), ?_⟩
            ext r; simp
          · intro β _; rfl
        rw [monomialSym_eq_sum_orbit]
        simp only [map_sum, map_add, Finset.mul_sum, Finset.sum_sub_distrib, mul_add]
        simp only [Finset.sum_add_distrib]
        rw [hswap_orb (fun β => (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))),
            hswap_orb (fun β => (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial β 1)))]
        ring
      have hsumQ : ∑ β ∈ orbit μ, (x i - x j) * MvPolynomial.eval x (pairQ i j β) =
          (2 : ℝ) * ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
                     (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) := by
        rw [hdouble_orb]
        refine Finset.sum_congr rfl fun β _ => eval_pairQ_mul_sub hij β x
      rw [← Finset.mul_sum] at hsumQ
      field_simp [hne]
      linarith
    have hsum_eq :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
            (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) =
        ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
          MvPolynomial.eval x (pairQ i j β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => hinner i j hj
    rw [hsum_eq]; ring

private lemma rename_pairQ {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) (β : Fin N →₀ ℕ) :
    MvPolynomial.rename σ (pairQ i j β) =
      pairQ (σ i) (σ j) (toFinsupp (fun r => β (σ.symm r))) := by
  have hβσ_i : (toFinsupp (fun r => β (σ.symm r))) (σ i) = β i := by simp
  have hβσ_j : (toFinsupp (fun r => β (σ.symm r))) (σ j) = β j := by simp
  have hmap : ∀ γ : Fin N →₀ ℕ,
      Finsupp.mapDomain σ γ = toFinsupp (fun r => γ (σ.symm r)) := by
    intro γ; ext r; rw [Finsupp.mapDomain_equiv_apply]; rfl
  simp only [pairQ, map_add, map_smul, map_sum, MvPolynomial.rename_monomial, hβσ_i, hβσ_j]
  congr 1
  · congr 1
    congr 1
    · rw [hmap]
    · rw [hmap]
      apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
      ext r
      simp only [toFinsupp_apply]
      have hsw : Equiv.swap i j (σ.symm r) = σ.symm (Equiv.swap (σ i) (σ j) r) := by
        by_cases h1 : r = σ i
        · subst h1; simp
        · by_cases h2 : r = σ j
          · subst h2; simp
          · have h1' : σ.symm r ≠ i := fun h => h1 (by rw [← h]; simp)
            have h2' : σ.symm r ≠ j := fun h => h2 (by rw [← h]; simp)
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      rw [hsw]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmap]
    apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
    ext r
    simp only [pinch, toFinsupp_apply, hβσ_i, hβσ_j]
    have hi_iff : σ.symm r = i ↔ r = σ i := Equiv.symm_apply_eq σ
    have hj_iff : σ.symm r = j ↔ r = σ j := Equiv.symm_apply_eq σ
    simp only [hi_iff, hj_iff]

private lemma rename_DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (DPoly α μ) = DPoly α μ := by
  simp only [DPoly, firstOrderPoly, map_add, map_smul, rename_monomialSym]
  congr 2
  simp only [map_sum, rename_pairQ]
  refine Finset.sum_bij (fun i _ => σ i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => σ.injective h)
    (fun i' _ => ⟨σ.symm i', Finset.mem_univ _, by simp⟩) ?_
  intro i _
  refine Finset.sum_bij (fun j _ => σ j) ?_ (fun _ _ _ _ h => σ.injective h) ?_ ?_
  · intro j hj
    exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj).1 (σ.injective h), Finset.mem_univ _⟩
  · intro j' hj'
    refine ⟨σ.symm j', Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj').1 (by rw [← h]; simp),
      Finset.mem_univ _⟩, by simp⟩
  · intro j _
    refine Finset.sum_bij (fun β _ => toFinsupp (fun r => β (σ.symm r))) ?_ ?_ ?_ ?_
    · intro β hβ; exact orbit_perm_closed hβ σ.symm
    · intro β₁ _ β₂ _ heq
      ext r
      have := congrArg (fun g : Fin N →₀ ℕ => g (σ r)) heq
      simpa using this
    · intro γ hγ
      refine ⟨toFinsupp (fun r => γ (σ r)), orbit_perm_closed hγ σ, ?_⟩
      ext r; simp
    · intro β _; rfl

private lemma support_DPoly_dominates {N : ℕ} (α : ℝ) {μ : Fin N → ℕ} (hμ : IsPartition μ)
    {γ : Fin N →₀ ℕ} (hγ : γ ∈ (DPoly α μ).support) :
    Dominates (sortDesc (fun r => γ r)) μ := by
  have hnz : (DPoly α μ).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.1 hγ
  simp only [DPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul] at hnz
  by_cases h1 : (monomialSym μ).coeff γ ≠ 0
  · rw [coeff_monomialSym] at h1
    have horb : γ ∈ orbit μ := by by_contra h; simp [h] at h1
    rw [sortDesc_eq_of_mem_orbit hμ horb]
    exact dominates_refl μ
  · push_neg at h1
    rw [h1, mul_zero, zero_add] at hnz
    simp only [firstOrderPoly, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum] at hnz
    have hsum_nz : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
        (pairQ i j β).coeff γ) ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
    obtain ⟨j, hj, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨β, hβ, hβnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjnz
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    simp only [pairQ, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hβnz
    by_cases hγβ : β = γ
    · subst hγβ
      rw [sortDesc_eq_of_mem_orbit hμ hβ]
      exact dominates_refl μ
    · by_cases hγβ' : toFinsupp (fun r => β (Equiv.swap i j r)) = γ
      · rw [← hγβ', sortDesc_eq_of_mem_orbit hμ (orbit_perm_closed hβ (Equiv.swap i j))]
        exact dominates_refl μ
      · simp only [if_neg hγβ, if_neg hγβ', add_zero, mul_zero, zero_add] at hβnz
        have hknz : (∑ k ∈ Finset.Ioo 0 (max (β i) (β j) - min (β i) (β j)),
            if pinch β i j k = γ then (1 : ℝ) else 0) ≠ 0 := fun h => hβnz (by rw [h, mul_zero])
        obtain ⟨k, hk, hk1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hknz
        have hpeq : pinch β i j k = γ := by by_contra h; simp [h] at hk1
        subst hpeq
        simp only [Finset.mem_Ioo] at hk
        exact (dominates_sortDesc_pinch hμ hβ hij (by omega) (by omega)).1

private lemma coeff_DPoly_self {N : ℕ} (α : ℝ) {μ : Fin N → ℕ} (hμ : IsPartition μ) :
    (DPoly α μ).coeff (toFinsupp μ) = jackEigenvalue α μ := by
  rw [jackEigenvalue_eq_domWeight, DPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_smul,
    smul_eq_mul, coeff_monomialSym_partition hμ hμ, if_pos rfl, mul_one]
  congr 1
  simp only [firstOrderPoly, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
  have hpair_coeff : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      ∑ β ∈ orbit μ, (pairQ i j β).coeff (toFinsupp μ) = (2 : ℝ) * ((max (μ i) (μ j) : ℕ) : ℝ) := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hterm : ∀ β ∈ orbit μ,
        (pairQ i j β).coeff (toFinsupp μ) =
        ((max (β i) (β j) : ℕ) : ℝ) *
          ((if β = toFinsupp μ then (1 : ℝ) else 0) +
           (if toFinsupp (fun r => β (Equiv.swap i j r)) = toFinsupp μ then (1 : ℝ) else 0)) := by
      intro β hβ
      simp only [pairQ, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hpinch_zero : ∑ k ∈ Finset.Ioo 0 (max (β i) (β j) - min (β i) (β j)),
          (if pinch β i j k = toFinsupp μ then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_Ioo] at hk
        have hne := (dominates_sortDesc_pinch hμ hβ hij (Nat.succ_le_of_lt hk.1) (Nat.succ_le_of_lt hk.2)).2
        have hne_fs : pinch β i j k ≠ toFinsupp μ := by
          intro heq
          apply hne
          rw [heq]
          exact sortDesc_eq_of_mem_orbit hμ (toFinsupp_mem_orbit μ)
        simp [hne_fs]
      rw [hpinch_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hterm]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ β ∈ orbit μ, ((max (β i) (β j) : ℕ) : ℝ) * (if β = toFinsupp μ then 1 else 0) =
        ((max (μ i) (μ j) : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single (toFinsupp μ)]
      · simp
      · intro β _ hne; simp [hne]
      · intro hnot; exact absurd (toFinsupp_mem_orbit μ) hnot
    let μ' := toFinsupp (fun r => μ (Equiv.swap i j r))
    have hμ'_mem : μ' ∈ orbit μ := orbit_perm_closed (toFinsupp_mem_orbit μ) (Equiv.swap i j)
    have h2 : ∑ β ∈ orbit μ, ((max (β i) (β j) : ℕ) : ℝ) *
        (if toFinsupp (fun r => β (Equiv.swap i j r)) = toFinsupp μ then 1 else 0) =
        ((max (μ i) (μ j) : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single μ']
      · have heq : toFinsupp (fun r => μ' (Equiv.swap i j r)) = toFinsupp μ := by
          ext r; simp [μ']
        rw [if_pos heq, mul_one]
        have hm : max (μ' i) (μ' j) = max (μ i) (μ j) := by
          simp [μ', max_comm]
        rw [hm]
      · intro β _ hne
        have hne' : toFinsupp (fun r => β (Equiv.swap i j r)) ≠ toFinsupp μ := by
          intro h
          apply hne
          ext r
          have := congrArg (fun g : Fin N →₀ ℕ => g (Equiv.swap i j r)) h
          simpa [μ'] using this
        simp [hne']
      · intro hnot; exact absurd hμ'_mem hnot
    rw [h1, h2]; ring
  have hsum_max : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ((max (μ i) (μ j) : ℕ) : ℝ) =
      (2 : ℝ) * (domWeight μ : ℝ) := by
    have hnat : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, max (μ i) (μ j) = 2 * domWeight μ := by
      have hsplit : ∀ i : Fin N,
          ∑ j ∈ Finset.univ.erase i, max (μ i) (μ j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j) := by
        intro i
        have hunion : Finset.univ.erase i =
            Finset.univ.filter (fun j : Fin N => i < j) ∪
            Finset.univ.filter (fun j : Fin N => j < i) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
            Finset.mem_filter, true_and, and_true]; exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
            (Finset.univ.filter (fun j : Fin N => j < i)) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; exact lt_asymm h1 h2
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_left (hμ (le_of_lt hj))
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_right (hμ (le_of_lt hj))
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ i = domWeight μ := by
        simp only [domWeight, prefixSum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          exact ⟨j.isLt, hj⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨⟨k, hk.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
      have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j = domWeight μ := by
        have hswap :
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j =
            ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun i : Fin N => j < i), μ j := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
        rw [hswap, h1]
      omega
    exact_mod_cast hnat
  have htot : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
      (pairQ i j β).coeff (toFinsupp μ) = (4 : ℝ) * (domWeight μ : ℝ) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ, (pairQ i j β).coeff (toFinsupp μ)
        = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (2 : ℝ) * ((max (μ i) (μ j) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hpair_coeff i j hj
      _ = (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ((max (μ i) (μ j) : ℕ) : ℝ) := by
            simp_rw [← Finset.mul_sum]
      _ = (4 : ℝ) * (domWeight μ : ℝ) := by rw [hsum_max]; ring
  rw [htot]; ring

/-! ### Section 5: Zariski density of injective / nonzero-injective tuples -/

private lemma mvPoly_eq_zero_of_eval_injective_nonzero {N : ℕ}
    (F : MvPolynomial (Fin N) ℝ)
    (hF : ∀ x : Fin N → ℝ, Function.Injective x → (∀ i : Fin N, x i ≠ 0) →
      MvPolynomial.eval x F = 0) : F = 0 := by
  let G₁ : MvPolynomial (Fin N) ℝ := ∏ i : Fin N, MvPolynomial.X i
  let G₂ : MvPolynomial (Fin N) ℝ :=
    ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      (MvPolynomial.X i - MvPolynomial.X j)
  let G : MvPolynomial (Fin N) ℝ := G₁ * G₂
  have hG₁ : G₁ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    exact MvPolynomial.X_ne_zero i
  have hG₂ : G₂ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    apply Finset.prod_ne_zero_iff.2
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    intro heq
    have hval := congrArg (MvPolynomial.eval (fun r : Fin N => if r = i then (1 : ℝ) else 0)) heq
    simp [ne_of_gt hj] at hval
  have hG : G ≠ 0 := mul_ne_zero hG₁ hG₂
  have hGF_zero : ∀ x : Fin N → ℝ, MvPolynomial.eval x (G * F) = 0 := by
    intro x
    by_cases hnz : ∀ i : Fin N, x i ≠ 0
    · by_cases hinj : Function.Injective x
      · rw [map_mul, hF x hinj hnz, mul_zero]
      · simp only [Function.Injective, not_forall] at hinj
        rcases hinj with ⟨i, j, heq, hne⟩
        have hG₂_zero : MvPolynomial.eval x G₂ = 0 := by
          simp only [G₂, map_prod, map_sub, MvPolynomial.eval_X]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · apply Finset.prod_eq_zero (Finset.mem_univ i)
            apply Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
            linarith
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            apply Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩)
            linarith
        rw [map_mul, show MvPolynomial.eval x G = 0 by simp [G, hG₂_zero], zero_mul]
    · push_neg at hnz
      rcases hnz with ⟨i, hi⟩
      have hG₁_zero : MvPolynomial.eval x G₁ = 0 := by
        simp only [G₁, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [map_mul, show MvPolynomial.eval x G = 0 by simp [G, hG₁_zero], zero_mul]
  have hGF : G * F = 0 := MvPolynomial.funext fun x => by rw [hGF_zero x, map_zero]
  exact (mul_eq_zero.1 hGF).resolve_left hG

private lemma mvPoly_eq_zero_of_eval_injective {N : ℕ}
    (F : MvPolynomial (Fin N) ℝ)
    (hF : ∀ x : Fin N → ℝ, Function.Injective x → MvPolynomial.eval x F = 0) : F = 0 :=
  mvPoly_eq_zero_of_eval_injective_nonzero F (fun x hx _ => hF x hx)

/-! ### Section 6: Linearity of laplaceBeltramiEval, existence, and uniqueness of J_λ^(α) -/

private lemma laplaceBeltramiEval_add {N : ℕ} (α : ℝ) (P Q : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (P + Q) x = laplaceBeltramiEval α P x + laplaceBeltramiEval α Q x := by
  simp only [laplaceBeltramiEval, map_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma laplaceBeltramiEval_smul {N : ℕ} (α : ℝ) (c : ℝ) (P : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (c • P) x = c * laplaceBeltramiEval α P x := by
  simp only [laplaceBeltramiEval, pderiv_smul_real, eval_smul_real]
  have h1 : ∑ i : Fin N, (x i) ^ 2 * (c * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) =
      c * ∑ i : Fin N, (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 / (x i - x j)) * (c * MvPolynomial.eval x (MvPolynomial.pderiv i P)) =
      c * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

private lemma laplaceBeltramiEval_zero {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    laplaceBeltramiEval α 0 x = 0 := by
  simp [laplaceBeltramiEval]

private lemma laplaceBeltramiEval_sum {N : ℕ} {ι : Type*} (α : ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    laplaceBeltramiEval α (∑ i ∈ s, f i) x = ∑ i ∈ s, laplaceBeltramiEval α (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [laplaceBeltramiEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laplaceBeltramiEval_add, ih]

private lemma laplaceBeltramiEval_sub {N : ℕ} (α : ℝ) (P Q : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (P - Q) x = laplaceBeltramiEval α P x - laplaceBeltramiEval α Q x := by
  rw [sub_eq_add_neg, laplaceBeltramiEval_add, ← neg_one_smul ℝ Q, laplaceBeltramiEval_smul]
  ring

private lemma isJackPoly_unique {N : ℕ} {α : ℝ} (hα : 0 < α)
    {lam : Fin N → ℕ} (hlam : IsPartition lam)
    {P₁ P₂ : MvPolynomial (Fin N) ℝ}
    (h₁ : IsJackPoly α lam P₁) (h₂ : IsJackPoly α lam P₂) : P₁ = P₂ := by
  classical
  rcases h₁.1 with ⟨s₁, u₁, hs₁, hP₁⟩
  rcases h₂.1 with ⟨s₂, u₂, hs₂, hP₂⟩
  let s : Finset (Fin N → ℕ) := s₁ ∪ s₂
  let d : (Fin N → ℕ) → ℝ := fun μ =>
    (if μ ∈ s₁ then u₁ μ else 0) - (if μ ∈ s₂ then u₂ μ else 0)
  have hs : ∀ μ ∈ s, IsPartition μ ∧ Dominates μ lam ∧ μ ≠ lam := by
    intro μ hμ
    rcases Finset.mem_union.1 hμ with h | h
    · exact hs₁ μ h
    · exact hs₂ μ h
  have hH : P₁ - P₂ = ∑ μ ∈ s, d μ • monomialSym μ := by
    rw [hP₁, hP₂]
    have h1 : ∑ μ ∈ s₁, u₁ μ • monomialSym μ =
        ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ := by
      calc ∑ μ ∈ s₁, u₁ μ • monomialSym μ
          = ∑ μ ∈ s₁, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ :=
              Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        _ = ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ :=
              Finset.sum_subset Finset.subset_union_left fun μ _ hnot => by simp [hnot]
    have h2 : ∑ μ ∈ s₂, u₂ μ • monomialSym μ =
        ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ := by
      calc ∑ μ ∈ s₂, u₂ μ • monomialSym μ
          = ∑ μ ∈ s₂, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ :=
              Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        _ = ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ :=
              Finset.sum_subset Finset.subset_union_right fun μ _ hnot => by simp [hnot]
    rw [h1, h2]
    have : (monomialSym lam + ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ) -
        (monomialSym lam + ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ) =
        (∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ) -
        (∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ) := by abel
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by simp only [d, sub_smul]
  have hpoly_eq : ∑ μ ∈ s, d μ • DPoly α μ = jackEigenvalue α lam • (P₁ - P₂) := by
    apply sub_eq_zero.1
    apply mvPoly_eq_zero_of_eval_injective
    intro x hx
    rw [map_sub, map_sum, eval_smul_real]
    have hL : ∑ μ ∈ s, MvPolynomial.eval x (d μ • DPoly α μ) =
        laplaceBeltramiEval α (P₁ - P₂) x := by
      rw [hH, laplaceBeltramiEval_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [eval_smul_real, laplaceBeltramiEval_smul, eval_DPoly α μ x hx]
    rw [hL, laplaceBeltramiEval_sub, h₁.2 x hx, h₂.2 x hx, map_sub]
    ring
  by_contra hne
  have hne_sub : P₁ - P₂ ≠ 0 := sub_ne_zero.2 hne
  let nz := s.filter (fun μ => d μ ≠ 0)
  have hnz_nonempty : nz.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_sub
    rw [hH]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hd0 : d μ = 0 := by
      by_contra h
      have : μ ∈ nz := Finset.mem_filter.2 ⟨hμ, h⟩
      rw [hempty] at this
      exact Finset.notMem_empty μ this
    simp [hd0]
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image nz domWeight hnz_nonempty
  have hμ₀_s : μ₀ ∈ s := (Finset.mem_filter.1 hμ₀_mem).1
  have hμ₀_d : d μ₀ ≠ 0 := (Finset.mem_filter.1 hμ₀_mem).2
  have hμ₀_props := hs μ₀ hμ₀_s
  have hcoeff := congrArg (fun F : MvPolynomial (Fin N) ℝ => F.coeff (toFinsupp μ₀)) hpoly_eq
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hH, MvPolynomial.coeff_sum] at hcoeff
  have hR : ∑ μ ∈ s, (d μ • monomialSym μ).coeff (toFinsupp μ₀) = d μ₀ := by
    rw [Finset.sum_eq_single μ₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_monomialSym_partition hμ₀_props.1 hμ₀_props.1,
        if_pos rfl, mul_one]
    · intro μ hμ hne'
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        coeff_monomialSym_partition (hs μ hμ).1 hμ₀_props.1, if_neg (Ne.symm hne'), mul_zero]
    · intro hnot; exact absurd hμ₀_s hnot
  have hL : ∑ μ ∈ s, (d μ • DPoly α μ).coeff (toFinsupp μ₀) =
      d μ₀ * jackEigenvalue α μ₀ := by
    rw [Finset.sum_eq_single μ₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_DPoly_self α hμ₀_props.1]
    · intro μ hμ hne'
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hd0 : d μ = 0
      · rw [hd0, zero_mul]
      · have hsup_not : toFinsupp μ₀ ∉ (DPoly α μ).support := by
          intro hsup
          have hdom := support_DPoly_dominates α (hs μ hμ).1 hsup
          rw [sortDesc_eq_of_mem_orbit hμ₀_props.1 (toFinsupp_mem_orbit μ₀)] at hdom
          have hlt := domWeight_lt_of_dominates_ne hdom (Ne.symm hne')
          have hle := hμ₀_max μ (Finset.mem_filter.2 ⟨hμ, hd0⟩)
          omega
        rw [MvPolynomial.notMem_support_iff.1 hsup_not, mul_zero]
    · intro hnot; exact absurd hμ₀_s hnot
  rw [hL, hR] at hcoeff
  have heig_eq : jackEigenvalue α μ₀ = jackEigenvalue α lam :=
    mul_left_cancel₀ hμ₀_d (by linarith)
  have heig_lt := jackEigenvalue_lt_of_dominates hα hμ₀_props.1 hlam hμ₀_props.2.1 hμ₀_props.2.2
  linarith

open Classical in
private noncomputable def dominatedPartitions {N : ℕ} (lam : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  let M := ∑ i : Fin N, lam i
  ((Finset.univ : Finset (Fin N → Fin (M + 1))).image (fun f i => (f i : ℕ))).filter
    (fun μ => IsPartition μ ∧ Dominates μ lam)

private lemma mem_dominatedPartitions {N : ℕ} (lam : Fin N → ℕ) (μ : Fin N → ℕ) :
    μ ∈ dominatedPartitions lam ↔ IsPartition μ ∧ Dominates μ lam := by
  classical
  simp only [dominatedPartitions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hpart, hdom⟩
    refine ⟨?_, hpart, hdom⟩
    refine ⟨fun i => ⟨μ i, ?_⟩, ?_⟩
    · have hle : μ i ≤ ∑ j : Fin N, μ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hdom.1] at hle
      omega
    · funext i; rfl

private def domRank {N : ℕ} (lam μ : Fin N → ℕ) : ℕ :=
  domWeight lam - domWeight μ

open Classical in
private noncomputable def jackCoeffAux {N : ℕ} (α : ℝ) (lam : Fin N → ℕ)
    (U : Finset (Fin N → ℕ)) : ℕ → (Fin N → ℕ) → ℝ
  | 0, μ => if μ = lam then 1 else 0
  | r + 1, μ =>
    if μ ∈ U ∧ domRank lam μ = r + 1 then
      (∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        if _hlt : domRank lam ν < r + 1 then
          jackCoeffAux α lam U (domRank lam ν) ν * (DPoly α ν).coeff (toFinsupp μ)
        else 0) /
      (jackEigenvalue α lam - jackEigenvalue α μ)
    else jackCoeffAux α lam U r μ

open Classical in
private lemma jackCoeffAux_eq_at_rank {N : ℕ} (α : ℝ) (lam : Fin N → ℕ)
    (U : Finset (Fin N → ℕ)) {μ : Fin N → ℕ} (hμ : μ ∈ U) (_hne : μ ≠ lam)
    (hr : 0 < domRank lam μ) :
    jackCoeffAux α lam U (domRank lam μ) μ =
      (∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        if domRank lam ν < domRank lam μ then
          jackCoeffAux α lam U (domRank lam ν) ν * (DPoly α ν).coeff (toFinsupp μ)
        else 0) /
      (jackEigenvalue α lam - jackEigenvalue α μ) := by
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [hr_eq]
  simp only [jackCoeffAux, hr_eq, hμ, and_self, if_true, dite_eq_ite]

private lemma isJackPoly_exists {N : ℕ} {α : ℝ} (hα : 0 < α)
    {lam : Fin N → ℕ} (hlam : IsPartition lam) :
    ∃ P : MvPolynomial (Fin N) ℝ, IsJackPoly α lam P := by
  classical
  let U := dominatedPartitions lam
  have hlamU : lam ∈ U := (mem_dominatedPartitions lam lam).2 ⟨hlam, dominates_refl lam⟩
  let u : (Fin N → ℕ) → ℝ := fun μ => jackCoeffAux α lam U (domRank lam μ) μ
  have hu_lam : u lam = 1 := by
    simp [u, domRank, jackCoeffAux]
  have hu_rec : ∀ μ ∈ U, μ ≠ lam →
      (jackEigenvalue α lam - jackEigenvalue α μ) * u μ =
      ∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        u ν * (DPoly α ν).coeff (toFinsupp μ) := by
    intro μ hμ hne
    have hμ_props := (mem_dominatedPartitions lam μ).1 hμ
    have hlt_w : domWeight μ < domWeight lam := domWeight_lt_of_dominates_ne hμ_props.2 hne
    have hpos_r : 0 < domRank lam μ := Nat.sub_pos_of_lt hlt_w
    have heig_ne : jackEigenvalue α lam - jackEigenvalue α μ ≠ 0 :=
      sub_ne_zero.2 (ne_of_gt (jackEigenvalue_lt_of_dominates hα hμ_props.1 hlam hμ_props.2 hne))
    have hdef := jackCoeffAux_eq_at_rank α lam U hμ hne hpos_r
    change (jackEigenvalue α lam - jackEigenvalue α μ) * jackCoeffAux α lam U (domRank lam μ) μ = _
    rw [hdef, mul_div_cancel₀ _ heig_ne]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rcases Finset.mem_filter.1 hν with ⟨hνU, hdom_μν, hνne⟩
    have hν_props := (mem_dominatedPartitions lam ν).1 hνU
    have hlt_w' : domWeight μ < domWeight ν := domWeight_lt_of_dominates_ne hdom_μν (Ne.symm hνne)
    have hle_w : domWeight ν ≤ domWeight lam := domWeight_le_of_dominates hν_props.2
    have hlt_r : domRank lam ν < domRank lam μ := by
      simp only [domRank]; omega
    rw [if_pos hlt_r]
  let P : MvPolynomial (Fin N) ℝ :=
    monomialSym lam + ∑ μ ∈ U.erase lam, u μ • monomialSym μ
  have hP_sum : P = ∑ μ ∈ U, u μ • monomialSym μ := by
    rw [← Finset.add_sum_erase U (fun μ => u μ • monomialSym μ) hlamU, hu_lam, one_smul]
  refine ⟨P, ?_, ?_⟩
  · refine ⟨U.erase lam, u, ?_, rfl⟩
    intro μ hμ
    rcases Finset.mem_erase.1 hμ with ⟨hne, hμU⟩
    have hp := (mem_dominatedPartitions lam μ).1 hμU
    exact ⟨hp.1, hp.2, hne⟩
  · have hpoly_eq : ∑ ν ∈ U, u ν • DPoly α ν = jackEigenvalue α lam • P := by
      have hsymL : ∀ σ : Equiv.Perm (Fin N),
          MvPolynomial.rename σ (∑ ν ∈ U, u ν • DPoly α ν) = ∑ ν ∈ U, u ν • DPoly α ν := by
        intro σ
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, rename_DPoly]
      have hsymR : ∀ σ : Equiv.Perm (Fin N),
          MvPolynomial.rename σ (jackEigenvalue α lam • P) = jackEigenvalue α lam • P := by
        intro σ
        rw [hP_sum, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, rename_monomialSym]
      ext γ
      let μ₀ := sortDesc (fun i => γ i)
      have hμ₀_part : IsPartition μ₀ := isPartition_sortDesc _
      have hcoeff_eq : ∀ F : MvPolynomial (Fin N) ℝ,
          (∀ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ F = F) →
          F.coeff γ = F.coeff (toFinsupp μ₀) := by
        intro F hsym
        have h1 := coeff_rename_perm F (sortPerm (fun i => γ i)).symm γ
        rw [hsym] at h1
        rw [← h1]
        congr 1
      rw [hcoeff_eq _ hsymL, hcoeff_eq _ hsymR]
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hP_sum, MvPolynomial.coeff_sum]
      by_cases hμ₀U : μ₀ ∈ U
      · have hR : ∑ ν ∈ U, (u ν • monomialSym ν).coeff (toFinsupp μ₀) = u μ₀ := by
          rw [Finset.sum_eq_single μ₀]
          · rw [MvPolynomial.coeff_smul, smul_eq_mul,
              coeff_monomialSym_partition hμ₀_part hμ₀_part, if_pos rfl, mul_one]
          · intro ν hν hne
            rw [MvPolynomial.coeff_smul, smul_eq_mul,
              coeff_monomialSym_partition ((mem_dominatedPartitions lam ν).1 hν).1 hμ₀_part,
              if_neg (Ne.symm hne), mul_zero]
          · intro hnot; exact absurd hμ₀U hnot
        rw [hR]
        have hL_split : ∑ ν ∈ U, (u ν • DPoly α ν).coeff (toFinsupp μ₀) =
            u μ₀ * jackEigenvalue α μ₀ +
            ∑ ν ∈ U.filter (fun ν => Dominates μ₀ ν ∧ ν ≠ μ₀),
              u ν * (DPoly α ν).coeff (toFinsupp μ₀) := by
          rw [← Finset.add_sum_erase _ _ hμ₀U]
          congr 1
          · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_DPoly_self α hμ₀_part]
          · have hsub : U.filter (fun ν => Dominates μ₀ ν ∧ ν ≠ μ₀) ⊆ U.erase μ₀ := by
              intro ν hν
              rcases Finset.mem_filter.1 hν with ⟨hνU, _, hne⟩
              exact Finset.mem_erase.2 ⟨hne, hνU⟩
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun ν _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul]
            · intro ν hν hnot
              rw [MvPolynomial.coeff_smul, smul_eq_mul]
              have hνU : ν ∈ U := Finset.mem_of_mem_erase hν
              have hne : ν ≠ μ₀ := (Finset.mem_erase.1 hν).1
              have hndom : ¬ Dominates μ₀ ν := fun hdom =>
                hnot (Finset.mem_filter.2 ⟨hνU, hdom, hne⟩)
              have hnsup : toFinsupp μ₀ ∉ (DPoly α ν).support := by
                intro hsup
                have hdom := support_DPoly_dominates α ((mem_dominatedPartitions lam ν).1 hνU).1 hsup
                rw [sortDesc_eq_of_mem_orbit hμ₀_part (toFinsupp_mem_orbit μ₀)] at hdom
                exact hndom hdom
              rw [MvPolynomial.notMem_support_iff.1 hnsup, mul_zero]
        rw [hL_split]
        by_cases hμ₀_lam : μ₀ = lam
        · rw [hμ₀_lam]
          have hempty : U.filter (fun ν => Dominates lam ν ∧ ν ≠ lam) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ν hν ⟨hdom1, hne⟩
            have hdom2 := ((mem_dominatedPartitions lam ν).1 hν).2
            have hlt1 := domWeight_lt_of_dominates_ne hdom1 (Ne.symm hne)
            have hlt2 := domWeight_lt_of_dominates_ne hdom2 hne
            omega
          rw [hempty, Finset.sum_empty, add_zero, mul_comm]
        · rw [← hu_rec μ₀ hμ₀U hμ₀_lam]; ring
      · have hL0 : ∑ ν ∈ U, (u ν • DPoly α ν).coeff (toFinsupp μ₀) = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          have hnsup : toFinsupp μ₀ ∉ (DPoly α ν).support := by
            intro hsup
            have hνp := (mem_dominatedPartitions lam ν).1 hν
            have hdom := support_DPoly_dominates α hνp.1 hsup
            rw [sortDesc_eq_of_mem_orbit hμ₀_part (toFinsupp_mem_orbit μ₀)] at hdom
            exact hμ₀U ((mem_dominatedPartitions lam μ₀).2 ⟨hμ₀_part, dominates_trans hdom hνp.2⟩)
          rw [MvPolynomial.notMem_support_iff.1 hnsup, mul_zero]
        have hR0 : ∑ ν ∈ U, (u ν • monomialSym ν).coeff (toFinsupp μ₀) = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          rw [MvPolynomial.coeff_smul, smul_eq_mul,
            coeff_monomialSym_partition ((mem_dominatedPartitions lam ν).1 hν).1 hμ₀_part]
          have hne : μ₀ ≠ ν := fun h => hμ₀U (h ▸ hν)
          rw [if_neg hne, mul_zero]
        rw [hL0, hR0, mul_zero]
    intro x hx
    rw [hP_sum, laplaceBeltramiEval_sum]
    have hL : ∑ ν ∈ U, laplaceBeltramiEval α (u ν • monomialSym ν) x =
        MvPolynomial.eval x (∑ ν ∈ U, u ν • DPoly α ν) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [laplaceBeltramiEval_smul, eval_smul_real, eval_DPoly α ν x hx]
    rw [hL, hpoly_eq, eval_smul_real, ← hP_sum]

/-! ### Section 7: Complementary polynomial and the inversion identity -/

private noncomputable def complementPoly {N : ℕ} (s : ℕ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ β ∈ P.support,
    MvPolynomial.monomial (toFinsupp (fun i => s - β i)) (P.coeff β)

private lemma isPartition_complementPartition {N : ℕ} (s : ℕ) {lam : Fin N → ℕ}
    (hlam : IsPartition lam) : IsPartition (complementPartition s lam) := by
  intro i j hij
  simp only [complementPartition]
  exact Nat.sub_le_sub_left (hlam (Fin.rev_le_rev.2 hij)) s

private lemma le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ} {s : ℕ}
    (hμ : IsPartition μ) (hdom : Dominates μ lam) (hs : ∀ i : Fin N, lam i ≤ s)
    (i : Fin N) : μ i ≤ s := by
  have h0lt : (0 : ℕ) < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  let z : Fin N := ⟨0, h0lt⟩
  have hle0 : μ i ≤ μ z := hμ (show z ≤ i from Nat.zero_le _)
  have hp1 : prefixSum μ 1 ≤ prefixSum lam 1 := hdom.2 1
  have hμ0 : prefixSum μ 1 = μ z := by
    simp only [prefixSum]
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro j _ hj
      have : ¬ (j : ℕ) < 1 := by
        intro hlt
        apply hj
        apply Fin.ext
        change (j : ℕ) = 0
        omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ z) hnot
  have hlam0 : prefixSum lam 1 = lam z := by
    simp only [prefixSum]
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro j _ hj
      have : ¬ (j : ℕ) < 1 := by
        intro hlt
        apply hj
        apply Fin.ext
        change (j : ℕ) = 0
        omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ z) hnot
  have hsz := hs z
  omega

private lemma dominates_complementPartition {N : ℕ} (s : ℕ) {μ lam : Fin N → ℕ}
    (hμ_le : ∀ i : Fin N, μ i ≤ s) (hlam_le : ∀ i : Fin N, lam i ≤ s)
    (hdom : Dominates μ lam) :
    Dominates (complementPartition s μ) (complementPartition s lam) := by
  have hsum_eq : ∑ i : Fin N, μ i = ∑ i : Fin N, lam i := hdom.1
  have hsum_comp : ∀ f : Fin N → ℕ, (∀ i, f i ≤ s) →
      ∑ i : Fin N, complementPartition s f i + ∑ i : Fin N, f i = N * s := by
    intro f hf
    have hrev : ∑ i : Fin N, f i = ∑ i : Fin N, f (Fin.rev i) :=
      (Equiv.sum_comp Fin.revPerm f).symm
    rw [hrev, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin N, complementPartition s f i + f (Fin.rev i) = s := fun i =>
      Nat.sub_add_cancel (hf (Fin.rev i))
    simp [hterm]
  constructor
  · have h1 := hsum_comp μ hμ_le
    have h2 := hsum_comp lam hlam_le
    omega
  · intro k
    by_cases hk : N ≤ k
    · have h1 := hsum_comp μ hμ_le
      have h2 := hsum_comp lam hlam_le
      change prefixSum (complementPartition s μ) k ≤ prefixSum (complementPartition s lam) k
      rw [prefixSum_ge _ hk, prefixSum_ge _ hk]
      omega
    · have hklt : k < N := Nat.lt_of_not_ge hk
      have hpref_comp : ∀ f : Fin N → ℕ, (∀ i, f i ≤ s) →
          (∑ i : Fin N, if (i : ℕ) < k then complementPartition s f i else 0) +
          (∑ j : Fin N, f j) =
          k * s + (∑ j : Fin N, if (j : ℕ) < N - k then f j else 0) := by
        intro f hf
        have h1 : (∑ i : Fin N, if (i : ℕ) < k then complementPartition s f i else 0) +
            (∑ i : Fin N, if (i : ℕ) < k then f (Fin.rev i) else 0) = k * s := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ i : Fin N,
              (if (i : ℕ) < k then complementPartition s f i else 0) +
              (if (i : ℕ) < k then f (Fin.rev i) else 0) =
              if (i : ℕ) < k then s else 0 := by
            intro i
            split_ifs
            · exact Nat.sub_add_cancel (hf (Fin.rev i))
            · rfl
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          have : Finset.univ.filter (fun i : Fin N => (i : ℕ) < k) = Finset.Iio ⟨k, hklt⟩ := by
            ext i; simp [Fin.lt_def]
          rw [this, Fin.card_Iio]
        have h2 : (∑ i : Fin N, if (i : ℕ) < k then f (Fin.rev i) else 0) +
            (∑ j : Fin N, if (j : ℕ) < N - k then f j else 0) = ∑ j : Fin N, f j := by
          have hrev : ∑ i : Fin N, (if (i : ℕ) < k then f (Fin.rev i) else 0) =
              ∑ j : Fin N, (if N - k ≤ (j : ℕ) then f j else 0) := by
            refine Equiv.sum_comp Fin.revPerm _ |>.symm.trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            have hrev_val : (Fin.rev j : ℕ) = N - ((j : ℕ) + 1) := Fin.val_rev j
            have hjlt := j.isLt
            have hiff : (Fin.rev j : ℕ) < k ↔ N - k ≤ (j : ℕ) := by omega
            simp only [Fin.revPerm_apply, Fin.rev_rev, hiff]
          rw [hrev, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : (j : ℕ) < N - k
          · have hnge : ¬ N - k ≤ (j : ℕ) := by omega
            simp [hlt, hnge]
          · have hge : N - k ≤ (j : ℕ) := by omega
            simp [hlt, hge]
        omega
      have h1 := hpref_comp μ hμ_le
      have h2 := hpref_comp lam hlam_le
      have h3 := hdom.2 (N - k)
      omega

private lemma complementPartition_injective {N : ℕ} (s : ℕ) {μ ν : Fin N → ℕ}
    (hμ : ∀ i, μ i ≤ s) (hν : ∀ i, ν i ≤ s)
    (heq : complementPartition s μ = complementPartition s ν) : μ = ν := by
  funext i
  have h := congrFun heq (Fin.rev i)
  simp only [complementPartition, Fin.rev_rev] at h
  have h1 := hμ i
  have h2 := hν i
  omega

private lemma complementPoly_add {N : ℕ} (s : ℕ) (P Q : MvPolynomial (Fin N) ℝ)
    (hP : ∀ β ∈ P.support, ∀ i, β i ≤ s) (hQ : ∀ β ∈ Q.support, ∀ i, β i ≤ s) :
    complementPoly s (P + Q) = complementPoly s P + complementPoly s Q := by
  ext γ
  rw [MvPolynomial.coeff_add]
  simp only [complementPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hterm : ∀ (F : MvPolynomial (Fin N) ℝ), (∀ β ∈ F.support, ∀ i, β i ≤ s) →
      (∑ β ∈ F.support, if toFinsupp (fun i => s - β i) = γ then F.coeff β else 0) =
      if ∀ i, γ i ≤ s then F.coeff (toFinsupp (fun i => s - γ i)) else 0 := by
    intro F hF
    by_cases hγ : ∀ i, γ i ≤ s
    · rw [if_pos hγ]
      let β₀ := toFinsupp (fun i => s - γ i)
      by_cases hmem : β₀ ∈ F.support
      · rw [Finset.sum_eq_single β₀]
        · have heq : toFinsupp (fun i => s - β₀ i) = γ := by
            ext i; simp only [β₀, toFinsupp_apply]; have := hγ i; omega
          rw [if_pos heq]
        · intro β hβ hne
          have hne' : toFinsupp (fun i => s - β i) ≠ γ := by
            intro heq
            apply hne
            ext i
            have hi := congrArg (fun f : Fin N →₀ ℕ => f i) heq
            simp only [β₀, toFinsupp_apply] at hi ⊢
            have := hF β hβ i
            have := hγ i
            omega
          rw [if_neg hne']
        · intro hnot; exact absurd hmem hnot
      · rw [MvPolynomial.notMem_support_iff.1 hmem]
        refine Finset.sum_eq_zero fun β hβ => ?_
        have hne' : toFinsupp (fun i => s - β i) ≠ γ := by
          intro heq
          apply hmem
          have hβeq : β = β₀ := by
            ext i
            have hi := congrArg (fun f : Fin N →₀ ℕ => f i) heq
            simp only [β₀, toFinsupp_apply] at hi ⊢
            have := hF β hβ i
            have := hγ i
            omega
          rwa [← hβeq]
        rw [if_neg hne']
    · rw [if_neg hγ]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hne' : toFinsupp (fun i => s - β i) ≠ γ := by
        intro heq
        apply hγ
        intro i
        rw [← heq]
        exact Nat.sub_le s (β i)
      rw [if_neg hne']
  have hPQ : ∀ β ∈ (P + Q).support, ∀ i, β i ≤ s := by
    intro β hβ i
    rcases Finset.mem_union.1 (MvPolynomial.support_add hβ) with h | h
    · exact hP β h i
    · exact hQ β h i
  rw [hterm (P + Q) hPQ, hterm P hP, hterm Q hQ]
  split_ifs <;> simp [MvPolynomial.coeff_add]

private lemma complementPoly_smul {N : ℕ} (s : ℕ) (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    complementPoly s (c • P) = c • complementPoly s P := by
  by_cases hc : c = 0
  · subst hc; simp [complementPoly]
  · simp only [complementPoly, Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
    have hsup : (c • P).support = P.support := by
      ext β
      simp [MvPolynomial.mem_support_iff, hc]
    rw [hsup]
    refine Finset.sum_congr rfl fun β _ => by simp

private lemma complementPoly_zero {N : ℕ} (s : ℕ) :
    complementPoly s (0 : MvPolynomial (Fin N) ℝ) = 0 := by
  simp [complementPoly]

private lemma complementPoly_sum {N : ℕ} {ι : Type*} (s : ℕ) (t : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ)
    (hf : ∀ a ∈ t, ∀ β ∈ (f a).support, ∀ i, β i ≤ s) :
    complementPoly s (∑ a ∈ t, f a) = ∑ a ∈ t, complementPoly s (f a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [complementPoly_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hf_a : ∀ β ∈ (f a).support, ∀ i, β i ≤ s := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ b ∈ t, ∀ β ∈ (f b).support, ∀ i, β i ≤ s :=
      fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum_le : ∀ β ∈ (∑ b ∈ t, f b).support, ∀ i, β i ≤ s := by
      intro β hβ i
      have hnz := MvPolynomial.mem_support_iff.1 hβ
      rw [MvPolynomial.coeff_sum] at hnz
      obtain ⟨b, hb, hbnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact hf_t b hb β (MvPolynomial.mem_support_iff.2 hbnz) i
    rw [complementPoly_add s (f a) _ hf_a hsum_le, ih hf_t]

private lemma support_monomialSym {N : ℕ} (μ : Fin N → ℕ) :
    (monomialSym μ).support = orbit μ := by
  ext β
  simp [MvPolynomial.mem_support_iff, coeff_monomialSym]

private lemma complementPoly_monomialSym {N : ℕ} (s : ℕ) {μ : Fin N → ℕ}
    (hμ : ∀ i : Fin N, μ i ≤ s) :
    complementPoly s (monomialSym μ) = monomialSym (complementPartition s μ) := by
  conv_rhs => rw [monomialSym_eq_sum_orbit]
  rw [complementPoly, support_monomialSym]
  refine Finset.sum_bij (fun β _ => toFinsupp (fun i => s - β i)) ?_ ?_ ?_ ?_
  · intro β hβ
    rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
    rw [mem_orbit_iff]
    refine ⟨σ.trans Fin.revPerm, ?_⟩
    ext i
    simp [complementPartition]
  · intro β₁ hβ₁ β₂ hβ₂ heq
    rcases (mem_orbit_iff μ β₁).1 hβ₁ with ⟨σ₁, rfl⟩
    rcases (mem_orbit_iff μ β₂).1 hβ₂ with ⟨σ₂, rfl⟩
    ext i
    have hi := congrArg (fun f : Fin N →₀ ℕ => f i) heq
    simp only [toFinsupp_apply] at hi ⊢
    have h1 := hμ (σ₁ i)
    have h2 := hμ (σ₂ i)
    omega
  · intro γ hγ
    rcases (mem_orbit_iff (complementPartition s μ) γ).1 hγ with ⟨τ, rfl⟩
    refine ⟨toFinsupp (fun i => μ (Fin.rev (τ i))), ?_, ?_⟩
    · rw [mem_orbit_iff]
      exact ⟨τ.trans Fin.revPerm, by ext i; simp⟩
    · ext i
      simp [complementPartition]
  · intro β hβ
    rw [coeff_monomialSym, if_pos hβ]

private lemma support_le_of_isMonicTriangular {N : ℕ} {lam : Fin N → ℕ} {s : ℕ}
    (hs : ∀ i : Fin N, lam i ≤ s) {P : MvPolynomial (Fin N) ℝ}
    (hP : IsMonicTriangular lam P) :
    (∀ β ∈ P.support, ∀ i : Fin N, β i ≤ s) ∧
    (∀ β ∈ P.support, ∑ i : Fin N, β i = ∑ i : Fin N, lam i) := by
  rcases hP with ⟨t, u, ht, rfl⟩
  have horb_prop : ∀ (μ : Fin N → ℕ), IsPartition μ → Dominates μ lam →
      ∀ β ∈ orbit μ, (∀ i, β i ≤ s) ∧ ∑ i : Fin N, β i = ∑ i : Fin N, lam i := by
    intro μ hμ hdom β hβ
    rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
    refine ⟨fun i => le_of_dominates hμ hdom hs (σ i), ?_⟩
    simp only [toFinsupp_apply]
    rw [Equiv.sum_comp σ μ, hdom.1]
  have hmem : ∀ β ∈ (monomialSym lam + ∑ μ ∈ t, u μ • monomialSym μ).support,
      β ∈ orbit lam ∨ ∃ μ ∈ t, β ∈ orbit μ := by
    intro β hβ
    rcases Finset.mem_union.1 (MvPolynomial.support_add hβ) with h | h
    · left; rwa [support_monomialSym] at h
    · right
      have hnz := MvPolynomial.mem_support_iff.1 h
      rw [MvPolynomial.coeff_sum] at hnz
      obtain ⟨μ, hμ, hμnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_monomialSym] at hμnz
      refine ⟨μ, hμ, ?_⟩
      by_contra hnot; simp [hnot] at hμnz
  constructor
  · intro β hβ i
    rcases hmem β hβ with h | ⟨μ, hμ, hβμ⟩
    · rcases (mem_orbit_iff lam β).1 h with ⟨σ, rfl⟩
      exact hs (σ i)
    · exact (horb_prop μ (ht μ hμ).1 (ht μ hμ).2.1 β hβμ).1 i
  · intro β hβ
    rcases hmem β hβ with h | ⟨μ, hμ, hβμ⟩
    · rcases (mem_orbit_iff lam β).1 h with ⟨σ, rfl⟩
      exact Equiv.sum_comp σ lam
    · exact (horb_prop μ (ht μ hμ).1 (ht μ hμ).2.1 β hβμ).2

private lemma isMonicTriangular_complementPoly {N : ℕ} {lam : Fin N → ℕ} {s : ℕ}
    (_hlam : IsPartition lam) (hs : ∀ i : Fin N, lam i ≤ s)
    {P : MvPolynomial (Fin N) ℝ} (hP : IsMonicTriangular lam P) :
    IsMonicTriangular (complementPartition s lam) (complementPoly s P) := by
  classical
  rcases hP with ⟨t, u, ht, rfl⟩
  have hlam_sup : ∀ β ∈ (monomialSym lam).support, ∀ i, β i ≤ s := by
    intro β hβ i
    rw [support_monomialSym] at hβ
    rcases (mem_orbit_iff lam β).1 hβ with ⟨σ, rfl⟩
    exact hs (σ i)
  have hterm_sup : ∀ μ ∈ t, ∀ β ∈ (u μ • monomialSym μ).support, ∀ i, β i ≤ s := by
    intro μ hμ β hβ i
    have hnz := MvPolynomial.mem_support_iff.1 hβ
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_monomialSym] at hnz
    have hβμ : β ∈ orbit μ := by by_contra h; simp [h] at hnz
    rcases (mem_orbit_iff μ β).1 hβμ with ⟨σ, rfl⟩
    exact le_of_dominates (ht μ hμ).1 (ht μ hμ).2.1 hs (σ i)
  have hsum_sup : ∀ β ∈ (∑ μ ∈ t, u μ • monomialSym μ).support, ∀ i, β i ≤ s := by
    intro β hβ i
    have hnz := MvPolynomial.mem_support_iff.1 hβ
    rw [MvPolynomial.coeff_sum] at hnz
    obtain ⟨μ, hμ, hμnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    exact hterm_sup μ hμ β (MvPolynomial.mem_support_iff.2 hμnz) i
  rw [complementPoly_add s _ _ hlam_sup hsum_sup,
      complementPoly_monomialSym s hs,
      complementPoly_sum s t _ hterm_sup]
  let t' := t.image (complementPartition s)
  let u' : (Fin N → ℕ) → ℝ := fun ν => u (complementPartition s ν)
  refine ⟨t', u', ?_, ?_⟩
  · intro ν hν
    rcases Finset.mem_image.1 hν with ⟨μ, hμ, rfl⟩
    have hμp := ht μ hμ
    have hμ_le : ∀ i, μ i ≤ s := le_of_dominates hμp.1 hμp.2.1 hs
    refine ⟨isPartition_complementPartition s hμp.1,
      dominates_complementPartition s hμ_le hs hμp.2.1, ?_⟩
    intro heq
    exact hμp.2.2 (complementPartition_injective s hμ_le hs heq)
  · congr 1
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμp := ht μ hμ
      have hμ_le : ∀ i, μ i ≤ s := le_of_dominates hμp.1 hμp.2.1 hs
      rw [complementPoly_smul, complementPoly_monomialSym s hμ_le]
      congr 1
      simp only [u']
      congr 1
      funext i
      simp only [complementPartition, Fin.rev_rev]
      have := hμ_le i
      omega
    · intro μ₁ hμ₁ μ₂ hμ₂ heq
      exact complementPartition_injective s
        (le_of_dominates (ht μ₁ hμ₁).1 (ht μ₁ hμ₁).2.1 hs)
        (le_of_dominates (ht μ₂ hμ₂).1 (ht μ₂ hμ₂).2.1 hs) heq

private lemma aeval_complementPoly {N : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (s : ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ β ∈ P.support, ∀ i : Fin N, β i ≤ s)
    (x : Fin N → K) (hx : ∀ i : Fin N, x i ≠ 0) :
    MvPolynomial.aeval x (complementPoly s P) =
      (∏ i : Fin N, x i) ^ s * MvPolynomial.aeval (fun i => (x i)⁻¹) P := by
  have hP_eq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) := P.as_sum
  conv_rhs => rw [hP_eq]
  rw [complementPoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  have hprod : ∏ i : Fin N, x i ^ (s - β i) =
      (∏ i : Fin N, x i) ^ s * ∏ i : Fin N, (x i)⁻¹ ^ β i := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hle := hP β hβ i
    have hxi := hx i
    rw [inv_pow]
    have hmul : x i ^ (s - β i) * x i ^ β i = x i ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    field_simp [hxi]
    exact hmul
  have hfin : (toFinsupp (fun i => s - β i)).prod (fun i k => x i ^ k) =
      ∏ i : Fin N, x i ^ (s - β i) :=
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
  have hfin2 : β.prod (fun i k => (x i)⁻¹ ^ k) = ∏ i : Fin N, (x i)⁻¹ ^ β i :=
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
  rw [hfin, hfin2, hprod]
  ring

private lemma eval_complementPoly_real {N : ℕ} (s : ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ β ∈ P.support, ∀ i : Fin N, β i ≤ s)
    (x : Fin N → ℝ) (hx : ∀ i : Fin N, x i ≠ 0) :
    MvPolynomial.eval x (complementPoly s P) =
      (∏ i : Fin N, x i) ^ s * MvPolynomial.eval (fun i => (x i)⁻¹) P := by
  simpa [MvPolynomial.aeval_def] using aeval_complementPoly (K := ℝ) s P hP x hx

private lemma eval_pderiv_complementPoly {N : ℕ} (s : ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ β ∈ P.support, ∀ i : Fin N, β i ≤ s)
    (x : Fin N → ℝ) (hx : ∀ i : Fin N, x i ≠ 0) (i : Fin N) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (complementPoly s P)) =
      (∏ r : Fin N, x r) ^ s *
        ((s : ℝ) * (x i)⁻¹ * MvPolynomial.eval (fun r => (x r)⁻¹) P -
         ((x i)⁻¹) ^ 2 * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i P)) := by
  have hxi := hx i
  have hmul : x i * MvPolynomial.eval x (MvPolynomial.pderiv i (complementPoly s P)) =
      (∏ r : Fin N, x r) ^ s *
        ((s : ℝ) * MvPolynomial.eval (fun r => (x r)⁻¹) P -
         (x i)⁻¹ * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i P)) := by
    have hP_eq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) := P.as_sum
    have hL : x i * MvPolynomial.eval x (MvPolynomial.pderiv i (complementPoly s P)) =
        ∑ β ∈ P.support, ((s : ℝ) - (β i : ℝ)) * P.coeff β *
          MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1) := by
      rw [complementPoly, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hsc : MvPolynomial.monomial (toFinsupp (fun r => s - β r)) (P.coeff β) =
          P.coeff β • MvPolynomial.monomial (toFinsupp (fun r => s - β r)) (1 : ℝ) := by
        simp [MvPolynomial.smul_monomial]
      rw [hsc, pderiv_smul_real, eval_smul_real]
      have h1 := eval_pderiv_monomial (toFinsupp (fun r => s - β r)) i x
      simp only [toFinsupp_apply] at h1
      have hcast : ((s - β i : ℕ) : ℝ) = (s : ℝ) - (β i : ℝ) := Nat.cast_sub (hP β hβ i)
      calc x i * (P.coeff β * MvPolynomial.eval x
              (MvPolynomial.pderiv i (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1)))
          = P.coeff β * (x i * MvPolynomial.eval x
              (MvPolynomial.pderiv i (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1))) := by ring
        _ = P.coeff β * (((s - β i : ℕ) : ℝ) *
              MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1)) := by rw [h1]
        _ = ((s : ℝ) - (β i : ℝ)) * P.coeff β *
              MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1) := by
              rw [hcast]; ring
    have hR : (∏ r : Fin N, x r) ^ s *
          ((s : ℝ) * MvPolynomial.eval (fun r => (x r)⁻¹) P -
           (x i)⁻¹ * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i P)) =
        ∑ β ∈ P.support, ((s : ℝ) - (β i : ℝ)) * P.coeff β *
          ((∏ r : Fin N, x r) ^ s *
            MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) := by
      conv_lhs => rw [hP_eq]
      rw [map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hsc : MvPolynomial.monomial β (P.coeff β) =
          P.coeff β • MvPolynomial.monomial β (1 : ℝ) := by simp [MvPolynomial.smul_monomial]
      rw [hsc, pderiv_smul_real, eval_smul_real, eval_smul_real]
      have h1 := eval_pderiv_monomial β i (fun r => (x r)⁻¹)
      calc (∏ r : Fin N, x r) ^ s *
            ((s : ℝ) * (P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) -
             (x i)⁻¹ * (P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹)
               (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))))
          = (∏ r : Fin N, x r) ^ s *
            ((s : ℝ) * P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1) -
             P.coeff β * ((x i)⁻¹ * MvPolynomial.eval (fun r => (x r)⁻¹)
               (MvPolynomial.pderiv i (MvPolynomial.monomial β 1)))) := by ring
        _ = (∏ r : Fin N, x r) ^ s *
            ((s : ℝ) * P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1) -
             P.coeff β * ((β i : ℝ) * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1))) := by
              rw [h1]
        _ = ((s : ℝ) - (β i : ℝ)) * P.coeff β *
            ((∏ r : Fin N, x r) ^ s *
              MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) := by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun β hβ => ?_
    congr 1
    have hmon := eval_complementPoly_real s (MvPolynomial.monomial β 1)
      (by intro γ hγ r; rw [MvPolynomial.support_monomial] at hγ; simp at hγ; rw [hγ]; exact hP β hβ r)
      x hx
    have hcomp_mon : complementPoly s (MvPolynomial.monomial β 1) =
        MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1 := by
      simp [complementPoly, MvPolynomial.support_monomial]
    rwa [hcomp_mon] at hmon
  have hfinal : MvPolynomial.eval x (MvPolynomial.pderiv i (complementPoly s P)) =
      (x i)⁻¹ * (x i * MvPolynomial.eval x (MvPolynomial.pderiv i (complementPoly s P))) := by
    field_simp [hxi]
  rw [hfinal, hmul]
  ring

private lemma eval_pderiv2_complementPoly {N : ℕ} (s : ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hP : ∀ β ∈ P.support, ∀ i : Fin N, β i ≤ s)
    (x : Fin N → ℝ) (hx : ∀ i : Fin N, x i ≠ 0) (i : Fin N) :
    (x i) ^ 2 *
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i (complementPoly s P))) =
      (∏ r : Fin N, x r) ^ s *
        ((s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval (fun r => (x r)⁻¹) P -
         2 * ((s : ℝ) - 1) * (x i)⁻¹ *
           MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i P) +
         ((x i)⁻¹) ^ 2 *
           MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) := by
  have hP_eq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) := P.as_sum
  have hL : (x i) ^ 2 *
        MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i (complementPoly s P))) =
      ∑ β ∈ P.support, (((s : ℝ) - (β i : ℝ)) * ((s : ℝ) - (β i : ℝ) - 1)) * P.coeff β *
        MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1) := by
    rw [complementPoly, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hsc : MvPolynomial.monomial (toFinsupp (fun r => s - β r)) (P.coeff β) =
        P.coeff β • MvPolynomial.monomial (toFinsupp (fun r => s - β r)) (1 : ℝ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsc, pderiv_smul_real, pderiv_smul_real, eval_smul_real]
    have h1 := eval_pderiv_pderiv_monomial (toFinsupp (fun r => s - β r)) i x
    simp only [toFinsupp_apply] at h1
    have hcast : ((s - β i : ℕ) : ℝ) = (s : ℝ) - (β i : ℝ) := Nat.cast_sub (hP β hβ i)
    calc (x i) ^ 2 * (P.coeff β * MvPolynomial.eval x
            (MvPolynomial.pderiv i (MvPolynomial.pderiv i
              (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1))))
        = P.coeff β * ((x i) ^ 2 * MvPolynomial.eval x
            (MvPolynomial.pderiv i (MvPolynomial.pderiv i
              (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1)))) := by ring
      _ = P.coeff β * (((s - β i : ℕ) : ℝ) * (((s - β i : ℕ) : ℝ) - 1) *
            MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1)) := by rw [h1]
      _ = (((s : ℝ) - (β i : ℝ)) * ((s : ℝ) - (β i : ℝ) - 1)) * P.coeff β *
            MvPolynomial.eval x (MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1) := by
            rw [hcast]; ring
  have hR : (∏ r : Fin N, x r) ^ s *
        ((s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval (fun r => (x r)⁻¹) P -
         2 * ((s : ℝ) - 1) * (x i)⁻¹ *
           MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i P) +
         ((x i)⁻¹) ^ 2 *
           MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) =
      ∑ β ∈ P.support, (((s : ℝ) - (β i : ℝ)) * ((s : ℝ) - (β i : ℝ) - 1)) * P.coeff β *
        ((∏ r : Fin N, x r) ^ s *
          MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) := by
    conv_lhs => rw [hP_eq]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hsc : MvPolynomial.monomial β (P.coeff β) =
        P.coeff β • MvPolynomial.monomial β (1 : ℝ) := by simp [MvPolynomial.smul_monomial]
    simp only [hsc, pderiv_smul_real, eval_smul_real]
    have h1 := eval_pderiv_monomial β i (fun r => (x r)⁻¹)
    have h2 := eval_pderiv_pderiv_monomial β i (fun r => (x r)⁻¹)
    have hsub1 : 2 * ((s : ℝ) - 1) * (x i)⁻¹ *
        (P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))) =
        2 * ((s : ℝ) - 1) * P.coeff β *
          ((β i : ℝ) * MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) := by
      rw [← h1]; ring
    have hsub2 : ((x i)⁻¹) ^ 2 *
        (P.coeff β * MvPolynomial.eval (fun r => (x r)⁻¹)
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.monomial β 1)))) =
        P.coeff β * ((β i : ℝ) * ((β i : ℝ) - 1) *
          MvPolynomial.eval (fun r => (x r)⁻¹) (MvPolynomial.monomial β 1)) := by
      rw [← h2]; ring
    rw [hsub1, hsub2]; ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun β hβ => ?_
  congr 1
  have hmon := eval_complementPoly_real s (MvPolynomial.monomial β 1)
    (by intro γ hγ r; rw [MvPolynomial.support_monomial] at hγ; simp at hγ; rw [hγ]; exact hP β hβ r)
    x hx
  have hcomp_mon : complementPoly s (MvPolynomial.monomial β 1) =
      MvPolynomial.monomial (toFinsupp (fun r => s - β r)) 1 := by
    simp [complementPoly, MvPolynomial.support_monomial]
  rwa [hcomp_mon] at hmon

private lemma euler_homogeneous {N : ℕ} (P : MvPolynomial (Fin N) ℝ) (d : ℕ)
    (hdeg : ∀ β ∈ P.support, ∑ i : Fin N, β i = d) (z : Fin N → ℝ) :
    ∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P) =
      (d : ℝ) * MvPolynomial.eval z P := by
  have hP_eq : P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) := P.as_sum
  conv_lhs => rw [hP_eq]
  conv_rhs => rw [hP_eq]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hsc : MvPolynomial.monomial β (P.coeff β) =
      P.coeff β • MvPolynomial.monomial β (1 : ℝ) := by simp [MvPolynomial.smul_monomial]
  simp_rw [hsc, pderiv_smul_real, eval_smul_real]
  have hterm : ∀ i : Fin N,
      z i * (P.coeff β * MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))) =
      (β i : ℝ) * (P.coeff β * MvPolynomial.eval z (MvPolynomial.monomial β 1)) := by
    intro i
    have h1 := eval_pderiv_monomial β i z
    calc z i * (P.coeff β * MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.monomial β 1)))
        = P.coeff β * (z i * MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))) := by ring
      _ = P.coeff β * ((β i : ℝ) * MvPolynomial.eval z (MvPolynomial.monomial β 1)) := by rw [h1]
      _ = (β i : ℝ) * (P.coeff β * MvPolynomial.eval z (MvPolynomial.monomial β 1)) := by ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  exact_mod_cast hdeg β hβ

private lemma sum_x_div_sub {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, x i / (x i - x j) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hswap :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, x i / (x i - x j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (-(x j / (x i - x j))) := by
    have h1 : ∀ f : Fin N → Fin N → ℝ,
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f j i := by
      intro f
      have her : ∀ (g : Fin N → Fin N → ℝ),
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
          ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then g i j else 0 := by
        intro g
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp [Finset.mem_erase]
      rw [her f, her (fun i j => f j i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [ne_comm]
    rw [h1 (fun i j => x i / (x i - x j))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hneg : x j - x i = -(x i - x j) := by ring
    rw [hneg, div_neg]
  have h2 : (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, x i / (x i - x j) =
      ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
    rw [two_mul]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hne : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
    field_simp [hne]
    ring
  have hcount : ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    cases N with
    | zero => simp
    | succ m =>
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      push_cast; ring
  linarith

private lemma jackEigenvalue_complementPartition {N : ℕ} (α : ℝ) (s : ℕ)
    (lam : Fin N → ℕ) (hs : ∀ i : Fin N, lam i ≤ s) :
    jackEigenvalue α (complementPartition s lam) =
      jackEigenvalue α lam +
        (α / 2) * (N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) +
        (s : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 2 -
        (α * ((s : ℝ) - 1) + ((N : ℝ) - 1)) * (∑ i : Fin N, (lam i : ℝ)) := by
  have hsum : ∑ i : Fin N, (complementPartition s lam i : ℝ) =
      (N : ℝ) * (s : ℝ) - ∑ i : Fin N, (lam i : ℝ) := by
    have hrev : ∑ i : Fin N, (lam i : ℝ) = ∑ i : Fin N, (lam (Fin.rev i) : ℝ) :=
      (Equiv.sum_comp Fin.revPerm (fun i => (lam i : ℝ))).symm
    rw [hrev]
    have hterm : ∀ i : Fin N, (complementPartition s lam i : ℝ) = (s : ℝ) - (lam (Fin.rev i) : ℝ) := by
      intro i; simp only [complementPartition]; exact Nat.cast_sub (hs (Fin.rev i))
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hbconj : (partitionBConj (complementPartition s lam) : ℝ) =
      (partitionBConj lam : ℝ) + (N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) / 2 -
        ((s : ℝ) - 1) * ∑ i : Fin N, (lam i : ℝ) := by
    rw [partitionBConj_cast, partitionBConj_cast]
    have hrev : ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) - 1) / 2 =
        ∑ i : Fin N, (lam (Fin.rev i) : ℝ) * ((lam (Fin.rev i) : ℝ) - 1) / 2 :=
      (Equiv.sum_comp Fin.revPerm (fun i => (lam i : ℝ) * ((lam i : ℝ) - 1) / 2)).symm
    have hrev2 : ∑ i : Fin N, (lam i : ℝ) = ∑ i : Fin N, (lam (Fin.rev i) : ℝ) :=
      (Equiv.sum_comp Fin.revPerm (fun i => (lam i : ℝ))).symm
    rw [hrev, hrev2]
    have hterm : ∀ i : Fin N,
        (complementPartition s lam i : ℝ) * ((complementPartition s lam i : ℝ) - 1) / 2 =
        (lam (Fin.rev i) : ℝ) * ((lam (Fin.rev i) : ℝ) - 1) / 2 +
        (s : ℝ) * ((s : ℝ) - 1) / 2 - ((s : ℝ) - 1) * (lam (Fin.rev i) : ℝ) := by
      intro i
      have hcast : (complementPartition s lam i : ℝ) = (s : ℝ) - (lam (Fin.rev i) : ℝ) := by
        simp only [complementPartition]; exact Nat.cast_sub (hs (Fin.rev i))
      rw [hcast]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hb : (partitionB (complementPartition s lam) : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 * (s : ℝ) -
        ((N : ℝ) - 1) * (∑ i : Fin N, (lam i : ℝ)) + (partitionB lam : ℝ) := by
    cases N with
    | zero => simp [partitionB]
    | succ m =>
      simp only [partitionB]
      push_cast
      have hterm : ∀ i : Fin (m + 1),
          (i : ℝ) * (complementPartition s lam i : ℝ) =
          (i : ℝ) * (s : ℝ) - (i : ℝ) * (lam (Fin.rev i) : ℝ) := by
        intro i
        have hcast : (complementPartition s lam i : ℝ) = (s : ℝ) - (lam (Fin.rev i) : ℝ) := by
          simp only [complementPartition]; exact Nat.cast_sub (hs (Fin.rev i))
        rw [hcast]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum_i : ∑ i : Fin (m + 1), (i : ℝ) = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
        have htri : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range (n + 1), k = (n + 1) * n := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]; ring
        have hnat : 2 * ∑ i : Fin (m + 1), (i : ℕ) = (m + 1) * m := by
          rw [Fin.sum_univ_eq_sum_range (fun k => k)]
          exact htri m
        have hcast : (2 : ℝ) * ∑ i : Fin (m + 1), (i : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      have hsum_rev : ∑ i : Fin (m + 1), (i : ℝ) * (lam (Fin.rev i) : ℝ) =
          (m : ℝ) * (∑ j : Fin (m + 1), (lam j : ℝ)) - ∑ j : Fin (m + 1), (j : ℝ) * (lam j : ℝ) := by
        have h1 : ∑ i : Fin (m + 1), (i : ℝ) * (lam (Fin.rev i) : ℝ) =
            ∑ j : Fin (m + 1), ((Fin.rev j : ℕ) : ℝ) * (lam j : ℝ) := by
          refine Equiv.sum_comp Fin.revPerm (fun i => (i : ℝ) * (lam (Fin.rev i) : ℝ)) |>.symm.trans ?_
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [h1]
        have hval : ∀ j : Fin (m + 1), ((Fin.rev j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
          intro j
          have hsub : m + 1 - ((j : ℕ) + 1) = m - (j : ℕ) := by omega
          rw [Fin.val_rev, hsub, Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
        simp_rw [hval, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_i, hsum_rev]
      push_cast
      ring
  simp only [jackEigenvalue]
  rw [hbconj, hb, hsum]
  ring

private lemma isJackPoly_complementPoly {N : ℕ} {α : ℝ} {lam : Fin N → ℕ} {s : ℕ}
    (hlam : IsPartition lam) (hs : ∀ i : Fin N, lam i ≤ s)
    {P : MvPolynomial (Fin N) ℝ} (hP : IsJackPoly α lam P) :
    IsJackPoly α (complementPartition s lam) (complementPoly s P) := by
  have htri : IsMonicTriangular (complementPartition s lam) (complementPoly s P) :=
    isMonicTriangular_complementPoly hlam hs hP.1
  refine ⟨htri, ?_⟩
  rcases htri with ⟨t, u, ht, hcomp_eq⟩
  let Q := complementPoly s P
  have hQ_eig_nz : ∀ x : Fin N → ℝ, Function.Injective x → (∀ i : Fin N, x i ≠ 0) →
      laplaceBeltramiEval α Q x =
        jackEigenvalue α (complementPartition s lam) * MvPolynomial.eval x Q := by
    intro x hx hnz
    let z : Fin N → ℝ := fun i => (x i)⁻¹
    have hz_inj : Function.Injective z := fun i j h => hx (inv_injective h)
    have hP_bounds := support_le_of_isMonicTriangular hs hP.1
    have hP_le := hP_bounds.1
    have hP_deg := hP_bounds.2
    let D_det : ℝ := (∏ r : Fin N, x r) ^ s
    have hP_eig : laplaceBeltramiEval α P z = jackEigenvalue α lam * MvPolynomial.eval z P :=
      hP.2 z hz_inj
    have hEuler : ∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P) =
        (∑ i : Fin N, (lam i : ℝ)) * MvPolynomial.eval z P := by
      have h1 := euler_homogeneous P (∑ i : Fin N, lam i) hP_deg z
      simpa using h1
    -- Expand laplaceBeltramiEval α Q x
    have h2nd : ∑ i : Fin N, (x i) ^ 2 *
          MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) =
        D_det * ((N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
          2 * ((s : ℝ) - 1) * (∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
          ∑ i : Fin N, (z i) ^ 2 *
            MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) := by
      have hterm : ∀ i : Fin N,
          (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) =
          D_det * ((s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
            2 * ((s : ℝ) - 1) * (z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
            (z i) ^ 2 * MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) := by
        intro i
        have := eval_pderiv2_complementPoly s P hP_le x hnz i
        simpa [Q, D_det, z, mul_assoc] using this
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h1st : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i Q) =
        D_det * ((s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P -
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) := by
      have hterm : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
          ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i Q) =
          D_det * ((s : ℝ) * (x i / (x i - x j)) * MvPolynomial.eval z P -
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) := by
        intro i j hj
        have hxi := hnz i
        have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
        have hne : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
        rw [show Q = complementPoly s P from rfl, eval_pderiv_complementPoly s P hP_le x hnz i]
        change ((x i) ^ 2 / (x i - x j)) * (D_det * ((s : ℝ) * (x i)⁻¹ * MvPolynomial.eval z P -
          ((x i)⁻¹) ^ 2 * MvPolynomial.eval z (MvPolynomial.pderiv i P))) = _
        field_simp [hxi, hne]
      simp_rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hterm i j hj]
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      have hsum1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (s : ℝ) * (x i / (x i - x j)) * MvPolynomial.eval z P =
          (s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P := by
        have : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (s : ℝ) * (x i / (x i - x j)) * MvPolynomial.eval z P =
            (s : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) *
              MvPolynomial.eval z P := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [this, sum_x_div_sub x hx]
      rw [hsum1]
    have hcancel : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        -(1 / (x i - x j)) - (z i) ^ 2 / (z i - z j) = -(z i) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
      have hxi := hnz i
      have hxj := hnz j
      have hne_x : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
      have hne_x' : x j - x i ≠ 0 := sub_ne_zero.2 fun h => hij (hx h.symm)
      have hsub_z : z i - z j = (x j - x i) / (x i * x j) := by
        simp only [z]; field_simp [hxi, hxj]
      rw [hsub_z]
      simp only [z]
      field_simp [hxi, hxj, hne_x, hne_x']
      ring
    have hsum_cancel :
        -(∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((z i) ^ 2 / (z i - z j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) =
        -((N : ℝ) - 1) * ∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P) := by
      have hcomb :
          -(∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) -
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((z i) ^ 2 / (z i - z j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (-(1 / (x i - x j)) - (z i) ^ 2 / (z i - z j)) *
              MvPolynomial.eval z (MvPolynomial.pderiv i P) := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcomb]
      have hstep : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (-(1 / (x i - x j)) - (z i) ^ 2 / (z i - z j)) *
              MvPolynomial.eval z (MvPolynomial.pderiv i P) =
          ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i,
            (-(z i)) * MvPolynomial.eval z (MvPolynomial.pderiv i P) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by rw [hcancel i j hj]
      rw [hstep]
      cases N with
      | zero => simp
      | succ m =>
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    have hP_eig_unfold :
        (α / 2) * (∑ i : Fin N, (z i) ^ 2 *
          MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) =
        jackEigenvalue α lam * MvPolynomial.eval z P -
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((z i) ^ 2 / (z i - z j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P) := by
      simp only [laplaceBeltramiEval] at hP_eig
      linarith
    have hQ_eval : MvPolynomial.eval x Q = D_det * MvPolynomial.eval z P :=
      eval_complementPoly_real s P hP_le x hnz
    rw [laplaceBeltramiEval, h2nd, h1st, hQ_eval, jackEigenvalue_complementPartition α s lam hs]
    have hstep1 :
        (α / 2) * (D_det * ((N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
          2 * ((s : ℝ) - 1) * (∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
          ∑ i : Fin N, (z i) ^ 2 *
            MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)))) +
        D_det * ((s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P -
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) =
        D_det * ((α / 2) * (N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
          α * ((s : ℝ) - 1) * (∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
          (α / 2) * (∑ i : Fin N, (z i) ^ 2 *
            MvPolynomial.eval z (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) +
          (s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P -
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) := by ring
    rw [hstep1, hP_eig_unfold]
    have hstep2 :
        (α / 2) * (N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
        α * ((s : ℝ) - 1) * (∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
        (jackEigenvalue α lam * MvPolynomial.eval z P -
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((z i) ^ 2 / (z i - z j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
        (s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P -
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P) =
        (α / 2) * (N : ℝ) * (s : ℝ) * ((s : ℝ) - 1) * MvPolynomial.eval z P -
        α * ((s : ℝ) - 1) * (∑ i : Fin N, z i * MvPolynomial.eval z (MvPolynomial.pderiv i P)) +
        jackEigenvalue α lam * MvPolynomial.eval z P +
        (s : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) * MvPolynomial.eval z P +
        (-(∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (1 / (x i - x j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) -
         ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((z i) ^ 2 / (z i - z j)) * MvPolynomial.eval z (MvPolynomial.pderiv i P)) := by ring
    rw [hstep2, hsum_cancel, hEuler]
    ring
  -- Extend from nonzero-injective x to all injective x via polynomial identity
  let DQ : MvPolynomial (Fin N) ℝ :=
    DPoly α (complementPartition s lam) + ∑ μ ∈ t, u μ • DPoly α μ
  have hDQ_eval : ∀ x : Fin N → ℝ, Function.Injective x →
      laplaceBeltramiEval α Q x = MvPolynomial.eval x DQ := by
    intro x hx
    change laplaceBeltramiEval α (complementPoly s P) x = _
    rw [hcomp_eq, laplaceBeltramiEval_add, laplaceBeltramiEval_sum, map_add, map_sum]
    congr 1
    · exact eval_DPoly α (complementPartition s lam) x hx
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [laplaceBeltramiEval_smul, eval_smul_real, eval_DPoly α μ x hx]
  have hDQ_eq : DQ = jackEigenvalue α (complementPartition s lam) • Q := by
    apply sub_eq_zero.1
    apply mvPoly_eq_zero_of_eval_injective_nonzero
    intro x hx hnz
    rw [map_sub, eval_smul_real, ← hDQ_eval x hx, hQ_eig_nz x hx hnz, sub_self]
  intro x hx
  rw [hDQ_eval x hx, hDQ_eq, eval_smul_real]

end Mo417959Proof

theorem OMA.solution : type_of% @OMA.S_mo_417959.main := by
  intro N α hα lam hlam s hs
  constructor
  · obtain ⟨P, hP⟩ := Mo417959Proof.isJackPoly_exists hα hlam
    exact ⟨P, hP, fun Q hQ => Mo417959Proof.isJackPoly_unique hα hlam hQ hP⟩
  · intro P Q hP hQ x hx
    have hcomp_part : IsPartition (complementPartition s lam) :=
      Mo417959Proof.isPartition_complementPartition s hlam
    have hcomp_jack : IsJackPoly α (complementPartition s lam)
        (Mo417959Proof.complementPoly s P) :=
      Mo417959Proof.isJackPoly_complementPoly hlam hs hP
    have hQ_eq : Q = Mo417959Proof.complementPoly s P :=
      Mo417959Proof.isJackPoly_unique hα hcomp_part hQ hcomp_jack
    rw [hQ_eq]
    have hP_le := (Mo417959Proof.support_le_of_isMonicTriangular hs hP.1).1
    exact (Mo417959Proof.aeval_complementPoly s P hP_le x hx).symm
