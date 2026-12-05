import OMAStatements.S_mo_88500

namespace OMA.S_mo_88500

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

private abbrev Coord (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin (n + 1)) k

private abbrev Forms (k : Type*) [Field k] (n d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d

private abbrev Piece (I : Ideal (Coord k n)) (d : ℕ) := Forms k n d ⧸ equations I d

private abbrev IsHomIdeal (I : Ideal (Coord k n)) : Prop :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

private instance (d : ℕ) : Module.Finite k (Forms k n d) := by
  exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin (n + 1)) k d)

private theorem eqns_mono {I J : Ideal (Coord k n)} (hIJ : I ≤ J) (d : ℕ) :
    equations I d ≤ equations J d := fun _ h => hIJ h

private theorem hf_antitone {I J : Ideal (Coord k n)} (hIJ : I ≤ J) (d : ℕ) :
    hilbertFunction J d ≤ hilbertFunction I d := by
  let f := Submodule.factor (eqns_mono hIJ d)
  exact LinearMap.finrank_le_finrank_of_surjective (f := f) (Submodule.factor_surjective _)

private theorem homComponent_mul {a b : Coord k n} {e d : ℕ} (ha : a.IsHomogeneous e) :
    homogeneousComponent (e + d) (a * b) = a * homogeneousComponent d b := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  simpa only [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply] using
    (DirectSum.coe_decompose_mul_add_of_left_mem (MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) k) (a := a) (b := b) (j := d) ha)

private theorem irr_power_membership {d m : ℕ} {p : Coord k n}
    (hp : p.IsHomogeneous d) (hm : m ≤ d) : p ∈ irrelevantIdeal k n ^ m := by
  have h : p ∈ irrelevantIdeal k n ^ d := by
    apply (Ideal.mem_span_pow_iff_exists_isHomogeneous X p).mpr
    exact ⟨MvPolynomial.map C p, hp.map C, by rw [← eval₂_eq_eval_map]; exact aeval_X_left_apply p⟩
  apply (Ideal.pow_le_pow_right hm : irrelevantIdeal k n ^ d ≤ irrelevantIdeal k n ^ m) h

private theorem exists_regular_linear [Infinite k] (I : Ideal (Coord k n))
    (hI : IsSaturated I) : ∃ x : Forms k n 1,
      ∀ p : Coord k n, (x : Coord k n) * p ∈ I → p ∈ I := by
  classical
  let primes := associatedPrimes (Coord k n) (Coord k n ⧸ I)
  let _ : Finite primes := associatedPrimes.finite (Coord k n) (Coord k n ⧸ I)
  have havoid (P : primes) : equations P.1 1 ≠ ⊤ := by
    intro habove
    have hvariables : irrelevantIdeal k n ≤ P.1 := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have h : (⟨X i, isHomogeneous_X k i⟩ : Forms k n 1) ∈ equations P.1 1 := by
        rw [habove]
        exact Submodule.mem_top
      exact h
    obtain ⟨hprime, z, hz⟩ := isAssociatedPrime_iff.mp P.2
    have hz_ne : z ≠ 0 := by
      intro hzero
      apply hprime.ne_top
      rw [hz, hzero, Submodule.colon_singleton_zero]
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply hz_ne
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hI 1
    apply Submodule.mem_colon.mpr
    intro a ha
    have hmem : a ∈ P.1 := hvariables (by simpa using ha)
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot] at hmem
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk I (a * p) = 0 at hmem
    change Ideal.Quotient.mk I (p * a) = 0
    simpa only [mul_comm] using hmem
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : primes => equations P.1 1) havoid
  refine ⟨x, fun p hp => ?_⟩
  by_contra hnot
  have hzero : (x : Coord k n) ∈
      {a : Coord k n | ∃ z : Coord k n ⧸ I, z ≠ 0 ∧ a • z = 0} := by
    refine ⟨Ideal.Quotient.mk I p, ?_, ?_⟩
    · exact fun h => hnot (Ideal.Quotient.eq_zero_iff_mem.mp h)
    · change Ideal.Quotient.mk I ((x : Coord k n) * p) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [← biUnion_associatedPrimes_eq_zero_divisors] at hzero
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hzero
  exact hx ⟨P, hP⟩ hxP

private theorem irr_pow_homogeneous (m : ℕ) :
    IsHomIdeal (irrelevantIdeal k n ^ m) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  have h : IsHomIdeal (irrelevantIdeal k n) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨1, isHomogeneous_X k i⟩
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ m ih =>
    rw [pow_succ]
    exact Ideal.IsHomogeneous.mul ih h

private theorem homogeneous_colon {I L : Ideal (Coord k n)}
    (hI : IsHomIdeal I) (hL : IsHomIdeal L) : IsHomIdeal (I.colon (L : Set _)) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  intro d p hp
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]
  apply Submodule.mem_colon.mpr
  intro a ha
  change homogeneousComponent d p * a ∈ I
  rw [← sum_homogeneousComponent a, Finset.mul_sum]
  apply I.sum_mem
  intro e _
  rw [mul_comm, ← homComponent_mul (homogeneousComponent_isHomogeneous e a)]
  have hae := homogeneousComponent_mem_of_mem hL ha e
  have h := Submodule.mem_colon.mp hp _ hae
  rw [smul_eq_mul, mul_comm] at h
  exact homogeneousComponent_mem_of_mem hI h _

private theorem saturate {I : Ideal (Coord k n)} (hI : IsHomIdeal I) :
    ∃ J : Ideal (Coord k n), I ≤ J ∧ IsHomIdeal J ∧ IsSaturated J ∧
      ∃ N : ℕ, ∀ d ≥ N, hilbertFunction I d = hilbertFunction J d := by
  let B := irrelevantIdeal k n
  let chain : ℕ →o Ideal (Coord k n) :=
    ⟨fun m => I.colon ((B ^ m : Ideal _) : Set _),
      fun _ _ h => Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right h)⟩
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Coord k n) (Coord k n)) chain
  let J := chain b
  have hIJ : I ≤ J := Ideal.le_colon
  have hJB : B ^ b * J ≤ I := by
    apply Ideal.mul_le.mpr
    intro a ha p hp
    exact mul_comm p a ▸ Submodule.mem_colon.mp hp a ha
  refine ⟨J, hIJ, homogeneous_colon hI (irr_pow_homogeneous b), ?_, ?_⟩
  · intro m p hp
    change p ∈ J.colon ((B ^ m : Ideal _) : Set _) at hp
    have hm : B ^ m * B ^ b ≤ I.colon {p} := by
      apply Ideal.mul_le.mpr
      intro a ha c hc
      apply Submodule.mem_colon_singleton.mpr
      have hpa := Submodule.mem_colon.mp hp a ha
      have h := Submodule.mem_colon.mp hpa c hc
      simpa only [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using h
    have hp' : p ∈ chain (m + b) := by
      apply Submodule.mem_colon.mpr
      intro a ha
      rw [pow_add] at ha
      have h := Submodule.mem_colon_singleton.mp (hm ha)
      simpa only [smul_eq_mul, mul_comm] using h
    rw [← hb (m + b) (by omega)] at hp'
    exact hp'
  · obtain ⟨c, hc⟩ := B.exists_pow_inf_eq_pow_smul (M := Coord k n) J
    have heq (d : ℕ) (hd : c ≤ d) :
        B ^ d ⊓ J = B ^ (d - c) * (B ^ c ⊓ J) := by
      simpa only [Ideal.smul_eq_mul, ← Ideal.one_eq_top, mul_one] using hc d hd
    refine ⟨b + c, fun d hd => ?_⟩
    have hinf : B ^ d ⊓ J ≤ I := by
      rw [heq d (by omega)]
      exact (mul_le_mul' (Ideal.pow_le_pow_right (by omega)) inf_le_right).trans hJB
    have he : equations I d = equations J d := by
      refine le_antisymm (eqns_mono hIJ d) ?_
      intro p hp
      exact hinf ⟨irr_power_membership p.2 le_rfl, hp⟩
    exact congrArg (fun p : Submodule k (Forms k n d) => Module.finrank k (Forms k n d ⧸ p)) he

private theorem cut_homogeneous {I : Ideal (Coord k n)} (hI : IsHomIdeal I)
    {x : Coord k n} {e : ℕ} (hx : x.IsHomogeneous e) :
    IsHomIdeal (I ⊔ Ideal.span {x}) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  refine Ideal.IsHomogeneous.sup hI (Ideal.homogeneous_span _ _ ?_)
  intro y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact ⟨e, hx⟩

private theorem hilbert_cut {I : Ideal (Coord k n)} (hI : IsHomIdeal I)
    {x : Coord k n} {e : ℕ} (hx : x.IsHomogeneous e)
    (hreg : ∀ p : Coord k n, x * p ∈ I → p ∈ I) (d : ℕ) :
    hilbertFunction I (e + d) =
      hilbertFunction I d + hilbertFunction (I ⊔ Ideal.span {x}) (e + d) := by
  let K := I ⊔ Ideal.span {x}
  let L : Forms k n d →ₗ[k] Forms k n (e + d) :=
    ((LinearMap.mulLeft k x).domRestrict (Forms k n d)).codRestrict
      (Forms k n (e + d)) (fun p => hx.mul p.2)
  let f : Piece I d →ₗ[k] Piece I (e + d) :=
    (equations I d).mapQ (equations I (e + d)) L
      (fun p hp => I.mul_mem_left x hp)
  let g : Piece I (e + d) →ₗ[k] Piece K (e + d) :=
    Submodule.factor (eqns_mono (show I ≤ K from le_sup_left) _)
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot (f := f)).mp
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨p, rfl⟩ := (equations I d).mkQ_surjective v
    change (equations I (e + d)).mkQ (L p) = 0 at hv
    change (equations I d).mkQ p = 0
    have hp : L p ∈ equations I (e + d) := (Submodule.Quotient.mk_eq_zero _).mp hv
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hreg p hp)
  have hg : Function.Surjective g := Submodule.factor_surjective _
  have hfg : Function.Exact f g := by
    intro v
    obtain ⟨p, rfl⟩ := (equations I (e + d)).mkQ_surjective v
    change (equations K (e + d)).mkQ p = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (p : Coord k n) ∈ K ↔ _
    constructor
    · intro hp
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      let qd : Forms k n d := ⟨homogeneousComponent d q, homogeneousComponent_mem _ _⟩
      refine ⟨(equations I d).mkQ qd, ?_⟩
      change (equations I (e + d)).mkQ (L qd) = (equations I (e + d)).mkQ p
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change x * homogeneousComponent d q - (p : Coord k n) ∈ I
      have h := congrArg (homogeneousComponent (e + d)) hab
      rw [map_add, mul_comm q x, homComponent_mul hx, homogeneousComponent_eq_self p.2] at h
      rw [← h, sub_add_cancel_right]
      exact I.neg_mem (homogeneousComponent_mem_of_mem hI ha _)
    · rintro ⟨w, hw⟩
      obtain ⟨q, rfl⟩ := (equations I d).mkQ_surjective w
      have hmem : (L q : Coord k n) ∈ K :=
        (show Ideal.span {x} ≤ K from le_sup_right)
          (Ideal.mem_span_singleton'.mpr ⟨(q : Coord k n), mul_comm _ _⟩)
      have he : (equations K (e + d)).mkQ (L q) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      have hg' := congrArg g hw
      change (equations K (e + d)).mkQ (L q) = (equations K (e + d)).mkQ p at hg'
      exact (Submodule.Quotient.mk_eq_zero (equations K (e + d))).mp (hg'.symm.trans he)
  have hrank := g.ker.finrank_quotient_add_finrank
  rw [(g.quotKerEquivOfSurjective hg).finrank_eq, hfg.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hf, add_comm] at hrank
  exact hrank.symm

private theorem hf_zero_iff {I : Ideal (Coord k n)} (d : ℕ) :
    hilbertFunction I d = 0 ↔ equations I d = ⊤ := by
  rw [hilbertFunction, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]

private theorem raw_hilbert (d : ℕ) :
    hilbertFunction (⊥ : Ideal (Coord k n)) d = (n + d).choose n := by
  classical
  have heq : equations (⊥ : Ideal (Coord k n)) d = ⊥ := by
    ext p
    change (p : Coord k n) ∈ (⊥ : Ideal (Coord k n)) ↔ p ∈ (⊥ : Submodule k (Forms k n d))
    rw [Ideal.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hilbertFunction, ((equations _ _).quotEquivOfEqBot heq).finrank_eq]
  let B := (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d
  let S : Set (Fin (n + 1) →₀ ℕ) := {p | p.degree = d}
  let e : S ≃ B :=
    Equiv.subtypeEquivRight fun p => by
      simp [S, B, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  let _ : Fintype S := Fintype.ofEquiv B e.symm
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank k (AddMonoidAlgebra.supported k k S) = _
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) S).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_congr e, Fintype.card_coe]
  rw [show B.card = (n + 1 + d - 1).choose d by
    simpa [B] using Finset.card_finsuppAntidiag_nat_eq_choose
      (s := (Finset.univ : Finset (Fin (n + 1)))) d]
  rw [show n + 1 + d - 1 = n + d by omega]
  simpa using (Nat.choose_symm (n := n + d) (k := d) (by omega : d ≤ n + d)).symm

private theorem hilbert_at_zero {I : Ideal (Coord k n)} (hI : I ≠ ⊤) :
    hilbertFunction I 0 = 1 := by
  have hle := hf_antitone (bot_le : (⊥ : Ideal (Coord k n)) ≤ I) 0
  rw [raw_hilbert (k := k), add_zero, Nat.choose_self] at hle
  have hpos : hilbertFunction I 0 ≠ 0 := by
    intro h
    have hall := (hf_zero_iff 0).mp h
    have h1 : (⟨1, isHomogeneous_one (Fin (n + 1)) k⟩ : Forms k n 0) ∈ equations I 0 := by
      rw [hall]
      exact Submodule.mem_top
    exact hI ((Ideal.eq_top_iff_one I).mpr h1)
  omega

private def quadricValue (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (d + r + 1).choose r + (d + r).choose r

private theorem quadricValue_one (r : ℕ) : quadricValue r 1 = r + 2 := by
  simp [quadricValue, Nat.choose_succ_self_right]

private theorem quadricValue_pos (r d : ℕ) : 0 < quadricValue r d := by
  cases d with
  | zero => simp [quadricValue]
  | succ d =>
    have h : 0 < (d + r + 1).choose r := Nat.choose_pos (by omega)
    simp only [quadricValue]
    omega

private theorem quadricValue_step (r d : ℕ) :
    quadricValue (r + 1) (d + 1) = quadricValue (r + 1) d + quadricValue r (d + 1) := by
  cases d with
  | zero =>
    simp only [quadricValue, zero_add, Nat.choose_self, Nat.choose_succ_self_right]
    omega
  | succ d =>
    simp only [quadricValue]
    rw [show d + 1 + (r + 1) = d + r + 2 by omega,
      show d + 1 + r = d + r + 1 by omega,
      show d + (r + 1) = d + r + 1 by omega]
    have hp₁ : (d + r + 3).choose (r + 1) =
        (d + r + 2).choose r + (d + r + 2).choose (r + 1) :=
      Nat.choose_succ_succ (d + r + 2) r
    have hp₂ : (d + r + 2).choose (r + 1) =
        (d + r + 1).choose r + (d + r + 1).choose (r + 1) :=
      Nat.choose_succ_succ (d + r + 1) r
    change (d + r + 3).choose (r + 1) + (d + r + 2).choose (r + 1) =
      ((d + r + 2).choose (r + 1) + (d + r + 1).choose (r + 1)) +
        ((d + r + 2).choose r + (d + r + 1).choose r)
    omega

private theorem quadric_hilbert {r : ℕ} {q : Coord k (r + 1)} (hq : q.IsHomogeneous 2)
    (hne : q ≠ 0) (d : ℕ) :
    hilbertFunction (Ideal.span {q}) (d + 2) = quadricValue r (d + 2) := by
  have hbot : IsHomIdeal (⊥ : Ideal (Coord k (r + 1))) := by
    let _ := MvPolynomial.gradedAlgebra (σ := Fin (r + 1 + 1)) (R := k)
    exact Ideal.IsHomogeneous.bot _
  have hc := hilbert_cut hbot hq (fun p hp => by
    rw [Ideal.mem_bot] at hp ⊢
    exact (mul_eq_zero.mp hp).resolve_left hne) d
  rw [bot_sup_eq, raw_hilbert, raw_hilbert] at hc
  rw [show 2 + d = d + 2 by omega,
    show r + 1 + (d + 2) = d + r + 3 by omega,
    show r + 1 + d = d + r + 1 by omega] at hc
  have hp₁ : (d + r + 3).choose (r + 1) =
      (d + r + 2).choose r + (d + r + 2).choose (r + 1) :=
    Nat.choose_succ_succ (d + r + 2) r
  have hp₂ : (d + r + 2).choose (r + 1) =
      (d + r + 1).choose r + (d + r + 1).choose (r + 1) :=
    Nat.choose_succ_succ (d + r + 1) r
  change _ = (d + 1 + r + 1).choose r + (d + 1 + r).choose r
  rw [show d + 1 + r + 1 = d + r + 2 by omega, show d + 1 + r = d + r + 1 by omega]
  omega

private theorem hilbert_base {I K : Ideal (Coord k n)}
    (h0 : hilbertFunction I 0 = 1)
    (hcut : ∀ d, hilbertFunction I (d + 1) = hilbertFunction I d + hilbertFunction K (d + 1))
    (N : ℕ) (hN : ∀ d ≥ N, hilbertFunction I d = quadricValue 0 d) :
    ∀ d, hilbertFunction I d = quadricValue 0 d := by
  have hmono : Monotone (hilbertFunction I) := monotone_nat_of_le_succ fun d => by
    rw [hcut d]; omega
  have hle (d : ℕ) : hilbertFunction I d ≤ 2 := by
    calc
      hilbertFunction I d ≤ hilbertFunction I (d + N + 1) := hmono (by omega)
      _ = 2 := by rw [hN _ (by omega)]; simp [quadricValue]
  have hlow : 2 ≤ hilbertFunction I 1 := by
    by_contra! hlt
    have hK : hilbertFunction K 1 = 0 := by
      have h := hcut 0
      simp only [Nat.zero_add] at h
      omega
    rw [hf_zero_iff] at hK
    have hB : irrelevantIdeal k n ≤ K := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hX : (⟨X i, isHomogeneous_X k i⟩ : Forms k n 1) ∈ equations K 1 := by
        rw [hK]
        exact Submodule.mem_top
      exact hX
    have hK' (d : ℕ) : hilbertFunction K (d + 1) = 0 := by
      apply (hf_zero_iff _).mpr
      apply eq_top_iff.mpr
      intro p _
      change (p : Coord k n) ∈ K
      have hp : (p : Coord k n) ∈ irrelevantIdeal k n ^ 1 :=
        irr_power_membership p.2 (by omega)
      rw [pow_one] at hp
      exact hB hp
    have hall (d : ℕ) : hilbertFunction I d = 1 := by
      induction d with
      | zero => exact h0
      | succ d ih => rw [hcut, ih, hK', add_zero]
    have h := hN (N + 1) (by omega)
    rw [hall, quadricValue, Nat.choose_zero_right, Nat.choose_zero_right] at h
    omega
  intro d
  cases d with
  | zero => exact h0
  | succ d =>
    have h := hmono (show 1 ≤ d + 1 by omega)
    simp only [quadricValue, Nat.choose_zero_right]
    have := hle (d + 1)
    omega

private theorem hilbert_from_eventual [Infinite k] (r : ℕ) {I : Ideal (Coord k n)}
    (hI : IsHomIdeal I) (hSat : IsSaturated I)
    (h : ∃ N : ℕ, ∀ d ≥ N, hilbertFunction I d = quadricValue r d) :
    ∀ d, hilbertFunction I d = quadricValue r d := by
  induction r generalizing I with
  | zero =>
    obtain ⟨N, hN⟩ := h
    have hI' : I ≠ ⊤ := by
      intro htop
      have hz := (hf_zero_iff (I := I) N).mpr (by simp [equations, htop])
      rw [hN _ le_rfl] at hz
      exact (quadricValue_pos 0 N).ne' hz
    obtain ⟨x, hx⟩ := exists_regular_linear I hSat
    exact hilbert_base (hilbert_at_zero hI')
      (fun d => by simpa only [Nat.add_comm 1 d] using hilbert_cut hI x.2 hx d) N hN
  | succ r ih =>
    obtain ⟨N, hN⟩ := h
    have hI' : I ≠ ⊤ := by
      intro htop
      have hz := (hf_zero_iff (I := I) N).mpr (by simp [equations, htop])
      rw [hN _ le_rfl] at hz
      exact (quadricValue_pos (r + 1) N).ne' hz
    obtain ⟨x, hx⟩ := exists_regular_linear I hSat
    let K := I ⊔ Ideal.span {(x : Coord k n)}
    have hcut (d : ℕ) :
        hilbertFunction I (d + 1) = hilbertFunction I d + hilbertFunction K (d + 1) := by
      simpa only [Nat.add_comm 1 d] using hilbert_cut hI x.2 hx d
    obtain ⟨J, hKJ, hJ, hJsat, M, hM⟩ := saturate (cut_homogeneous hI x.2)
    have hJe : ∃ T : ℕ, ∀ d ≥ T, hilbertFunction J d = quadricValue r d := by
      refine ⟨N + M + 1, fun d hd => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      change hilbertFunction J (d + 1) = quadricValue r (d + 1)
      have hc := hcut d
      rw [hN _ (by omega), hN d (by omega), hM _ (by omega), quadricValue_step] at hc
      omega
    have hJall := ih hJ hJsat hJe
    let discrepancy (d : ℕ) : ℤ := (hilbertFunction I d : ℤ) - (quadricValue (r + 1) d : ℤ)
    have hmono : Monotone discrepancy := monotone_nat_of_le_succ fun d => by
      have hle := hf_antitone hKJ (d + 1)
      rw [hJall] at hle
      change quadricValue r (d + 1) ≤ hilbertFunction K (d + 1) at hle
      dsimp [discrepancy]
      rw [hcut, quadricValue_step]
      omega
    intro d
    have hlow := hmono (Nat.zero_le d)
    have hhigh := hmono (show d ≤ d + N by omega)
    dsimp [discrepancy] at hlow hhigh
    rw [hilbert_at_zero hI'] at hlow
    change (1 : ℤ) - 1 ≤ _ at hlow
    rw [hN (d + N) (by omega)] at hhigh
    omega

end OMA.S_mo_88500

open OMA.S_mo_88500

theorem OMA.solution : type_of% @OMA.S_mo_88500.main := by
  intro k _ _ r n Y q hY hSat hq hqirr h
  have heq : linearSpanEquations Y = equations Y 1 := by
    apply le_antisymm
    · exact sSup_le (fun _ hW => hW)
    · exact le_sSup (show equations Y 1 ≤ equations Y 1 from le_rfl)
  have he : ∃ N : ℕ, ∀ d ≥ N, hilbertFunction Y d = quadricValue r d := by
    obtain ⟨N, hN⟩ := h
    refine ⟨N + 2, fun d hd => ?_⟩
    have hd' : d - 2 + 2 = d := by omega
    rw [hN d (by omega), ← hd']
    exact quadric_hilbert hq hqirr.ne_zero _
  have h1 := hilbert_from_eventual r hY hSat he 1
  rw [quadricValue_one] at h1
  exact (congrArg (fun p : Submodule k (Forms k n 1) =>
    Module.finrank k (Forms k n 1 ⧸ p)) heq).trans h1
