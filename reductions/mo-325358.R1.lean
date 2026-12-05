import OMAStatements.S_mo_325358

/-!
# Finite groups and prime-power indices in Sun's coset cover question

We translate a private point of the distinguished coset to the identity.
The other cosets then avoid the identity and cover the complement of a subgroup.
Neumann's lemma permits passage to a common finite quotient.

For prime-power index a Sylow subgroup is transitive on the distinguished
cosets. At mixed index the prime contributions add whenever the corresponding
Sylow subgroups meet disjoint families of competitors. Two elements of coprime
orders in a single coset missing the identity must fail to commute.

The bound by a power of two uses the multilinear rank method of Benjamin
Sambale, "On the complement of a union of cosets", arXiv:2609.09052,
Lemma 4 and Theorem 3. Here a transversal gives the diagonal matrix directly.
For the abelian case see Lettl and Sun, Acta Arith. 131 (2008), 341–350.
For the small-cover range in p-groups see Sambale and Tărnăuceanu,
J. Algebraic Combin. 55 (2022), 979–987, Theorem 6 and the following remark.

Original question: Zhi-Wei Sun, https://mathoverflow.net/questions/325358
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_325358_R1

open Pointwise
open OMA.S_mo_325358 (mycielski)

/-- Transfer an index bound from finite groups to arbitrary groups. Its
second argument counts the competitors and may increase when cosets are restored. -/
theorem of_finite_punctured (C : ℕ → ℕ → Prop)
    (hmono : ∀ {d m n}, m ≤ n → C d m → C d n)
    (h : ∀ (G : Type) [Group G] [Finite G] (D : Subgroup G)
      (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
      (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) →
      C D.index (Fintype.card I))
    {G : Type} [Group G] {k : ℕ} (a : Fin k → G) (H : Fin k → Subgroup G) (t : Fin k)
    (hcover : (⋃ s, a s • (H s : Set G)) = Set.univ)
    (hprivate : (⋃ s ∈ {s : Fin k | s ≠ t}, a s • (H s : Set G)) ≠ Set.univ) :
    C (H t).index (k - 1) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : G, ∀ s, s ≠ t → (a s)⁻¹ * w ∉ H s := by
    simpa [Set.eq_univ_iff_forall, mem_leftCoset_iff] using hprivate
  have hcover' : ⋃ s ∈ (Finset.univ : Finset (Fin k)), a s • (H s : Set G) = Set.univ := by
    simpa using hcover
  have hfinite := Subgroup.leftCoset_cover_filter_FiniteIndex hcover'
  have hc : ∀ x : G, ∃ s : Fin k, (H s).FiniteIndex ∧ (a s)⁻¹ * x ∈ H s := by
    simpa [Set.eq_univ_iff_forall, mem_leftCoset_iff] using hfinite
  obtain ⟨s, hs, hsw⟩ := hc w
  have hst : s = t := by by_contra hn; exact hw s hn hsw
  subst s
  let J := {i : Fin k // (H i).FiniteIndex}
  let L : Subgroup G := ⨅ i : J, H i.val
  have : L.FiniteIndex := Subgroup.finiteIndex_iInf fun (i : J) => i.property
  let N := L.normalCore
  let π := QuotientGroup.mk' N
  have hker (i : Fin k) (hi : (H i).FiniteIndex) : π.ker ≤ H i := by
    rw [QuotientGroup.ker_mk']
    exact L.normalCore_le.trans (iInf_le (fun j : J => H j.val) ⟨i, hi⟩)
  have hmem (i : Fin k) (hi : (H i).FiniteIndex) (x : G) :
      π x ∈ (H i).map π ↔ x ∈ H i := by
    change x ∈ ((H i).map π).comap π ↔ _
    rw [Subgroup.comap_map_eq_self (hker i hi)]
  let I := {i : Fin k // i ≠ t ∧ (H i).FiniteIndex}
  let b (i : I) := π (w⁻¹ * a i)
  let K (i : I) := (H i).map π
  have hav (i : I) : (b i)⁻¹ ∉ K i := by
    change (π (w⁻¹ * a i))⁻¹ ∉ (H i).map π
    rw [← map_inv, hmem i i.property.2, mul_inv_rev, inv_inv]
    exact hw i i.property.1
  have hcov (y : G ⧸ N) (hy : y ∉ (H t).map π) : ∃ i : I, (b i)⁻¹ * y ∈ K i := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨i, hi, hix⟩ := hc (w * x)
    have hit : i ≠ t := by
      intro he
      subst i
      apply hy
      apply (hmem t hs x).2
      exact (H t).mul_mem_cancel_left hsw |>.1 (by simpa only [mul_assoc] using hix)
    refine ⟨⟨i, hit, hi⟩, ?_⟩
    change (π (w⁻¹ * a i))⁻¹ * π x ∈ (H i).map π
    rw [← map_inv, ← map_mul, hmem i hi, mul_inv_rev, inv_inv, mul_assoc]
    exact hix
  have hbound := h (G ⧸ N) ((H t).map π) I b K hav hcov
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N) (hker t hs)] at hbound
  have hcard : Fintype.card I ≤ Fintype.card {i : Fin k // i ≠ t} :=
    Fintype.card_le_of_injective (fun i : I => (⟨i.val, i.property.1⟩ : {j : Fin k // j ≠ t}))
      (fun _ _ hij => Subtype.ext (congrArg (fun z : {j : Fin k // j ≠ t} => z.val) hij))
  have hrel : Fintype.card {i : Fin k // i ≠ t} = k - 1 := by
    rw [Fintype.card_subtype_compl fun i : Fin k => i = t]
    simp
  exact hmono (hcard.trans_eq hrel) hbound

/-- The rank of a diagonal product of coordinate differences is bounded by the
number of squarefree monomials. -/
private theorem diagonal_card {X I : Type} [Fintype X] [Fintype I]
    (u v : X → I → ℚ) (hon : ∀ x i, u x i ≠ v x i)
    (hoff : ∀ x y, x ≠ y → ∃ i, u x i = v y i) :
    Fintype.card X ≤ 2 ^ Fintype.card I := by
  classical
  let A : Matrix X (Finset I) ℚ := fun x s => ∏ i ∈ s, u x i
  let B : Matrix (Finset I) X ℚ := fun s y => ∏ i ∈ sᶜ, -v y i
  let d (x : X) : ℚ := ∏ i, (u x i - v x i)
  have hmul (x y : X) : (A * B) x y = ∏ i, (u x i - v y i) := by
    rw [Matrix.mul_apply]
    simpa only [A, B, sub_eq_add_neg] using
      (Fintype.prod_add (u x) (fun i => -v y i)).symm
  have hmat : A * B = Matrix.diagonal d := by
    ext x y
    rw [hmul]
    by_cases hxy : x = y
    · subst y; simp [d]
    · obtain ⟨i, hi⟩ := hoff x y hxy
      rw [Matrix.diagonal_apply_ne _ hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi)
  have hd (x : X) : d x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hon x i)
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hmat, Matrix.rank_diagonal] at hr
  simpa [hd] using hr

/-- Distinct cosets of the distinguished subgroup give distinct rows. -/
theorem exponential_index {G I : Type} [Group G] [Finite G] [Fintype I]
    (D : Subgroup G) (a : I → G) (K : I → Subgroup G)
    (hav : ∀ i, (a i)⁻¹ ∉ K i) (hcov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) :
    D.index ≤ 2 ^ Fintype.card I := by
  classical
  let X := G ⧸ D
  let _ := Fintype.ofFinite X
  let _ (i : I) := Fintype.ofFinite (G ⧸ K i)
  let label (i : I) (x : G ⧸ K i) : ℚ := ((Fintype.equivFin _ x).val : ℕ)
  have hinj (i : I) : Function.Injective (label i) := by
    intro x y hxy
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    exact_mod_cast (show ((Fintype.equivFin _ x).val : ℚ) = ((Fintype.equivFin _ y).val : ℚ) from hxy)
  let u (x : X) (i : I) := label i (QuotientGroup.mk x.out)
  let v (y : X) (i : I) := label i (QuotientGroup.mk (y.out * a i))
  have hon (x : X) (i : I) : u x i ≠ v x i := by
    intro he
    have hm := QuotientGroup.eq.mp ((hinj i he).symm)
    exact hav i (by simpa [mul_assoc] using hm)
  have hoff (x y : X) (hxy : x ≠ y) : ∃ i, u x i = v y i := by
    have hnot : y.out⁻¹ * x.out ∉ D := by
      intro hm
      exact hxy (by simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hm).symm)
    obtain ⟨i, hi⟩ := hcov _ hnot
    refine ⟨i, congrArg (label i) (Eq.symm (QuotientGroup.eq.mpr ?_))⟩
    simpa [mul_assoc] using hi
  simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card] using diagonal_card u v hon hoff

/-- On restriction to a subgroup, charge only the cosets that meet it. -/
theorem restrict_count {G I : Type} [Group G] [Fintype I]
    (D L : Subgroup G) (a : I → G) (K : I → Subgroup G)
    (hav : ∀ i, (a i)⁻¹ ∉ K i) (hcov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i)
    (r : ℕ) (hL : ∀ (J : Type) [Fintype J] (b : J → L) (T : J → Subgroup L),
      (∀ j, (b j)⁻¹ ∉ T j) → (∀ x ∉ D.subgroupOf L, ∃ j, (b j)⁻¹ * x ∈ T j) →
      r ≤ Fintype.card J) :
    r ≤ Nat.card {i : I // ∃ x : L, (a i)⁻¹ * (x : G) ∈ K i} := by
  classical
  let J := {i : I // ∃ x : L, (a i)⁻¹ * (x : G) ∈ K i}
  let b (j : J) : L := j.property.choose
  have hb (j : J) : (a j)⁻¹ * (b j : G) ∈ K j := j.property.choose_spec
  apply (hL J b (fun j => (K j).subgroupOf L) ?_ ?_).trans_eq Nat.card_eq_fintype_card.symm
  · intro j hj
    apply hav j
    have hmul := (K j).mul_mem (hb j) (show (b j : G)⁻¹ ∈ K j from hj)
    simpa only [mul_inv_cancel_right] using hmul
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    let j : J := ⟨i, x, hi⟩
    refine ⟨j, ?_⟩
    change (b j : G)⁻¹ * (x : G) ∈ K j
    apply ((K j).mul_mem_cancel_left (hb j)).mp
    simpa [mul_assoc] using hi

/-- The index of the intersection in a Sylow subgroup contains the entire
prime-power part of the original index. -/
theorem pow_dvd_relative {G : Type} [Group G] [Finite G] (D : Subgroup G)
    {p e : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (he : p ^ e ∣ D.index) :
    p ^ e ∣ D.relIndex P := by
  have h := he.trans (Subgroup.index_dvd_of_le (show D ⊓ P.toSubgroup ≤ D from inf_le_left))
  rw [← Subgroup.relIndex_mul_index (show D ⊓ P.toSubgroup ≤ P.toSubgroup from inf_le_right),
    Subgroup.inf_relIndex_right] at h
  exact (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm.dvd_of_dvd_mul_right h

theorem sylow_relative_eq {G : Type} [Group G] [Finite G] (D : Subgroup G)
    {p e : ℕ} [Fact p.Prime] (P : Sylow p G) (he : p ^ e = D.index) :
    D.relIndex P = D.index := by
  have hle := Subgroup.relIndex_le_of_le_right (H := D) (K := P.toSubgroup)
    (L := ⊤) le_top (by rw [Subgroup.relIndex_top_right]; exact D.index_ne_zero_of_finite)
  rw [Subgroup.relIndex_top_right] at hle
  refine le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero (D.subgroupOf P).index_ne_zero_of_finite) ?_)
  simpa only [he] using pow_dvd_relative D P (dvd_of_eq he)

theorem mycielski_prime_power {p e : ℕ} (hp : p.Prime) :
    mycielski (p ^ e) = e * (p - 1) := by
  by_cases he : e = 0
  · simp [he, mycielski]
  · simp [mycielski, Nat.primeFactors_prime_pow he hp, hp.factorization_self]

/-- Every coset meeting a finite p-group in this cover has index at least p
there, including the distinguished subgroup when it is proper. -/
theorem pgroup_lower_bound {G I : Type} [Group G] [Finite G] [Fintype I]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) (D : Subgroup G) (hD : D ≠ ⊤)
    (a : I → G) (K : I → Subgroup G) (hav : ∀ i, (a i)⁻¹ ∉ K i)
    (hcov : ∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) : p - 1 ≤ Fintype.card I := by
  classical
  let T : Option I → Subgroup G := Option.elim' D K
  let b : Option I → G := Option.elim' 1 a
  have hc : ⋃ i ∈ (Finset.univ : Finset (Option I)), b i • (T i : Set G) = Set.univ := by
    simp only [Set.eq_univ_iff_forall, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, mem_leftCoset_iff]
    intro x
    by_cases hx : x ∈ D
    · exact ⟨none, by simpa [T, b] using hx⟩
    · obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨some i, hi⟩
  obtain ⟨i, _, _, hi⟩ := Subgroup.exists_index_le_card_of_leftCoset_cover hc
  have hn : T i ≠ ⊤ := by
    cases i with
    | none => exact hD
    | some i => exact fun h => hav i (by rw [show K i = ⊤ from h]; trivial)
  obtain ⟨e, he⟩ := hG.index (T i)
  have hgt := (T i).one_lt_index_of_ne_top hn
  have hpow : p ≤ (T i).index := by
    rw [he]
    exact le_self_pow₀ hp.out.one_le (by rintro rfl; simp_all)
  simp only [Finset.card_univ, Fintype.card_option] at hi
  omega

/-- For the original cover, the index is at most 2 to the power k-1 and each
of its prime divisors is at most k. These bounds need no open hypotheses. -/
theorem index_bounds {G : Type} [Group G] {k : ℕ} (a : Fin k → G)
    (H : Fin k → Subgroup G) (t : Fin k)
    (hc : (⋃ s, a s • (H s : Set G)) = Set.univ)
    (ht : (⋃ s ∈ {s : Fin k | s ≠ t}, a s • (H s : Set G)) ≠ Set.univ) :
    (H t).index ≤ 2 ^ (k - 1) ∧ ∀ p : ℕ, p.Prime → p ∣ (H t).index → p ≤ k := by
  classical
  have hk : k - 1 + 1 = k := by have := t.isLt; omega
  let C (d m : ℕ) := d ≤ 2 ^ m ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ m + 1
  suffices hb : C (H t).index (k - 1) by simpa only [C, hk] using hb
  apply of_finite_punctured C (fun h hC => ⟨hC.1.trans (Nat.pow_le_pow_right (by decide) h),
    fun p hp hd => (hC.2 p hp hd).trans (Nat.add_le_add_right h 1)⟩) _ a H t hc ht
  intro Q _ _ D I _ b K hav hcov
  refine ⟨exponential_index D b K hav hcov, ?_⟩
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p Q := Classical.choice inferInstance
  have hproper : D.subgroupOf P ≠ ⊤ := by
    intro heq
    have hle := Subgroup.relIndex_eq_one.mp (Subgroup.index_eq_one.mpr heq : D.relIndex P = 1)
    exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hle))
  have hsmall := restrict_count D P b K hav hcov (p - 1) (fun _ _ b' K' hb' hcov' =>
    pgroup_lower_bound P.isPGroup' (D.subgroupOf P) hproper b' K' hb' hcov')
  have hb := hsmall.trans (Nat.card_eq_fintype_card.trans_le (Fintype.card_subtype_le _))
  omega

/-- Minimality of a transitive p-group puts the stabilizer in its Frattini subgroup. -/
theorem le_frattini_of_minimal {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (D : Subgroup G)
    (hmin : ∀ L : Subgroup G, D.relIndex L = D.index → L = ⊤) : D ≤ frattini G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  simp only [frattini, Order.radical, le_iInf_iff, Set.mem_ofPred_eq]
  intro M hM
  by_contra hn
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent) hM
  have hsup : D ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right (fun he => hn (he ▸ le_sup_left)))
  have hMD : M.relIndex D = M.index := by
    rw [← Subgroup.relIndex_sup_right D M, hsup, Subgroup.relIndex_top_right]
  have hleft := Subgroup.relIndex_mul_index (show D ⊓ M ≤ D from inf_le_left)
  have hright := Subgroup.relIndex_mul_index (show D ⊓ M ≤ M from inf_le_right)
  rw [Subgroup.inf_relIndex_left, hMD, Nat.mul_comm] at hleft
  rw [Subgroup.inf_relIndex_right] at hright
  exact hM.1 (hmin M (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero M.index_ne_zero_of_finite)
    (hright.trans hleft.symm)))

/-- The cost of the p-part of the index is at most the cost of the index
inside any Sylow p-subgroup. -/
theorem sylow_cost {G : Type} [Group G] [Finite G] (D : Subgroup G)
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) :
    D.index.factorization p * (p - 1) ≤ mycielski (D.relIndex P) := by
  obtain ⟨e, he⟩ := P.isPGroup'.index (D.subgroupOf P)
  change D.relIndex P = p ^ e at he
  rw [he, mycielski_prime_power hp.out]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
  rw [← he]
  exact pow_dvd_relative D P (Nat.ordProj_dvd _ _)

/-- Two commuting elements from distinct primary subgroups cannot lie in the
same coset missing the identity. A CRT exponent recovers the first factor. -/
theorem not_commute_in_coset {G : Type} [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (P : Sylow p G) (Q : Sylow q G)
    (a : G) (K : Subgroup G) (ha : a⁻¹ ∉ K) (x : P) (y : Q)
    (hx : a⁻¹ * (x : G) ∈ K) (hy : a⁻¹ * (y : G) ∈ K) : ¬ Commute (x : G) (y : G) := by
  intro hcomm
  obtain ⟨r, hr⟩ := P.isPGroup' x
  obtain ⟨s, hs⟩ := Q.isPGroup' y
  have hxp : (x : G) ^ (p ^ r) = 1 := congrArg Subtype.val hr
  have hyq : (y : G) ^ (q ^ s) = 1 := congrArg Subtype.val hs
  obtain ⟨m, hm₁, hm₀⟩ := Nat.chineseRemainder (Nat.coprime_pow_primes r s hp hq hpq) 1 0
  have hk : (x : G)⁻¹ * (y : G) ∈ K := by
    simpa [mul_assoc] using K.mul_mem (K.inv_mem hx) hy
  have hm := K.pow_mem hk m
  rw [hcomm.inv_left.mul_pow, inv_pow, pow_eq_pow_of_modEq hm₁ hxp, pow_one,
    pow_eq_pow_of_modEq hm₀ hyq, pow_zero, mul_one] at hm
  exact ha (by simpa only [mul_inv_cancel_right] using K.mul_mem hx hm)

/-- A finite odd p-group with the stabilizer in its Frattini subgroup. At every
index-p overgroup, fewer than p-1 competitors can be discarded by restriction. -/
def H1 : Prop := ∀ (p e : ℕ), p.Prime → 2 < p → 2 ≤ e →
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
  ∀ (D : Subgroup G), D ≤ frattini G → D.index = p ^ e →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) →
  (∀ M : Subgroup G, D ≤ M → M.index = p →
    Nat.card {i : I // ¬ ∃ x : M, (a i)⁻¹ * (x : G) ∈ K i} < p - 1) →
  e * (p - 1) ≤ Fintype.card I

/-- Mixed prime divisors in a minimal transitive action. Every choice of Sylow
subgroups for the prime divisors of the index has two met by the same coset. -/
def H2 : Prop := ∀ (G : Type) [Group G] [Finite G] (D : Subgroup G),
  D.index.primeFactors.Nontrivial → D.index ≤ 2 ^ (mycielski D.index - 1) →
  (∀ L : Subgroup G, D.relIndex L = D.index → L = ⊤) →
  ∀ (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
  (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) →
  (∀ P : (p : D.index.primeFactors) → Sylow p.val G,
    ∃ (i : I) (p q : D.index.primeFactors), p ≠ q ∧
      ∃ (x : P p) (y : P q), (a i)⁻¹ * (x : G) ∈ K i ∧ (a i)⁻¹ * (y : G) ∈ K i ∧
        ¬ Commute (x : G) (y : G)) →
  mycielski D.index ≤ Fintype.card I

private theorem card_subgroup_lt {G : Type} [Group G] [Finite G] (L : Subgroup G)
    (hL : L ≠ ⊤) : Nat.card L < Nat.card G := by
  rw [← L.card_mul_index]
  exact lt_mul_of_one_lt_right Nat.card_pos (L.one_lt_index_of_ne_top hL)

/-- Sum the prime contributions when the selected Sylow subgroups meet
disjoint sets of cosets. -/
theorem sum_disjoint_sylows {G I : Type} [Group G] [Finite G] [Fintype I]
    (D : Subgroup G) (a : I → G) (K : I → Subgroup G)
    (P : (p : D.index.primeFactors) → Sylow p.val G)
    (hsep : ∀ (i : I) (p q : D.index.primeFactors),
      (∃ x : P p, (a i)⁻¹ * (x : G) ∈ K i) → (∃ y : P q, (a i)⁻¹ * (y : G) ∈ K i) → p = q)
    (hb : ∀ p, mycielski (D.relIndex (P p)) ≤ Nat.card {i : I // ∃ x : P p, (a i)⁻¹ * (x : G) ∈ K i}) :
    mycielski D.index ≤ Fintype.card I := by
  classical
  let J (p : D.index.primeFactors) := {i : I // ∃ x : P p, (a i)⁻¹ * (x : G) ∈ K i}
  have cost (p : D.index.primeFactors) : D.index.factorization p.val * (p.val - 1) ≤ Fintype.card (J p) := by
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact (sylow_cost D (P p)).trans ((hb p).trans_eq Nat.card_eq_fintype_card)
  have hdis : Function.Injective (fun z : Σ p, J p => z.2.val) := by
    rintro ⟨p, i, hi⟩ ⟨q, j, hj⟩ h
    change i = j at h
    subst j
    obtain rfl := hsep i p q hi hj
    rfl
  calc
    mycielski D.index = ∑ p : D.index.primeFactors, D.index.factorization p.val * (p.val - 1) :=
      (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ p, Fintype.card (J p) := Finset.sum_le_sum fun p _ => cost p
    _ = Fintype.card (Σ p, J p) := Fintype.card_sigma.symm
    _ ≤ Fintype.card I := Fintype.card_le_of_injective _ hdis

private theorem finite_bound (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → ∀ (D : Subgroup G)
    (I : Type) [Fintype I] (a : I → G) (K : I → Subgroup G),
    (∀ i, (a i)⁻¹ ∉ K i) → (∀ x ∉ D, ∃ i, (a i)⁻¹ * x ∈ K i) →
    mycielski D.index ≤ Fintype.card I := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn D I _ a K hav hcov
    have sub (L : Subgroup G) (hL : L ≠ ⊤) : mycielski (D.relIndex L) ≤
        Nat.card {i : I // ∃ x : L, (a i)⁻¹ * (x : G) ∈ K i} :=
      restrict_count D L a K hav hcov _ (ih _ ((card_subgroup_lt L hL).trans_eq hn)
        L rfl (D.subgroupOf L))
    by_cases hmin : ∀ L : Subgroup G, D.relIndex L = D.index → L = ⊤
    · by_cases hone : D.index = 1
      · simp [hone, mycielski]
      have hgt : 1 < D.index := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨D.index_ne_zero_of_finite, hone⟩
      by_cases hpow : IsPrimePow D.index
      · obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff _).mp hpow
        have : Fact p.Prime := ⟨hp⟩
        rw [← hpe, mycielski_prime_power hp]
        by_cases htwo : p = 2
        · subst p
          have hx := exponential_index D a K hav hcov
          rw [← hpe, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hx
          simpa using hx
        let P : Sylow p G := Classical.choice inferInstance
        have htop := hmin P (sylow_relative_eq D P hpe)
        have hpG : IsPGroup p G := P.isPGroup'.of_surjective P.toSubgroup.subtype
          (fun x => ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩)
        by_cases heone : e = 1
        · simpa [heone] using pgroup_lower_bound hpG D (fun h => hone (Subgroup.index_eq_one.mpr h)) a K hav hcov
        · by_cases hfew : ∀ M : Subgroup G, D ≤ M → M.index = p →
              Nat.card {i : I // ¬ ∃ x : M, (a i)⁻¹ * (x : G) ∈ K i} < p - 1
          · exact h₁ p e hp (by have := hp.two_le; omega) (by omega) G hpG D
              (le_frattini_of_minimal hpG D hmin) hpe.symm I a K hav hcov hfew
          · obtain ⟨M, hM⟩ := Classical.not_forall.mp hfew
            obtain ⟨hDM, hM⟩ := Classical.not_imp.mp hM
            obtain ⟨hiM, hmiss⟩ := Classical.not_imp.mp hM
            replace hmiss := le_of_not_gt hmiss
            have hproper : M ≠ ⊤ := fun h => hp.ne_one (hiM.symm.trans (h ▸ Subgroup.index_top))
            have hrel : D.relIndex M = p ^ (e - 1) := by
              apply Nat.eq_of_mul_eq_mul_right hp.pos
              rw [← Nat.pow_succ, show (e - 1).succ = e by omega, hpe, ← hiM]
              exact Subgroup.relIndex_mul_index hDM
            have hsm := sub M hproper
            rw [hrel, mycielski_prime_power hp, Nat.card_eq_fintype_card] at hsm
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl] at hmiss
            have hadd : (e - 1) * (p - 1) + (p - 1) = e * (p - 1) := by
              rw [← Nat.succ_mul, show (e - 1).succ = e by omega]
            have := hp.two_le
            omega
      · have hmix := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hgt).mp hpow
        by_cases hnum : D.index ≤ 2 ^ (mycielski D.index - 1)
        swap
        · by_contra! hsmall
          exact hnum ((exponential_index D a K hav hcov).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
        by_cases hall : ∀ P : (p : D.index.primeFactors) → Sylow p.val G,
            ∃ (i : I) (p q : D.index.primeFactors), p ≠ q ∧
              (∃ x : P p, (a i)⁻¹ * (x : G) ∈ K i) ∧ (∃ x : P q, (a i)⁻¹ * (x : G) ∈ K i)
        · apply h₂ G D hmix hnum hmin I a K hav hcov
          intro P
          obtain ⟨i, p, q, hpq, ⟨x, hx⟩, y, hy⟩ := hall P
          exact ⟨i, p, q, hpq, x, y, hx, hy, not_commute_in_coset
            (Nat.prime_of_mem_primeFactors p.property) (Nat.prime_of_mem_primeFactors q.property)
            (fun h => hpq (Subtype.ext h)) (P p) (P q) (a i) (K i) (hav i) x y hx hy⟩
        · obtain ⟨P, hP⟩ := Classical.not_forall.mp hall
          apply sum_disjoint_sylows D a K P (fun i p q hp hq => by
            by_contra hne; exact hP ⟨i, p, q, hne, hp, hq⟩)
          intro p
          apply sub (P p)
          intro htop
          have hp' := Nat.prime_of_mem_primeFactors p.property
          have : Fact p.val.Prime := ⟨hp'⟩
          have hpG := (P p).isPGroup'.of_surjective (P p).toSubgroup.subtype
            (fun x => ⟨⟨x, by rw [htop]; trivial⟩, rfl⟩)
          obtain ⟨e, he⟩ := hpG.index D
          apply hpow ((isPrimePow_nat_iff _).mpr ⟨p.val, e, hp', ?_, he.symm⟩)
          exact Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    · push Not at hmin
      obtain ⟨L, heq, hL⟩ := hmin
      rw [← heq]
      exact (sub L hL).trans (Nat.card_eq_fintype_card.trans_le (Fintype.card_subtype_le _))

theorem main : H1 → H2 → type_of% @OMA.S_mo_325358.main := by
  intro h₁ h₂ G _ k a H t hc ht
  have h := of_finite_punctured (fun d m => mycielski d ≤ m) (fun h₁ h₂ => h₂.trans h₁)
    (fun Q _ _ => finite_bound h₁ h₂ (Nat.card Q) Q rfl) a H t hc ht
  have := t.isLt
  omega

end OMA.R_mo_325358_R1
