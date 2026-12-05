import FormalConjectures.ErdosProblems.«644»

-- Reduction Erdos644.erdos_644.parts.i.R2 of Erdős Problem 644 — i
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What this file settles (no hypothesis needed):
--   * `lower_bound`: the whole lower half, `3 k ≤ 4 f(k,7)` for every `k ≥ 2`, from the complete
--     `k`-uniform family on `(7k-1)/4` points (`part_a`, `part_b`);
--     This is the standard complete-hypergraph construction behind the conjectured constant 3/4
--     (see erdosproblems.com/644 and [EFKT92] Erdős, Fon-Der-Flaass, Kostochka, Tuza 1992);
--     not new, only formalized.
--   * `compact`: a family of finite sets has a transversal of size `≤ b` as soon as each of its
--     finite subfamilies has one, so only finite families matter for the upper half;
--   * `transfer`: a finite family can be moved to the vertex set `Fin n`;
--   * `isEquivalent_of_bounds`: the two-sided sandwich gives the asymptotic equivalence.
-- What is left: the upper bound `τ ≤ (3/4 + 1/m) k` for FINITE families on `Fin n`, separately for
--   H1: intersecting families (no two disjoint edges),
--   H2: families containing two disjoint edges.
-- The case split H1/H2 is a dichotomy; the upper bound remains the open part of the problem.

namespace OMA.R_Erdos644_erdos_644_parts_i_R2

open Filter Asymptotics Finset

/-- Upper bound for finite intersecting families with the `(7,2)` property. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

/-- Upper bound for finite families with the `(7,2)` property that contain two disjoint edges. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∃ e ∈ F, ∃ g ∈ F, Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

-- ### The extremal parameter as an infimum

/-- Any good bound dominates the `toNat` of the extremal parameter. -/
lemma toNat_le_of_good {k b : ℕ}
    (hb : ∀ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ 7 →
        (E : Set (Finset V)).HasFiniteTransversal 2) → F.HasFiniteTransversal b) :
    (Hypergraph.subfamilyTransversalBound k 7 2).toNat ≤ b := by
  have h : Hypergraph.subfamilyTransversalBound k 7 2 ≤ (b : ℕ∞) := by
    unfold Hypergraph.subfamilyTransversalBound
    exact iInf_le_of_le b (iInf_le_of_le hb le_rfl)
  have := ENat.toNat_le_toNat h (by simp)
  simpa using this

/-- The infimum is attained: some good bound is at most the `toNat` value. -/
lemma exists_good_le (k : ℕ) :
    ∃ b, (∀ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ 7 →
        (E : Set (Finset V)).HasFiniteTransversal 2) → F.HasFiniteTransversal b) ∧
      b ≤ (Hypergraph.subfamilyTransversalBound k 7 2).toNat := by
  have hfin : Hypergraph.subfamilyTransversalBound k 7 2 ≠ ⊤ :=
    (Erdos644.transversalBound_lt_top k 7 (by norm_num)).ne
  have hlt : Hypergraph.subfamilyTransversalBound k 7 2 <
      (((Hypergraph.subfamilyTransversalBound k 7 2).toNat + 1 : ℕ) : ℕ∞) := by
    have hc : (((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℕ) : ℕ∞) =
        Hypergraph.subfamilyTransversalBound k 7 2 := ENat.natCast_toNat hfin
    rw [Nat.cast_add, hc]
    exact ENat.lt_add_one_iff hfin |>.mpr le_rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (Hypergraph.subfamilyTransversalBound k 7 2).toNat = N := ⟨_, rfl⟩
  rw [hN] at hlt ⊢
  unfold Hypergraph.subfamilyTransversalBound at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨b, hb⟩ := hlt
  rw [iInf_lt_iff] at hb
  obtain ⟨hgood, hlt'⟩ := hb
  exact ⟨b, hgood, by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt')⟩

-- ### The lower half: complete uniform families

/-- Incidence double counting: summing over vertices the number of edges missing the vertex. -/
lemma sum_card_filter_not_mem {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) :
    ∑ x : V, (E.filter (fun e => x ∉ e)).card = ∑ e ∈ E, (univ \ e).card := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← card_filter]
  congr 1
  ext x
  simp

/-- If `k < n` and `4 n < 7 k`, at most 7 `k`-subsets of an `n`-set are hit by at most 2 points. -/
lemma part_a (n k : ℕ) (hkn : k + 1 ≤ n) (hn : 4 * n < 7 * k) (E : Finset (Finset (Fin n)))
    (hE : E ⊆ powersetCard k (univ : Finset (Fin n))) (hE7 : E.card ≤ 7) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e := by
  classical
  by_contra h
  push Not at h
  have hcompl : ∀ e ∈ E, (univ \ e).card = n - k := by
    intro e he
    have := (mem_powersetCard.mp (hE he)).2
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, this]
  have hd : ∀ x : Fin n, 3 ≤ (E.filter (fun e => x ∉ e)).card := by
    intro x
    by_contra hlt
    push Not at hlt
    have hsub : (univ : Finset (Fin n)).erase x ⊆
        (E.filter (fun e => x ∉ e)).biUnion (fun e => (univ \ e).erase x) := by
      intro y hy
      have hyx : y ≠ x := ne_of_mem_erase hy
      obtain ⟨e, he, hS⟩ := h {x, y} (card_le_two)
      have hx : x ∉ e := hS x (by simp)
      have hy' : y ∉ e := hS y (by simp)
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩,
        mem_erase.mpr ⟨hyx, mem_sdiff.mpr ⟨mem_univ y, hy'⟩⟩⟩
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := E.filter (fun e => x ∉ e))
      (t := fun e => (univ \ e).erase x)
    have h3 : ∑ e ∈ E.filter (fun e => x ∉ e), ((univ \ e).erase x).card =
        ∑ e ∈ E.filter (fun e => x ∉ e), (n - k - 1) := by
      refine sum_congr rfl fun e he => ?_
      have hm := mem_filter.mp he
      rw [card_erase_of_mem (by simpa using hm.2), hcompl e hm.1]
    rw [h3, sum_const, smul_eq_mul] at h2
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at h1
    have h4 : (E.filter (fun e => x ∉ e)).card * (n - k - 1) ≤ 2 * (n - k - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum := sum_card_filter_not_mem E
  have hlow : ∑ _x : Fin n, 3 ≤
      ∑ x : Fin n, (E.filter (fun e => x ∉ e)).card := sum_le_sum fun x _ => hd x
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum,
    sum_congr rfl hcompl, sum_const, smul_eq_mul] at hlow
  have h5 : E.card * (n - k) ≤ 7 * (n - k) := Nat.mul_le_mul_right _ hE7
  omega

/-- Every transversal of the complete `k`-uniform family on `n` points has more than `n - k`
points. -/
lemma part_b (n k : ℕ) (T : Finset (Fin n))
    (hT : ∀ e ∈ powersetCard k (univ : Finset (Fin n)), ∃ x ∈ T, x ∈ e) :
    n < T.card + k := by
  classical
  by_contra hlt
  push Not at hlt
  have hc : k ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    omega
  obtain ⟨e, he, hecard⟩ := exists_subset_card_eq hc
  obtain ⟨x, hxT, hxe⟩ := hT e (mem_powersetCard.mpr ⟨subset_univ e, hecard⟩)
  have := he hxe
  simp [hxT] at this

/-- The lower half of the problem, for every `k ≥ 2`: `3 k ≤ 4 f(k,7)`. -/
lemma lower_bound (k : ℕ) (hk : 2 ≤ k) :
    3 * k ≤ 4 * (Hypergraph.subfamilyTransversalBound k 7 2).toNat := by
  classical
  obtain ⟨b, hgood, hb⟩ := exists_good_le k
  obtain ⟨T, hTc, hhit⟩ := hgood (Fin ((7 * k - 1) / 4))
    (↑(powersetCard k (univ : Finset (Fin ((7 * k - 1) / 4)))))
    (fun e he => (mem_powersetCard.mp (mem_coe.mp he)).2)
    (fun E hE hE7 => part_a ((7 * k - 1) / 4) k (by omega) (by omega) E
      (fun e he => mem_coe.mp (hE (mem_coe.mpr he))) hE7)
  have := part_b ((7 * k - 1) / 4) k T (fun e he => hhit e (mem_coe.mpr he))
  omega

-- ### The upper half: reduction to finite families on `Fin n`

/-- Compactness: if every finite subfamily has a transversal of size at most `b`, so does the
whole family. -/
lemma compact (V : Type) : ∀ (b : ℕ) (F : Set (Finset V)),
    (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F →
      ∃ T : Finset V, T.card ≤ b ∧ ∀ e ∈ E, ∃ x ∈ T, x ∈ e) →
    ∃ T : Finset V, T.card ≤ b ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e := by
  classical
  intro b
  induction b with
  | zero =>
    intro F h
    refine ⟨∅, by simp, ?_⟩
    intro e he
    obtain ⟨T, hT, hhit⟩ := h {e} (by simpa using he)
    obtain ⟨x, hx, hxe⟩ := hhit e (by simp)
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hT0] at hx
  | succ b ih =>
    intro F h
    by_cases hF : ∃ e, e ∈ F
    swap
    · exact ⟨∅, by simp, fun e he => (hF ⟨e, he⟩).elim⟩
    obtain ⟨e, he⟩ := hF
    by_cases hx : ∃ x ∈ e, ∀ E : Finset (Finset V),
        (E : Set (Finset V)) ⊆ {g | g ∈ F ∧ x ∉ g} →
        ∃ T : Finset V, T.card ≤ b ∧ ∀ g ∈ E, ∃ y ∈ T, y ∈ g
    · obtain ⟨x, hxe, hx⟩ := hx
      obtain ⟨T, hT, hhit⟩ := ih _ hx
      refine ⟨insert x T, (Finset.card_insert_le x T).trans (by omega), ?_⟩
      intro g hg
      by_cases hxg : x ∈ g
      · exact ⟨x, Finset.mem_insert_self x T, hxg⟩
      · obtain ⟨y, hy, hyg⟩ := hhit g ⟨hg, hxg⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, hyg⟩
    · push Not at hx
      choose! Ex hEx1 hEx2 using hx
      obtain ⟨T, hT, hhit⟩ := h (insert e (e.biUnion Ex)) (by
        intro g hg
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion] at hg
        rcases hg with rfl | ⟨x, hxe, hgx⟩
        · exact he
        · exact (hEx1 x hxe (Finset.mem_coe.mpr hgx)).1)
      obtain ⟨x, hxT, hxe⟩ := hhit e (Finset.mem_insert_self _ _)
      obtain ⟨g, hg, hmiss⟩ := hEx2 x hxe (T.erase x) (by
        rw [Finset.card_erase_of_mem hxT]; omega)
      obtain ⟨y, hyT, hyg⟩ := hhit g
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxe, hg⟩))
      have hxg : x ∉ g := (hEx1 x hxe (Finset.mem_coe.mpr hg)).2
      have hyx : y ≠ x := fun hh => hxg (hh ▸ hyg)
      exact (hmiss y (Finset.mem_erase.mpr ⟨hyx, hyT⟩) hyg).elim

/-- The support of a finite family is enumerated injectively by some `Fin n`. -/
lemma to_fin (V : Type) (F : Finset (Finset V)) :
    ∃ (n : ℕ) (φ : Fin n → V), Function.Injective φ ∧ ∀ e ∈ F, ∀ x ∈ e, ∃ i, φ i = x := by
  classical
  refine ⟨(F.biUnion id).card, fun i => ((F.biUnion id).equivFin.symm i : V),
    Subtype.val_injective.comp (F.biUnion id).equivFin.symm.injective, ?_⟩
  intro e he x hx
  have hxU : x ∈ F.biUnion id := mem_biUnion.mpr ⟨e, he, hx⟩
  exact ⟨(F.biUnion id).equivFin ⟨x, hxU⟩, by simp⟩

/-- A transversal bound for finite families on `Fin n` holds for finite families on any type. -/
lemma transfer (k b : ℕ)
    (h : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      ∃ T : Finset (Fin n), T.card ≤ b ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e)
    (V : Type) (F : Finset (Finset V)) (hu : ∀ e ∈ F, e.card = k)
    (hl : ∀ E : Finset (Finset V), E ⊆ F → E.card ≤ 7 →
      ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) :
    ∃ T : Finset V, T.card ≤ b ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e := by
  classical
  obtain ⟨n, φ, hφ, hsurj⟩ := to_fin V F
  have hmem : ∀ (e : Finset V) (i : Fin n),
      i ∈ (univ.filter (fun i => φ i ∈ e) : Finset (Fin n)) ↔ φ i ∈ e := by
    intro e i; simp
  have hcard : ∀ e ∈ F, (univ.filter (fun i => φ i ∈ e) : Finset (Fin n)).card = e.card := by
    intro e he
    rw [← Finset.card_image_of_injective _ hφ]
    congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; obtain ⟨i, rfl⟩ := hsurj e he x hx; exact ⟨i, hx, rfl⟩
  obtain ⟨T, hT, hhit⟩ := h n (F.image (fun e => univ.filter (fun i => φ i ∈ e))) (by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := mem_image.mp he'
      rw [hcard e he, hu e he]) (by
      intro E' hE' hE'7
      have hpre : ∀ e' ∈ E', ∃ e ∈ F, (univ.filter (fun i => φ i ∈ e) : Finset (Fin n)) = e' :=
        fun e' he' => mem_image.mp (hE' he')
      choose! pick hpick1 hpick2 using hpre
      obtain ⟨S, hS, hShit⟩ := hl (E'.image pick) (by
        intro e he
        obtain ⟨e', he', rfl⟩ := mem_image.mp he
        exact hpick1 e' he') (card_image_le.trans hE'7)
      refine ⟨univ.filter (fun i => φ i ∈ S), ?_, ?_⟩
      · refine le_trans ?_ hS
        rw [← card_image_of_injective _ hφ]
        apply card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro e' he'
        obtain ⟨x, hxS, hxe⟩ := hShit (pick e') (mem_image_of_mem pick he')
        obtain ⟨i, rfl⟩ := hsurj _ (hpick1 e' he') x hxe
        refine ⟨i, (hmem S i).mpr hxS, ?_⟩
        rw [← hpick2 e' he']
        exact (hmem _ i).mpr hxe)
  refine ⟨T.image φ, card_image_le.trans hT, ?_⟩
  intro e he
  obtain ⟨i, hiT, hie⟩ := hhit _ (mem_image_of_mem _ he)
  exact ⟨φ i, mem_image_of_mem φ hiT, (hmem e i).mp hie⟩

/-- Upper sandwich: a transversal bound for finite families on `Fin n` bounds `f(k,7)`. -/
lemma upper {m k : ℕ} (hm : 1 ≤ m)
    (h : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e) :
    4 * m * (Hypergraph.subfamilyTransversalBound k 7 2).toNat ≤ (3 * m + 4) * k := by
  have h' : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      ∃ T : Finset (Fin n), T.card ≤ (3 * m + 4) * k / (4 * m) ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e := by
    intro n F hu hl
    obtain ⟨T, hT, hhit⟩ := h n F hu hl
    refine ⟨T, ?_, hhit⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  have h1 := toNat_le_of_good (k := k) (b := (3 * m + 4) * k / (4 * m)) (by
    intro V F hu hl
    apply compact V _ F
    intro E hEF
    exact transfer k _ h' V E (fun e he => hu e (hEF (mem_coe.mpr he)))
      (fun E' hE' hE'7 => hl E' (fun e he => hEF (mem_coe.mpr (hE' (mem_coe.mp he)))) hE'7))
  calc 4 * m * (Hypergraph.subfamilyTransversalBound k 7 2).toNat
      ≤ 4 * m * ((3 * m + 4) * k / (4 * m)) := Nat.mul_le_mul_left _ h1
    _ ≤ (3 * m + 4) * k := Nat.mul_div_le _ _

-- ### Asymptotics

/-- The ratio limit, from the two-sided real bounds `|g k - 3k/4| ≤ k/m` eventually. -/
lemma isEquivalent_of_bounds (g : ℕ → ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ᶠ k in atTop, |g k - (3 / 4 : ℝ) * k| ≤ (k : ℝ) / m) :
    g ~[atTop] (fun k ↦ (3 / 4 : ℝ) * k) := by
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (c * (3 / 4)))
  have hpos : (0 : ℝ) < 1 / (c * (3 / 4)) := by positivity
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := hpos.trans hm
    exact_mod_cast this
  filter_upwards [h m hm1] with k hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hinv : 1 / (m : ℝ) ≤ c * (3 / 4) := by
    rw [div_lt_iff₀ (by positivity)] at hm
    rw [div_le_iff₀ hmR]; linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * k)]
  calc |g k - 3 / 4 * k| ≤ (k : ℝ) / m := hk
    _ = (1 / (m : ℝ)) * k := by ring
    _ ≤ c * (3 / 4) * k := mul_le_mul_of_nonneg_right hinv hk0
    _ = c * (3 / 4 * k) := by ring

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.i := by
  intro h1 h2
  apply isEquivalent_of_bounds
  intro m hm
  obtain ⟨K1, hK1⟩ := h1 m hm
  obtain ⟨K2, hK2⟩ := h2 m hm
  filter_upwards [eventually_ge_atTop (max (max K1 K2) 2)] with k hk
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hu := upper (m := m) (k := k) hm (by
    intro n F hunif hl
    by_cases hint : ∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g
    · exact hK1 k hk1 n F hunif hl hint
    · push Not at hint
      exact hK2 k hk2 n F hunif hl hint)
  have hl := lower_bound k hk3
  have huR : (4 * m * ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) ≤
      (3 * m + 4) * k := by exact_mod_cast hu
  have hlR : (3 * k : ℝ) ≤ 4 * ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) := by
    exact_mod_cast hl
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2' : (((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) - 3 / 4 * k) ≤
      (k : ℝ) / m := by
    rw [le_div_iff₀ hmR]; nlinarith
  have h3' : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  rw [abs_le]
  constructor <;> linarith

end OMA.R_Erdos644_erdos_644_parts_i_R2
