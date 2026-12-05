import OMAReductions.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1


/-! Step H1 of reduction GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.R1: Gromov's theorem
(polynomial growth implies virtually nilpotent) for finitely generated groups in `Type`.

Everything below up to `GromovRootCopy.root_solution` is copied unchanged from the merged proof
`proofs/GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.lean` on main (only its final theorem
is renamed); the step is the forward direction of that equivalence. -/

/-!
# Gromov’s polynomial growth theorem

The converse follows from the nilpotent bound and finite-index rewriting.
For the forward direction, the file proves finite generation and a strict growth-degree
drop for integer-quotient kernels. Polynomial growth forces periodic conjugation
on a central element after passage to finite index, proving virtual nilpotence
for cyclic extensions of virtually nilpotent kernels. This yields Gromov’s equivalence
for finitely generated virtually solvable groups. The analytic estimates follow
Bruce Kleiner’s *A new proof of Gromov’s theorem on groups of polynomial growth*,
sections 2–3. The analytic lemmas include finite-domain Dirichlet extensions,
a Cayley-ball Caccioppoli inequality, and bounds on the ball Gram determinants.
Almost invariant ball indicators and the averaging Laplacian give a nonconstant
Lipschitz harmonic function on every infinite group of polynomial growth.
The two-scale covering and determinant argument proves finite dimensionality,
yielding a real linear representation with infinite image.
The matrix lemmas bound torsion eigenvalues over finitely generated fields,
reduce the invariant-block case to smaller dimensions, and treat the stabilizer
of an attracting eigenline. A complex or p-adic absolute value separates
two eigenvalues when their ratio has infinite order. On a suitable exterior
power, normalized powers converge to a rank-one projection. This gives the
virtual integer quotient needed for induction on the growth degree.

The nilpotent growth bound adapts Pedro Bessa’s proof of R1.H2 (open-math-agents
PR #3815). The finite-index rewriting follows Marcus Buffett’s proof of R1.H3
(PR #3642). Both source proofs are distributed under Apache-2.0.
-/

open GromovPolynomialGrowth

namespace OMA

universe u
variable {G : Type u} [Group G]

/-- A finite set of group elements has a uniform word-length bound. -/
theorem exists_radius {S : Set G} (hS : Subgroup.closure S = ⊤)
    {T : Set G} (hT : T.Finite) : ∃ k > 0, T ⊆ CayleyBall S k := by
  classical
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, by decide, Set.empty_subset _⟩
  | @insert a T _ _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j, hj⟩ := exists_cayleyBall_mem_of_closure_eq_top hS a
    exact ⟨max k j, hk.trans_le (le_max_left ..), Set.insert_subset
      (cayleyBall_monotone S (le_max_right ..) hj)
      (h.trans (cayleyBall_monotone S (le_max_left ..)))⟩

private theorem word_bound {S : Set G} {k : ℕ} (l : List G)
    (h : ∀ a ∈ l, a ∈ CayleyBall S k) : l.prod ∈ CayleyBall S (k * l.length) := by
  induction l with
  | nil => simpa using one_mem_cayleyBall S 0
  | cons a l ih =>
    simpa [Nat.mul_succ, Nat.add_comm] using
      cayleyBall_mul S (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem compare_balls {S T : Set G} {k : ℕ} (h : T ⊆ CayleyBall S k) (n : ℕ) :
    CayleyBall T n ⊆ CayleyBall S (k * n) := by
  rintro _ ⟨l, hl, ha, rfl⟩
  apply cayleyBall_monotone S (Nat.mul_le_mul_left k hl)
  apply word_bound
  intro a hla
  rcases ha a hla with h' | h'
  · exact h h'
  · simpa using cayleyBall_inv S (h h')

/-- A common exponent, with the constant allowed to depend on the finite alphabet. -/
def GrowthAtMost (A : Type*) [Group A] (d : ℕ) : Prop :=
  ∀ T : Set A, T.Finite → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (GrowthFunction T n : ℝ) ≤ C * (n : ℝ)^d

theorem exists_growth_degree (h : HasPolynomialGrowth G) : ∃ d, GrowthAtMost G d := by
  obtain ⟨S, hS, hgen, C, d, hC, hb⟩ := h
  refine ⟨d, fun T hT => ?_⟩
  obtain ⟨k, hk, h⟩ := exists_radius hgen hT
  refine ⟨C * (k : ℝ)^d, by positivity, fun n hn => ?_⟩
  have hcard : GrowthFunction T n ≤ GrowthFunction S (k*n) :=
    Set.ncard_le_ncard (compare_balls h n) (cayleyBall_finite hS _)
  calc
    (GrowthFunction T n : ℝ) ≤ GrowthFunction S (k*n) := by exact_mod_cast hcard
    _ ≤ _ := (hb _ (Nat.mul_pos hk hn)).trans_eq (by push_cast; ring)

/-- Rewriting a word by keeping a representative of its left coset puts its remainder
in a subgroup ball of the original radius, over a finite alphabet of corrections. -/
theorem finite_index_ball_cover (H : Subgroup G) [H.FiniteIndex]
    {S : Set G} (hS : S.Finite) :
    ∃ (R : Set G) (T : Set H), R.Finite ∧ T.Finite ∧
      ∀ n, CayleyBall S n ⊆ (fun p : G × H => p.1 * p.2) '' (R ×ˢ CayleyBall T n) := by
  classical
  let : Finite (Quotient (QuotientGroup.leftRel H)) := Subgroup.finite_quotient_of_finiteIndex
  let R : Set G := insert 1 (Set.range (Quotient.out : G ⧸ H → G))
  have hR : R.Finite := (Set.finite_range _).insert _
  let A : Set G := S ∪ (·⁻¹) '' S
  have hA : A.Finite := hS.union (hS.image _)
  let rep (g : G) : G := (QuotientGroup.mk g : G ⧸ H).out
  let corr (g : G) : H := ⟨(rep g)⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩
  let T : Set H := (fun p : G × G => corr (p.1 * p.2)) '' (A ×ˢ R)
  refine ⟨R, T, hR, (hA.prod hR).image _, ?_⟩
  have rewriteWord (l : List G) (hl : ∀ a ∈ l, a ∈ A) :
      ∃ r ∈ R, ∃ b ∈ CayleyBall T l.length, r * (b : G) = l.prod := by
    induction l with
    | nil => exact ⟨1, Set.mem_insert .., 1, one_mem_cayleyBall .., by simp⟩
    | cons a l ih =>
      obtain ⟨r, hr, b, hb, he⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hc : corr (a*r) ∈ T := ⟨(a,r), ⟨hl a (by simp), hr⟩, rfl⟩
      refine ⟨rep (a*r), Or.inr ⟨_, rfl⟩, corr (a*r) * b, ?_, ?_⟩
      · simpa [Nat.add_comm] using cayleyBall_mul T (mem_cayleyBall_one_of_mem hc) hb
      · change rep (a*r) * (((rep (a*r))⁻¹ * (a*r)) * (b : G)) = a * l.prod
        rw [← mul_assoc, mul_inv_cancel_left, mul_assoc, he]
  intro n x
  rintro ⟨l, hn, hl, rfl⟩
  obtain ⟨r, hr, b, hb, he⟩ := rewriteWord l (by
    intro a ha
    rcases hl a ha with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a⁻¹, h, inv_inv a⟩)
  exact ⟨(r,b), ⟨hr, cayleyBall_monotone T hn hb⟩, he⟩

theorem polynomial_of_finite_index [Group.FG G] (H : Subgroup G) [H.FiniteIndex]
    (hg : HasPolynomialGrowth H) : HasPolynomialGrowth G := by
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨R, T, hR, hT, hc⟩ := finite_index_ball_cover H hS
  obtain ⟨d, hd⟩ := exists_growth_degree hg
  obtain ⟨C, hC, hb⟩ := hd T hT
  refine ⟨S, hS, hgen, (R.ncard + 1 : ℝ) * C, d, by positivity, fun n hn => ?_⟩
  have hf := hR.prod (cayleyBall_finite hT n)
  have hh := (Set.ncard_le_ncard (hc n) (hf.image _)).trans (Set.ncard_image_le hf)
  rw [Set.ncard_prod] at hh
  calc
    (GrowthFunction S n : ℝ) ≤ (R.ncard : ℝ) * GrowthFunction T n := by exact_mod_cast hh
    _ ≤ (R.ncard + 1 : ℝ) * (C * (n : ℝ)^d) := by gcongr <;> first | linarith | exact hb n hn
    _ = _ := by ring

theorem finite_case [Finite G] : HasPolynomialGrowth G ∧ Group.IsVirtuallyNilpotent G := by
  refine ⟨⟨Set.univ, Set.finite_univ, by simp, (Nat.card G + 1 : ℝ), 0, by positivity, ?_⟩,
    ⟨⊥, inferInstance, inferInstance⟩⟩
  intro n _
  simpa only [pow_zero, mul_one] using
    (show (GrowthFunction (Set.univ : Set G) n : ℝ) ≤ Nat.card G + 1 by
      exact_mod_cast ((Set.ncard_le_card (CayleyBall (Set.univ : Set G) n)).trans (Nat.le_succ _)))

open scoped commutatorElement

private def delta {G : Type*} [Group G] (y u : G) : G := ⁅u⁻¹, y⁻¹⁆

private lemma mul_delta {G : Type*} [Group G] (y u : G) :
    y⁻¹ * u * y = u * delta y u := by
  unfold delta
  rw [commutatorElement_def]
  group

private lemma delta_mem_upperCentralSeries {G : Type*} [Group G] {k : ℕ} {y u : G}
    (hu : u ∈ Subgroup.upperCentralSeries G (k + 1)) :
    delta y u ∈ Subgroup.upperCentralSeries G k :=
  Subgroup.mem_upperCentralSeries_succ_iff.mp (inv_mem hu) y⁻¹

private lemma conj_succ_eq {G : Type*} [Group G] (y u : G) (t : ℕ) :
    (y⁻¹) ^ (t + 1) * u * y ^ (t + 1) =
      ((y⁻¹) ^ t * u * y ^ t) * ((y⁻¹) ^ t * delta y u * y ^ t) := by
  have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
  rw [pow_succ (y⁻¹) t, pow_succ' y t, hip]
  calc (y ^ t)⁻¹ * y⁻¹ * u * (y * y ^ t)
      = (y ^ t)⁻¹ * (y⁻¹ * u * y) * y ^ t := by group
    _ = (y ^ t)⁻¹ * (u * delta y u) * y ^ t := by rw [mul_delta y u]
    _ = ((y ^ t)⁻¹ * u * y ^ t) * ((y ^ t)⁻¹ * delta y u * y ^ t) := by group

private lemma conj_pow_word {G : Type*} [Group G] [DecidableEq G] (y : G) :
    ∀ (k : ℕ) (U : Finset G),
      (∀ u ∈ U, u ∈ Subgroup.upperCentralSeries G k) →
      ∃ W : Finset G,
        (∀ w ∈ W, w ∈ Subgroup.upperCentralSeries G (k - 1)) ∧
        ∀ u ∈ U, ∀ t : ℕ,
          ∃ l : List G,
            l.length ≤ t * (t + 1) ^ k ∧
            (∀ x ∈ l, x ∈ W) ∧
            (y⁻¹) ^ t * u * y ^ t = u * l.prod := by
  intro k
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_⟩
    intro u hu t
    have hu0 : u ∈ Subgroup.upperCentralSeries G 0 := hU u hu
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hu0
    subst hu0
    refine ⟨[], by simp, by simp, ?_⟩
    have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
    rw [List.prod_nil, hip]
    group
  | succ k ih =>
    intro U hU
    let U₁ : Finset G := U.image (delta y)
    have hU₁ : ∀ w ∈ U₁, w ∈ Subgroup.upperCentralSeries G k := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact delta_mem_upperCentralSeries (hU u hu)
    obtain ⟨W₁, hW₁_mem, hW₁_conj⟩ := ih U₁ hU₁
    let W : Finset G := U₁ ∪ W₁
    have hW_mem : ∀ w ∈ W, w ∈ Subgroup.upperCentralSeries G k := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact hU₁ w hw1
      · exact Subgroup.upperCentralSeries_mono G (Nat.sub_le k 1) (hW₁_mem w hw2)
    refine ⟨W, hW_mem, ?_⟩
    intro u hu t
    induction t with
    | zero =>
      exact ⟨[], by simp, by simp, by simp⟩
    | succ t iht =>
      obtain ⟨l₁, hl₁_len, hl₁_mem, hl₁_prod⟩ := iht
      have hdu_mem : delta y u ∈ U₁ := Finset.mem_image_of_mem (delta y) hu
      obtain ⟨l₂, hl₂_len, hl₂_mem, hl₂_prod⟩ := hW₁_conj (delta y u) hdu_mem t
      refine ⟨l₁ ++ (delta y u :: l₂), ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons]
        have h1_le : 1 ≤ (t + 1) ^ k := Nat.one_le_pow k (t + 1) (by omega)
        have hstep1 : l₁.length + (l₂.length + 1) ≤
            t * (t + 1) ^ (k + 1) + (t + 1) * (t + 1) ^ k := by
          have hexp1 : (t + 1) * (t + 1) ^ k = t * (t + 1) ^ k + 1 * (t + 1) ^ k := by ring
          omega
        have hstep2 : t * (t + 1) ^ (k + 1) + (t + 1) * (t + 1) ^ k =
            (t + 1) * (t + 1) ^ (k + 1) := by ring
        have hstep3 : (t + 1) * (t + 1) ^ (k + 1) ≤ (t + 1) * (t + 1 + 1) ^ (k + 1) :=
          Nat.mul_le_mul_left (t + 1) (Nat.pow_le_pow_left (by omega) (k + 1))
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hl₁_mem x hx1
        · rcases List.mem_cons.mp hx2 with rfl | hx3
          · exact Finset.mem_union_left W₁ hdu_mem
          · exact Finset.mem_union_right U₁ (hl₂_mem x hx3)
      · rw [conj_succ_eq y u t, hl₁_prod, hl₂_prod, List.prod_append, List.prod_cons]
        group

private lemma pull_letter_front {G : Type*} [Group G] {y : G} {U₀ B : Finset G} {K : ℕ}
    (hcomm : ∀ z ∈ U₀, ∀ t : ℕ,
      ∃ wz : List G, wz.length ≤ (t + 1) ^ K ∧ (∀ x ∈ wz, x ∈ B) ∧ z * y ^ t = y ^ t * wz.prod) :
    ∀ l : List G, (∀ x ∈ l, x = y ∨ x ∈ U₀) →
      ∃ (t : ℕ) (w : List G),
        t ≤ l.length ∧
        w.length ≤ l.length * (l.length + 1) ^ K ∧
        (∀ x ∈ w, x ∈ B) ∧
        l.prod = y ^ t * w.prod := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨0, [], le_rfl, by simp, by simp, by simp⟩
  | cons a l' ih =>
    intro hl
    obtain ⟨t, w', ht_le, hw'_len, hw'_mem, hw'_prod⟩ :=
      ih (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
    rcases hl a (List.mem_cons.mpr (Or.inl rfl)) with rfl | haU
    · refine ⟨t + 1, w', ?_, ?_, hw'_mem, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        calc w'.length
            ≤ l'.length * (l'.length + 1) ^ K := hw'_len
          _ ≤ (l'.length + 1) * (l'.length + 1 + 1) ^ K :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) K)
      · rw [List.prod_cons, hw'_prod, ← mul_assoc, ← pow_succ' a t]
    · obtain ⟨wa, hwa_len, hwa_mem, hwa_prod⟩ := hcomm a haU t
      refine ⟨t, wa ++ w', ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons, List.length_append]
        have hwa_le : wa.length ≤ (l'.length + 1 + 1) ^ K :=
          hwa_len.trans (Nat.pow_le_pow_left (by omega) K)
        have hw'_le : w'.length ≤ l'.length * (l'.length + 1 + 1) ^ K :=
          hw'_len.trans (Nat.mul_le_mul_left l'.length (Nat.pow_le_pow_left (by omega) K))
        have hsum_eq : (l'.length + 1 + 1) ^ K + l'.length * (l'.length + 1 + 1) ^ K =
            (l'.length + 1) * (l'.length + 1 + 1) ^ K := by ring
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hwa_mem x hx1
        · exact hw'_mem x hx2
      · rw [List.prod_cons, hw'_prod, ← mul_assoc, hwa_prod, mul_assoc, List.prod_append]

private def wordBall {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => wordBall A n ∪ (A ×ˢ wordBall A n).image (fun p => p.1 * p.2)

private lemma one_mem_wordBall {G : Type*} [Group G] [DecidableEq G] (A : Finset G) :
    ∀ n : ℕ, (1 : G) ∈ wordBall A n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => Finset.mem_union_left _ (one_mem_wordBall A n)

private lemma mem_wordBall_iff {G : Type*} [Group G] [DecidableEq G] (A : Finset G) :
    ∀ (n : ℕ) (g : G),
      g ∈ wordBall A n ↔ ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ A) ∧ l.prod = g := by
  intro n
  induction n with
  | zero =>
    intro g
    constructor
    · intro hg
      rw [wordBall, Finset.mem_singleton] at hg
      exact ⟨[], le_rfl, by simp, hg.symm⟩
    · rintro ⟨l, hl_len, _, rfl⟩
      cases l with
      | nil => exact Finset.mem_singleton_self 1
      | cons _ _ => simp at hl_len
  | succ n ih =>
    intro g
    constructor
    · intro hg
      rw [wordBall] at hg
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := (ih g).mp hg1
        exact ⟨l, Nat.le_succ_of_le hl_len, hl_mem, hl_prod⟩
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hg2
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨l, hl_len, hl_mem, rfl⟩ := (ih b).mp hb
        refine ⟨a :: l, Nat.succ_le_succ hl_len, ?_, List.prod_cons⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact ha
        · exact hl_mem x hxl
    · rintro ⟨l, hl_len, hl_mem, rfl⟩
      cases l with
      | nil =>
        simpa using one_mem_wordBall A (n + 1)
      | cons a l' =>
        rw [wordBall]
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨(a, l'.prod), Finset.mem_product.mpr ⟨hl_mem a (List.mem_cons.mpr (Or.inl rfl)), ?_⟩,
          List.prod_cons.symm⟩
        apply (ih l'.prod).mpr
        refine ⟨l', ?_, fun x hx => hl_mem x (List.mem_cons.mpr (Or.inr hx)), rfl⟩
        simp only [List.length_cons] at hl_len
        omega

private lemma list_prod_eq_one {G : Type*} [Group G] :
    ∀ l : List G, (∀ x ∈ l, x = (1 : G)) → l.prod = 1
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.prod_cons, hl a (List.mem_cons.mpr (Or.inl rfl)),
      list_prod_eq_one l (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx))), mul_one]

private lemma wordBall_poly_upperCentralSeries {G : Type*} [Group G] [DecidableEq G] :
    ∀ (r : ℕ) (T : Finset G),
      (∀ x ∈ T, x ∈ Subgroup.upperCentralSeries G r) →
      ∃ C d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (wordBall T n).card ≤ C * n ^ d := by
  intro r
  induction r with
  | zero =>
    intro T hT
    refine ⟨1, 0, le_rfl, ?_⟩
    intro n _
    have hsub : wordBall T n ⊆ {1} := by
      intro g hg
      obtain ⟨l, _, hl_mem, rfl⟩ := (mem_wordBall_iff T n g).mp hg
      have hl1 : ∀ x ∈ l, x = (1 : G) := by
        intro x hx
        have hx0 := hT x (hl_mem x hx)
        rwa [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hx0
      rw [list_prod_eq_one l hl1]
      exact Finset.mem_singleton_self 1
    calc (wordBall T n).card
        ≤ ({1} : Finset G).card := Finset.card_le_card hsub
      _ = 1 * n ^ 0 := by simp
  | succ r ih_r =>
    have h_inner : ∀ s : Finset G,
        (∀ x ∈ s, x ∈ Subgroup.upperCentralSeries G (r + 1)) →
        ∀ V : Finset G, (∀ v ∈ V, v ∈ Subgroup.upperCentralSeries G r) →
        ∃ C d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (wordBall (s ∪ V) n).card ≤ C * n ^ d := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ V hV
        simpa using ih_r V hV
      | insert y s' _ ih_s =>
        intro hs V hV
        have hs' : ∀ x ∈ s', x ∈ Subgroup.upperCentralSeries G (r + 1) :=
          fun x hx => hs x (Finset.mem_insert_of_mem hx)
        let U₀ : Finset G := s' ∪ V
        have hU₀ : ∀ z ∈ U₀, z ∈ Subgroup.upperCentralSeries G (r + 1) := by
          intro z hz
          rcases Finset.mem_union.mp hz with hzs | hzv
          · exact hs' z hzs
          · exact Subgroup.upperCentralSeries_mono G (Nat.le_succ r) (hV z hzv)
        obtain ⟨W, hW_mem, hW_conj⟩ := conj_pow_word y (r + 1) U₀ hU₀
        let V' : Finset G := V ∪ W
        have hV' : ∀ v ∈ V', v ∈ Subgroup.upperCentralSeries G r := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvv | hvw
          · exact hV v hvv
          · exact hW_mem v hvw
        obtain ⟨C', d', hC'1, hBound'⟩ := ih_s hs' V' hV'
        let B : Finset G := s' ∪ V'
        let K : ℕ := r + 2
        have hcomm : ∀ z ∈ U₀, ∀ t : ℕ,
            ∃ wz : List G, wz.length ≤ (t + 1) ^ K ∧ (∀ x ∈ wz, x ∈ B) ∧
              z * y ^ t = y ^ t * wz.prod := by
          intro z hz t
          obtain ⟨lz, hlz_len, hlz_mem, hlz_prod⟩ := hW_conj z hz t
          refine ⟨z :: lz, ?_, ?_, ?_⟩
          · simp only [List.length_cons]
            have h1_le : 1 ≤ (t + 1) ^ (r + 1) := Nat.one_le_pow (r + 1) (t + 1) (by omega)
            have hexp : (t + 1) ^ K = t * (t + 1) ^ (r + 1) + 1 * (t + 1) ^ (r + 1) := by
              dsimp [K]
              ring
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxl
            · rcases Finset.mem_union.mp hz with hzs | hzv
              · exact Finset.mem_union_left V' hzs
              · exact Finset.mem_union_right s' (Finset.mem_union_left W hzv)
            · exact Finset.mem_union_right s' (Finset.mem_union_right V (hlz_mem x hxl))
          · rw [List.prod_cons, ← hlz_prod]
            have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
            rw [hip]
            group
        let C : ℕ := 2 * C' * (2 ^ K) ^ d'
        let d : ℕ := (K + 1) * d' + 1
        have hC1 : 1 ≤ C := by
          dsimp [C]
          have hpow1 : 1 ≤ (2 ^ K) ^ d' :=
            Nat.one_le_pow d' (2 ^ K) (Nat.one_le_pow K 2 (by omega))
          exact Nat.mul_pos (by omega) hpow1
        refine ⟨C, d, hC1, ?_⟩
        intro n hn
        let R_n : ℕ := 2 ^ K * n ^ (K + 1)
        have hRn1 : 1 ≤ R_n :=
          Nat.mul_pos (Nat.one_le_pow K 2 (by omega)) (Nat.one_le_pow (K + 1) n hn)
        have hsub : wordBall (insert y s' ∪ V) n ⊆
            (Finset.range (n + 1) ×ˢ wordBall B R_n).image (fun p => y ^ p.1 * p.2) := by
          intro g hg
          obtain ⟨l, hl_len, hl_mem, rfl⟩ := (mem_wordBall_iff _ n g).mp hg
          have hl_split : ∀ x ∈ l, x = y ∨ x ∈ U₀ := by
            intro x hx
            rcases Finset.mem_union.mp (hl_mem x hx) with hxs | hxv
            · rcases Finset.mem_insert.mp hxs with rfl | hxs'
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_union_left V hxs')
            · exact Or.inr (Finset.mem_union_right s' hxv)
          obtain ⟨t, w, ht_le, hw_len, hw_mem, hw_prod⟩ := pull_letter_front hcomm l hl_split
          rw [hw_prod]
          apply Finset.mem_image.mpr
          refine ⟨(t, w.prod), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
          apply (mem_wordBall_iff B R_n w.prod).mpr
          refine ⟨w, ?_, hw_mem, rfl⟩
          have hw_le_n : w.length ≤ n * (n + 1) ^ K :=
            hw_len.trans (Nat.mul_le_mul hl_len (Nat.pow_le_pow_left (by omega) K))
          have hn1_le : (n + 1) ^ K ≤ (2 * n) ^ K :=
            Nat.pow_le_pow_left (by omega) K
          have h2n_eq : n * (2 * n) ^ K = R_n := by
            dsimp [R_n]
            rw [mul_pow 2 n K]
            ring
          exact hw_le_n.trans ((Nat.mul_le_mul_left n hn1_le).trans h2n_eq.le)
        calc (wordBall (insert y s' ∪ V) n).card
            ≤ ((Finset.range (n + 1) ×ˢ wordBall B R_n).image (fun p => y ^ p.1 * p.2)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (n + 1) ×ˢ wordBall B R_n).card := Finset.card_image_le
          _ = (n + 1) * (wordBall B R_n).card := by
              rw [Finset.card_product, Finset.card_range]
          _ ≤ (2 * n) * (C' * R_n ^ d') :=
              Nat.mul_le_mul (by omega) (hBound' R_n hRn1)
          _ = C * n ^ d := by
              dsimp [C, d, R_n]
              rw [mul_pow (2 ^ K) (n ^ (K + 1)) d', ← pow_mul n (K + 1) d',
                pow_succ n ((K + 1) * d')]
              ring
    intro T hT
    simpa using h_inner T hT ∅ (by simp)

theorem polynomial_of_nilpotent (G : Type*) [Group G] [hfg : Group.FG G]
    (hnil : Group.IsNilpotent G) : HasPolynomialGrowth G := by
  classical
  obtain ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp hfg
  obtain ⟨c, hc_top⟩ := hnil.nilpotent'
  let S_fin : Finset G := hS_fin.toFinset
  let A₀ : Finset G := S_fin ∪ S_fin.image (·⁻¹)
  have hA₀_mem : ∀ x ∈ A₀, x ∈ Subgroup.upperCentralSeries G c := by
    intro x _
    rw [hc_top]
    exact Subgroup.mem_top x
  obtain ⟨C, d, hC1, hCard⟩ := wordBall_poly_upperCentralSeries c A₀ hA₀_mem
  have hC_pos : 0 < C := by omega
  refine ⟨S, hS_fin, hS_cl, (C : ℝ), d, by exact_mod_cast hC_pos, ?_⟩
  intro n hn
  have hsub : GromovPolynomialGrowth.CayleyBall S n ⊆ (wordBall A₀ n : Set G) := by
    intro g hg
    obtain ⟨l, hl_len, hl_S, rfl⟩ := hg
    rw [Finset.mem_coe, mem_wordBall_iff]
    refine ⟨l, hl_len, ?_, rfl⟩
    intro x hx
    rcases hl_S x hx with hxS | hxinvS
    · exact Finset.mem_union_left _ (hS_fin.mem_toFinset.mpr hxS)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x⁻¹, hS_fin.mem_toFinset.mpr hxinvS, inv_inv x⟩
  have hncard : GromovPolynomialGrowth.GrowthFunction S n ≤ C * n ^ d := by
    calc GromovPolynomialGrowth.GrowthFunction S n
        = (GromovPolynomialGrowth.CayleyBall S n).ncard := rfl
      _ ≤ (wordBall A₀ n : Set G).ncard :=
          Set.ncard_le_ncard hsub (wordBall A₀ n).finite_toSet
      _ = (wordBall A₀ n).card := Set.ncard_coe_finset (wordBall A₀ n)
      _ ≤ C * n ^ d := hCard n (by omega)
  exact_mod_cast hncard


theorem polynomial_of_virtually_nilpotent [Group.FG G] (h : Group.IsVirtuallyNilpotent G) :
    HasPolynomialGrowth G := by
  obtain ⟨N, hN, hI⟩ := h
  exact polynomial_of_finite_index N (polynomial_of_nilpotent N hN)

private theorem ball_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    {T : Set A} {S : Set B} (hf : ∀ t ∈ T, f t ∈ S) {n : ℕ} {b : A}
    (hb : b ∈ CayleyBall T n) : f b ∈ CayleyBall S n := by
  obtain ⟨l, hl, hs, rfl⟩ := hb
  refine ⟨l.map f, by simpa using hl, ?_, (map_list_prod f l).symm⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rcases hs b hb with h | h
  · exact Or.inl (hf _ h)
  · exact Or.inr (by simpa using hf _ h)

theorem subgroup_degree (H : Subgroup G) {d : ℕ} (h : GrowthAtMost G d) :
    GrowthAtMost H d := by
  intro T hT
  obtain ⟨C, hC, hb⟩ := h _ (hT.image H.subtype)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hh : GrowthFunction T n ≤ GrowthFunction (H.subtype '' T) n :=
    Set.ncard_le_ncard_of_injOn H.subtype
      (fun _ ha => ball_map _ (fun a ha => Set.mem_image_of_mem H.subtype ha) ha)
      Subtype.val_injective.injOn (cayleyBall_finite (hT.image _) n)
  exact (Nat.cast_le.mpr hh).trans (hb n hn)

/-- Distinct powers of a lift of 1 give disjoint translates of the kernel ball. -/
theorem kernel_packing (f : G →* Multiplicative ℤ) {t : G} (ht : f t = Multiplicative.ofAdd 1)
    {T : Set f.ker} (hT : T.Finite) (n : ℕ) :
    (n+1) * GrowthFunction T n ≤ GrowthFunction (insert t (f.ker.subtype '' T)) (2*n) := by
  let S := insert t (f.ker.subtype '' T)
  let pack (p : ℕ × f.ker) : G := t^p.1 * p.2
  have hpack (i : ℕ) (b : f.ker) : Multiplicative.toAdd (f (pack (i,b))) = (i : ℤ) := by
    simp [pack, ht, show f b.val = 1 from b.property, ← ofAdd_nsmul]
  have hi : Function.Injective pack := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h : (i : ℤ) = j := (hpack i a).symm.trans
      ((congrArg (fun x => Multiplicative.toAdd (f x)) he).trans (hpack j b))
    have hij : i = j := by exact_mod_cast h
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hp (i : ℕ) : t^i ∈ CayleyBall S i := by
    induction i with
    | zero => simpa using one_mem_cayleyBall S 0
    | succ i ih => simpa [pow_succ] using cayleyBall_mul S ih
                     (mem_cayleyBall_one_of_mem (Set.mem_insert t _))
  have hmap : Set.MapsTo pack ((Finset.range (n+1) : Set ℕ) ×ˢ CayleyBall T n)
      (CayleyBall S (2*n)) := by
    rintro ⟨i,b⟩ ⟨hi,hb⟩
    have hle : i ≤ n := by simpa using hi
    apply cayleyBall_monotone S (show i+n ≤ 2*n by omega)
    exact cayleyBall_mul S (hp i) (ball_map f.ker.subtype
      (fun a ha => Or.inr (Set.mem_image_of_mem _ ha)) hb)
  have hc := Set.ncard_le_ncard_of_injOn pack hmap hi.injOn
    (cayleyBall_finite ((hT.image _).insert t) (2*n))
  simpa [GrowthFunction, Set.ncard_prod, S] using hc

theorem kernel_degree_drop (f : G →* Multiplicative ℤ) (hf : Function.Surjective f)
    {d : ℕ} (h : GrowthAtMost G (d+1)) : GrowthAtMost f.ker d := by
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  intro T hT
  obtain ⟨C, hC, hb⟩ := h _ ((hT.image f.ker.subtype).insert t)
  refine ⟨C * (2 : ℝ)^(d+1), by positivity, fun n hn => ?_⟩
  have hh := kernel_packing f ht hT n
  have hh' : ((n : ℝ)+1) * GrowthFunction T n ≤
      GrowthFunction (insert t (f.ker.subtype '' T)) (2*n) := by exact_mod_cast hh
  have hh'' := hh'.trans (hb (2*n) (by omega))
  push_cast at hh''
  rw [mul_pow, pow_succ (n : ℝ)] at hh''
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_right hn').mp
  nlinarith [show (0 : ℝ) ≤ GrowthFunction T n by positivity]


/-- Polynomial growth prevents the subgroups generated by successive slices of a ball
from increasing strictly at every second radius. -/
theorem exists_stable_slice {d : ℕ} (h : GrowthAtMost G d) {S : Set G} (hS : S.Finite)
    (K : Set G) (m : ℕ) : ∃ r ≥ m,
      K ∩ CayleyBall S (r+2) ⊆ Subgroup.closure (K ∩ CayleyBall S r) := by
  classical
  let W (n : ℕ) := K ∩ CayleyBall S (m+2*n)
  let H (n : ℕ) := Subgroup.closure (W n)
  have hmono : Monotone H := fun i j hij => Subgroup.closure_mono
    (Set.inter_subset_inter_right _ (cayleyBall_monotone S (show m+2*i ≤ m+2*j by omega)))
  by_contra hall
  have hx (i : ℕ) : ∃ x ∈ W (i+1), x ∉ H i := by
    by_contra! hn
    apply hall
    refine ⟨m+2*i, by omega, fun x hx => hn x ?_⟩
    simpa [W, Nat.mul_add, Nat.add_assoc] using hx
  let radius (i : ℕ) := (m+2)*i^2
  have packed (i : ℕ) : ∃ E : Set G, E.Finite ∧ E ⊆ H i ∧ E ⊆ CayleyBall S (radius i) ∧
      E.ncard = 2^i := by
    induction i with
    | zero =>
      exact ⟨{1}, Set.finite_singleton _, Set.singleton_subset_iff.mpr (H 0).one_mem,
        Set.singleton_subset_iff.mpr (one_mem_cayleyBall ..), by simp⟩
    | succ i ih =>
      obtain ⟨E, he, heH, heB, hcard⟩ := ih
      obtain ⟨x, hxW, hxH⟩ := hx i
      let F := (fun a => a*x) '' E
      have hf : F.Finite := he.image _
      have hdis : Disjoint E F := by
        rw [Set.disjoint_left]
        rintro _ ha ⟨b, hb, rfl⟩
        exact hxH (by simpa using (H i).mul_mem ((H i).inv_mem (heH hb)) (heH ha))
      have hR : radius i + (m+2*(i+1)) ≤ radius (i+1) := by
        dsimp [radius]
        nlinarith
      have hle := hmono (Nat.le_succ i)
      refine ⟨E ∪ F, he.union hf, Set.union_subset (heH.trans hle) ?_,
        Set.union_subset (heB.trans (cayleyBall_monotone S (by omega))) ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact (H (i+1)).mul_mem (hle (heH ha)) (Subgroup.subset_closure hxW)
      · rintro _ ⟨a, ha, rfl⟩
        exact cayleyBall_monotone S hR (cayleyBall_mul S (heB ha) hxW.2)
      · rw [Set.ncard_union_eq hdis he hf, show F.ncard = E.ncard from
          Set.ncard_image_of_injective _ (mul_left_injective x), hcard, pow_succ]
        omega
  obtain ⟨C, hC, hb⟩ := h S hS
  let D := C * ((m+2 : ℕ) : ℝ)^d
  have hD : 0 < D := by dsimp [D]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2*d) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨i, hsmall, hi⟩ := ((hlim.eventually (gt_mem_nhds (inv_pos.mpr hD))).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨E, _, _, hEB, hcard⟩ := packed i
  have hbound : 2^i ≤ GrowthFunction S (radius i) :=
    hcard ▸ Set.ncard_le_ncard hEB (cayleyBall_finite hS _)
  have hpos : 0 < radius i := by dsimp [radius]; positivity
  have hh := (show (2:ℝ)^i ≤ GrowthFunction S (radius i) by exact_mod_cast hbound).trans
    (hb _ hpos)
  change (i:ℝ)^(2*d) / 2^i < D⁻¹ at hsmall
  have hlt := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp hsmall
  have hg : D * (i:ℝ)^(2*d) < (2:ℝ)^i := by
    simpa [← mul_assoc, ne_of_gt hD] using mul_lt_mul_of_pos_left hlt hD
  apply (not_lt_of_ge hh)
  simpa [radius, D, mul_pow, pow_mul, mul_assoc] using hg

/-- The kernel of a surjection to the integers is finitely generated under polynomial
growth. At a stable radius its short elements generate a normal subgroup. -/
theorem kernel_fg {d : ℕ} [Group.FG G] (h : GrowthAtMost G d)
    (f : G →* Multiplicative ℤ) (hf : Function.Surjective f) : Group.FG f.ker := by
  classical
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let sectionHom := zpowersHom G t
  have hsec : f.comp sectionHom = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [sectionHom] using ht
  let error (s : G) := s⁻¹ * sectionHom (f s)
  have herr (s : G) : error s ∈ f.ker := by
    have hh : f (sectionHom (f s)) = f s := DFunLike.congr_fun hsec (f s)
    simp [error, MonoidHom.mem_ker, hh]
  obtain ⟨m, _, hm⟩ := exists_radius hgen (hS.image error)
  obtain ⟨r, hr, hstable⟩ := exists_stable_slice h hS (f.ker : Set G) m
  let U := (f.ker : Set G) ∩ CayleyBall S r
  let N := Subgroup.closure U
  have conj_bound {a : G} (ha : a ∈ CayleyBall S 1) :
      N.map (MulAut.conj a).toMonoidHom ≤ N := by
    rw [show N = Subgroup.closure U from rfl, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    apply hstable
    refine ⟨f.normal_ker.conj_mem x hx.1 a, ?_⟩
    simpa [MulAut.conj_apply, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      cayleyBall_mul S (cayleyBall_mul S ha hx.2) (cayleyBall_inv S ha)
  have hnormal : N.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    have ha' := mem_cayleyBall_one_of_mem ha
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    constructor
    · exact fun hx => conj_bound ha' ⟨x,hx,rfl⟩
    · intro hx
      have hpre := conj_bound (cayleyBall_inv S ha') ⟨_,hx,rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using hpre
  let q := QuotientGroup.mk' N
  have heq : q = (q.comp sectionHom).comp f := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro a ha
    apply QuotientGroup.eq.mpr
    exact Subgroup.subset_closure (show error a ∈ U from
      ⟨herr _, cayleyBall_monotone S hr (hm (Set.mem_image_of_mem error ha))⟩)
  have hN : N = f.ker := by
    refine le_antisymm ((Subgroup.closure_le _).mpr Set.inter_subset_left) ?_
    intro a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change q a = 1
    rw [heq, MonoidHom.comp_apply, show f a = 1 from ha, map_one]
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact f.ker.fg_iff.mpr ⟨U, hN, (cayleyBall_finite hS r).subset Set.inter_subset_right⟩

private theorem polynomial_of_degree [Group.FG G] {d : ℕ} (h : GrowthAtMost G d) :
    HasPolynomialGrowth G := by
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨C, hC, hb⟩ := h S hS
  exact ⟨S, hS, hgen, C, d, hC, hb⟩

private theorem finite_of_degree_zero [Group.FG G] (h : GrowthAtMost G 0) : Finite G := by
  by_contra! hinf
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨C, _, hb⟩ := h S hS
  obtain ⟨n, hn, hgt⟩ := Filter.exists_lt_of_tendsto_atTop
    (tendsto_atTop_growthFunction_of_infinite hS hgen) 1 ⌈C⌉₊
  have hle : (GrowthFunction S n : ℝ) ≤ C := by simpa using hb n (by omega)
  exact (not_lt_of_ge (hle.trans (Nat.le_ceil C))) (by exact_mod_cast hgt)

private theorem virtually_nilpotent_over_finite_index (H : Subgroup G) [H.FiniteIndex]
    (h : Group.IsVirtuallyNilpotent H) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hN, hi⟩ := h
  refine ⟨N.map H.subtype, Group.nilpotent_of_mulEquiv
    (N.equivMapOfInjective H.subtype H.subtype_injective), ⟨?_⟩⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero hi.index_ne_zero H.index_ne_zero_of_finite

/-- Induction on the growth exponent. The outstanding inputs concern the existence of
an integer quotient and virtual nilpotence for the resulting cyclic extension. -/
theorem solution_of_cyclic_reduction
    (quotientStep : ∀ (A : Type u) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∃ (H : Subgroup A), H.FiniteIndex ∧
        ∃ f : H →* Multiplicative ℤ, Function.Surjective f)
    (extensionStep : ∀ (A : Type u) [Group A] [Group.FG A], HasPolynomialGrowth A →
      ∀ f : A →* Multiplicative ℤ, Function.Surjective f →
        Group.IsVirtuallyNilpotent f.ker → Group.IsVirtuallyNilpotent A) :
    type_of% @GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.{u} := by
  have step (d : ℕ) : ∀ (A : Type u) [Group A] [Group.FG A],
      GrowthAtMost A d → Group.IsVirtuallyNilpotent A := by
    induction d with
    | zero =>
      intro A _ _ h
      have := finite_of_degree_zero h
      exact finite_case.2
    | succ d ih =>
      intro A _ _ h
      cases finite_or_infinite A with
      | inl hfin => exact finite_case.2
      | inr hinf =>
        obtain ⟨H, hI, f, hf⟩ := quotientStep A (polynomial_of_degree h)
        have hH := subgroup_degree H h
        have := kernel_fg hH f hf
        exact virtually_nilpotent_over_finite_index H (extensionStep H (polynomial_of_degree hH)
          f hf (ih f.ker (kernel_degree_drop f hf hH)))
  intro A _ _
  refine ⟨fun h => ?_, polynomial_of_virtually_nilpotent⟩
  obtain ⟨d, hd⟩ := exists_growth_degree h
  exact step d A hd

private theorem lift_ball {A : Type*} [Group A] (f : G →* A) (S : Set G) (n : ℕ) :
    CayleyBall (f '' S) n ⊆ f '' CayleyBall S n := by
  have liftWord (l : List A) (hl : ∀ a ∈ l, a ∈ f '' S ∨ a⁻¹ ∈ f '' S) :
      ∃ b ∈ CayleyBall S l.length, f b = l.prod := by
    induction l with
    | nil => exact ⟨1, one_mem_cayleyBall .., by simp⟩
    | cons a l ih =>
      obtain ⟨b, hB, hb⟩ := ih (fun c hc => hl c (by simp [hc]))
      have hletter : ∃ x ∈ CayleyBall S 1, f x = a := by
        rcases hl a (by simp) with ⟨x,hx,hxa⟩ | ⟨x,hx,hxa⟩
        · exact ⟨x, mem_cayleyBall_one_of_mem hx, hxa⟩
        · exact ⟨x⁻¹, cayleyBall_inv S (mem_cayleyBall_one_of_mem hx), by simp [hxa]⟩
      obtain ⟨x, hx, hxa⟩ := hletter
      exact ⟨x*b, by simpa [Nat.add_comm] using cayleyBall_mul S hx hB, by simp [hxa, hb]⟩
  rintro _ ⟨l, hl, ha, rfl⟩
  obtain ⟨b, hB, he⟩ := liftWord l ha
  exact ⟨b, cayleyBall_monotone S hl hB, he⟩

/-- Taking a quotient can only decrease the number of elements reached by a word. -/
theorem polynomial_of_surjection {A : Type*} [Group A] (f : G →* A) (hf : Function.Surjective f)
    (h : HasPolynomialGrowth G) : HasPolynomialGrowth A := by
  obtain ⟨S, hS, hgen, C, d, hC, hb⟩ := h
  refine ⟨f '' S, hS.image _, ?_, C, d, hC, fun n hn => ?_⟩
  · rw [← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ hf]
  have hsub := lift_ball f S n
  have hle : GrowthFunction (f '' S) n ≤ GrowthFunction S n :=
    (Set.ncard_le_ncard hsub ((cayleyBall_finite hS n).image _)).trans
      (Set.ncard_image_le (cayleyBall_finite hS n))
  exact (Nat.cast_le.mpr hle).trans (hb n hn)

/-- Killing an element of infinite order lowers the polynomial growth exponent.
Each short word downstairs has at least n+1 distinct lifts of length at most 2n. -/
theorem quotient_degree_drop {B : Type*} [Group B] (f : G →* B) (hf : Function.Surjective f)
    (z : G) (hz : f z = 1) (hinf : ¬ IsOfFinOrder z) {d : ℕ}
    (h : GrowthAtMost G (d+1)) : GrowthAtMost B d := by
  classical
  intro T hT
  let S := insert z (Function.surjInv hf '' T)
  have hS : S.Finite := (hT.image _).insert _
  have him : T ⊆ f '' S := by
    intro x hx
    exact ⟨_, Or.inr (Set.mem_image_of_mem _ hx), Function.surjInv_eq hf x⟩
  obtain ⟨C, hC, hb⟩ := h S hS
  refine ⟨C * (2:ℝ)^(d+1), by positivity, fun n hn => ?_⟩
  have hlift (x : CayleyBall T n) : ∃ y ∈ CayleyBall S n, f y = x := by
    apply lift_ball f S n
    exact ball_map (MonoidHom.id B) (fun a ha => him ha) x.2
  choose lift hball hval using hlift
  let pack (p : Fin (n+1) × CayleyBall T n) : G := z^(p.1 : ℕ) * lift p.2
  have hp : Function.Injective pack := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hx : x = y := Subtype.ext (by simpa [pack, hz, hval] using congrArg f he)
    subst y
    exact Prod.ext (Fin.ext (injective_pow_iff_not_isOfFinOrder.mpr hinf (mul_right_cancel he))) rfl
  have hzB (i : ℕ) : z^i ∈ CayleyBall S i := by
    induction i with
    | zero => simpa using one_mem_cayleyBall S 0
    | succ i ih => simpa [pow_succ] using cayleyBall_mul S ih
                     (mem_cayleyBall_one_of_mem (Set.mem_insert z _))
  have hmap : Set.range pack ⊆ CayleyBall S (2*n) := by
    rintro _ ⟨⟨i,x⟩,rfl⟩
    apply cayleyBall_monotone S (show (i:ℕ)+n ≤ 2*n by omega)
    exact cayleyBall_mul S (hzB _) (hball x)
  have hc := Set.ncard_le_ncard hmap (cayleyBall_finite hS _)
  have hbound : (n+1) * GrowthFunction T n ≤ GrowthFunction S (2*n) := by
    simpa [Set.ncard_range_of_injective hp, Nat.card_prod, Nat.card_coe_set_eq, GrowthFunction] using hc
  have hh := (show ((n:ℝ)+1) * GrowthFunction T n ≤ GrowthFunction S (2*n) by
    exact_mod_cast hbound).trans (hb _ (by omega))
  push_cast at hh
  rw [mul_pow, pow_succ (n:ℝ)] at hh
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < n by exact_mod_cast hn)).mp
  nlinarith [show (0:ℝ) ≤ GrowthFunction T n by positivity]

theorem paired_good_scales (h : ℕ → ℝ) (hmono : Monotone h) (A D a : ℝ)
    (hub : ∀ i, h i ≤ A + D*i) (ha : 3*D < a) (w N : ℕ) (hw : 0 < w) :
    ∃ i ≥ N, ∃ j, i+w < j ∧ j < i+3*w ∧ h (j+1)-h i < w*a ∧
      h (i+1)-h i < a ∧ h (j+1)-h j < a := by
  have block : ∃ b ≥ N, h (b+3*w)-h b < w*a := by
    by_contra! hbad
    have lower (k : ℕ) : h N + k*(w*a) ≤ h (N+(3*w)*k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hh := hbad (N+(3*w)*k) (Nat.le_add_right ..)
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_add_one]
        linarith
    have hpos : 0 < (w:ℝ)*(a-3*D) := mul_pos (by exact_mod_cast hw) (sub_pos.mpr ha)
    obtain ⟨k, hk⟩ := exists_nat_gt ((A + D*N - h N) / ((w:ℝ)*(a-3*D)))
    have hx := (div_lt_iff₀ hpos).mp hk
    have hh := (lower k).trans (hub _)
    push_cast at hh
    linarith
  obtain ⟨b,hb,hb'⟩ := block
  have small (c : ℕ) (hc : h (c+w)-h c < w*a) : ∃ i, c ≤ i ∧ i < c+w ∧ h (i+1)-h i < a := by
    by_contra! hall
    have lower (k : ℕ) (hk : k ≤ w) : k*a ≤ h (c+k)-h c := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hh := hall (c+k) (by omega) (by omega)
        have hh' := ih (by omega)
        rw [Nat.cast_add_one, ← Nat.add_assoc]
        linarith
    exact hc.not_ge (lower w le_rfl)
  obtain ⟨i,hi,hi',hi''⟩ := small b (by linarith [hmono (show b+w ≤ b+3*w by omega)])
  obtain ⟨j,hj,hj',hj''⟩ := small (b+2*w) (by
    rw [show b+2*w+w = b+3*w by omega]
    linarith [hmono (show b ≤ b+2*w by omega)])
  exact ⟨i, by omega, j, by omega, by omega, by
    linarith [hmono hi, hmono (show j+1 ≤ b+3*w by omega)], hi'', hj''⟩

/-- Balls with arbitrarily small relative boundary occur arbitrarily far out. -/
theorem arbitrarily_small_relative_boundary {d : ℕ} (h : GrowthAtMost G d)
    {S : Set G} (hS : S.Finite) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ r ≥ m, (GrowthFunction S (r+1) : ℝ) ≤ (1+ε) * GrowthFunction S r := by
  by_contra! hn
  have hl (n : ℕ) : (1+ε)^n ≤ GrowthFunction S (m+n) := by
    induction n with
    | zero =>
      have hb : 1 ≤ GrowthFunction S m := (Set.ncard_pos (cayleyBall_finite hS m)).mpr
        ⟨1, one_mem_cayleyBall ..⟩
      simp only [pow_zero, Nat.add_zero]
      exact_mod_cast hb
    | succ n ih =>
      rw [pow_succ', ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hn _ (by omega)).le
  obtain ⟨C,hC,hb⟩ := h S hS
  let D := C*((m:ℝ)+1)^d
  have hD : 0 < D := by dsimp [D]; positivity
  have hp : 1 < 1+ε := by linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d hp
  obtain ⟨n, hn', hnpos⟩ := ((hlim.eventually (gt_mem_nhds (inv_pos.mpr hD))).and
    (Filter.eventually_gt_atTop 0)).exists
  have hh := (hl n).trans (hb _ (Nat.add_pos_right _ hnpos))
  push_cast at hh
  have hnm : (m:ℝ)+n ≤ ((m:ℝ)+1)*n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hnpos
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr h1)]
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnm d) hC.le)
  rw [mul_pow, ← mul_assoc] at hh'
  change (n:ℝ)^d / (1+ε)^n < D⁻¹ at hn'
  have hlt := (div_lt_iff₀ (by positivity : 0 < (1+ε)^n)).mp hn'
  have hh'' := mul_lt_mul_of_pos_left hlt hD
  exact (not_lt_of_ge hh') (by simpa [← mul_assoc, ne_of_gt hD] using hh'')

noncomputable def ballFinset (S : Finset G) (n : ℕ) : Finset G :=
  (cayleyBall_finite S.finite_toSet n).toFinset

@[simp] private theorem mem_ballFinset {S : Finset G} {n : ℕ} {x : G} :
    x ∈ ballFinset S n ↔ x ∈ CayleyBall (S : Set G) n := Set.Finite.mem_toFinset _

private theorem sum_injective_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (j : α → β) (hj : Function.Injective j)
    (hm : ∀ x ∈ s, j x ∈ t) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ s, f (j x) ≤ ∑ y ∈ t, f y := by
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hm) (fun x _ _ => hf x)

/-- The sum over ordered pairs controls oscillation on a discrete ball. Each
translated path of length at most 2R pays at most (2R)² times the energy on B(3R). -/
theorem discrete_poincare_pairs (S : Finset G) (R : ℕ) (f : G → ℝ) :
    ∑ x ∈ ballFinset S R, ∑ y ∈ ballFinset S R, (f y - f x)^2 ≤
      (GrowthFunction (S : Set G) (2*R) : ℝ) * (2*(R:ℝ))^2 *
        ∑ x ∈ ballFinset S (3*R), ∑ s ∈ ballFinset S 1, (f (x*s) - f x)^2 := by
  classical
  let B := ballFinset S R
  let D := ballFinset S (3*R)
  let U := ballFinset S 1
  let E := ∑ x ∈ D, ∑ s ∈ U, (f (x*s) - f x)^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let V (g : G) : EuclideanSpace ℝ B := WithLp.toLp 2 fun x => f ((x:G)*g)
  have hd (a b : G) : dist (V a) (V b)^2 = ∑ x ∈ B, (f (x*a) - f (x*b))^2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [V, Real.norm_eq_abs]
    exact Finset.sum_attach B (fun x => (f (x*a) - f (x*b))^2)
  have edge {g s : G} (hg : g ∈ CayleyBall (S:Set G) (2*R)) (hs : s ∈ U) :
      dist (V (g*s)) (V g) ≤ Real.sqrt E := by
    apply Real.le_sqrt_of_sq_le
    rw [hd]
    have hm (x : G) (hx : x ∈ B) : x*g ∈ D := by
      apply mem_ballFinset.mpr
      rw [show 3*R = R+2*R by omega]
      exact cayleyBall_mul _ (mem_ballFinset.mp hx) hg
    calc
      _ = ∑ x ∈ B, (f ((x*g)*s) - f (x*g))^2 := by simp only [mul_assoc]
      _ ≤ ∑ y ∈ D, (f (y*s) - f y)^2 :=
        sum_injective_le B D (·*g) (mul_left_injective g) hm (fun y => (f (y*s) - f y)^2) (fun _ => sq_nonneg _)
      _ ≤ E := Finset.sum_le_sum fun x _ =>
        Finset.single_le_sum (f := fun a => (f (x*a) - f x)^2) (fun _ _ => sq_nonneg _) hs
  have path (l : List G) (hl : ∀ s ∈ l, s ∈ U) (g : G) (k : ℕ)
      (hg : g ∈ CayleyBall (S:Set G) k) (hk : k+l.length ≤ 2*R) :
      dist (V (g*l.prod)) (V g) ≤ l.length * Real.sqrt E := by
    induction l generalizing g k with
    | nil => simp
    | cons s l ih =>
      have hs := hl s (by simp)
      have hgs := cayleyBall_mul (S:Set G) hg (mem_ballFinset.mp hs)
      have hh := ih (fun a ha => hl a (by simp [ha])) (g*s) (k+1) hgs (by simp at hk; omega)
      have he := edge (cayleyBall_monotone _ (by simp at hk; omega : k ≤ 2*R) hg) hs
      calc
        _ = dist (V ((g*s)*l.prod)) (V g) := by simp [mul_assoc]
        _ ≤ _ := dist_triangle _ (V (g*s)) _
        _ ≤ _ := by simp only [List.length_cons, Nat.cast_add_one, add_mul, one_mul]; exact add_le_add hh he
  have fixedPath (g : G) (hg : g ∈ ballFinset S (2*R)) :
      ∑ x ∈ B, (f (x*g) - f x)^2 ≤ (2*(R:ℝ))^2 * E := by
    obtain ⟨l, hn, hl, rfl⟩ := mem_ballFinset.mp hg
    have hh := path l (fun a ha => mem_ballFinset.mpr (by
      rcases hl a ha with h | h
      · exact mem_cayleyBall_one_of_mem h
      · simpa using cayleyBall_inv (S:Set G) (mem_cayleyBall_one_of_mem h))) 1 0
      (one_mem_cayleyBall ..) (by simpa using hn)
    simp only [one_mul] at hh
    have hlen : (l.length:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast hn
    have hsq := pow_le_pow_left₀ dist_nonneg
      (hh.trans (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))) 2
    simpa [hd, mul_pow, Real.sq_sqrt hE] using hsq
  have inner (x : G) (hx : x ∈ B) :
      ∑ y ∈ B, (f y - f x)^2 ≤ ∑ g ∈ ballFinset S (2*R), (f (x*g) - f x)^2 := by
    have hm (y : G) (hy : y ∈ B) : x⁻¹*y ∈ ballFinset S (2*R) := by
      apply mem_ballFinset.mpr
      simpa [two_mul] using cayleyBall_mul (S:Set G) (cayleyBall_inv _ (mem_ballFinset.mp hx)) (mem_ballFinset.mp hy)
    simpa using sum_injective_le B (ballFinset S (2*R)) (x⁻¹*·) (mul_right_injective _) hm
      (fun g => (f (x*g) - f x)^2) (fun _ => sq_nonneg _)
  calc
    _ ≤ ∑ x ∈ B, ∑ g ∈ ballFinset S (2*R), (f (x*g) - f x)^2 := Finset.sum_le_sum inner
    _ = ∑ g ∈ ballFinset S (2*R), ∑ x ∈ B, (f (x*g) - f x)^2 := Finset.sum_comm
    _ ≤ ∑ _g ∈ ballFinset S (2*R), (2*(R:ℝ))^2 * E := Finset.sum_le_sum fixedPath
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
                rw [show (ballFinset S (2*R)).card = GrowthFunction (S:Set G) (2*R) from
                  (Set.ncard_eq_toFinset_card _ (cayleyBall_finite S.finite_toSet _)).symm]

/-- The mean oscillation form of the discrete Poincaré inequality, with the
volume factor on the left to avoid division by the ball cardinality. -/
theorem discrete_poincare (S : Finset G) (R : ℕ) (f : G → ℝ) :
    let B := ballFinset S R
    let avg := (∑ x ∈ B, f x) / B.card
    2 * (B.card : ℝ) * (∑ x ∈ B, (f x - avg)^2) ≤
      (GrowthFunction (S:Set G) (2*R) : ℝ) * (2*(R:ℝ))^2 *
        ∑ x ∈ ballFinset S (3*R), ∑ s ∈ ballFinset S 1, (f (x*s) - f x)^2 := by
  intro B avg
  let g (x : G) := f x - avg
  have hn : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, mem_ballFinset.mpr (one_mem_cayleyBall ..)⟩).ne'
  have hsum : ∑ x ∈ B, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, avg]
    field_simp
    ring
  have row (x : G) : (∑ y ∈ B, (f y - f x)^2) = (∑ y ∈ B, (g y)^2) + B.card*(g x)^2 := by
    have eq (y : G) : (f y - f x)^2 = (g y)^2 + (g x)^2 - g y*(2*g x) := by dsimp [g]; ring
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum, zero_mul, sub_zero, Finset.sum_const, nsmul_eq_mul]
  have hh := discrete_poincare_pairs S R f
  change (∑ x ∈ B, ∑ y ∈ B, (f y - f x)^2) ≤ _ at hh
  simp only [row, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hh
  change 2*(B.card:ℝ)*(∑ x ∈ B, (g x)^2) ≤ _
  linarith

/-- Discrete integration by parts for a harmonic function. The cutoff may meet
the boundary provided it vanishes at every point where harmonicity is untested. -/
theorem harmonic_cutoff_identity {X : Type*} (D : Finset X) (w : X → X → ℝ)
    (sym : ∀ x y, w x y = w y x) (f η : X → ℝ)
    (harm : ∀ x ∈ D, η x ≠ 0 → ∑ y ∈ D, w x y * (f x - f y) = 0) :
    ∑ x ∈ D, ∑ y ∈ D, w x y * (η x*f x - η y*f y)^2 =
      ∑ x ∈ D, ∑ y ∈ D, w x y * (η x - η y)^2 * f x * f y := by
  let e (x y : X) := η x^2 * f x * (w x y * (f x - f y))
  have zero : ∑ x ∈ D, ∑ y ∈ D, e x y = 0 := Finset.sum_eq_zero fun x hx => by
    simp only [e, ← Finset.mul_sum]
    by_cases h : η x = 0
    · simp [h]
    · rw [harm _ hx h, mul_zero]
  have flip : ∑ x ∈ D, ∑ y ∈ D, e y x = 0 := Finset.sum_comm.trans zero
  have point (x y : X) : w x y * (η x*f x - η y*f y)^2 =
      w x y * (η x - η y)^2 * f x * f y + (e x y + e y x) := by
    dsimp [e]
    rw [← sym x y]
    ring
  simp only [point, Finset.sum_add_distrib, zero, flip, add_zero]

/-- The reverse Poincaré estimate: the energy of a cutoff harmonic function is
controlled by the squared cutoff slope, the weighted degree, and its squared norm. -/
theorem harmonic_cutoff_energy {X : Type*} (D : Finset X) (w : X → X → ℝ)
    (sym : ∀ x y, w x y = w y x) (pos : ∀ x y, 0 ≤ w x y) (f η : X → ℝ)
    (harm : ∀ x ∈ D, η x ≠ 0 → ∑ y ∈ D, w x y * (f x - f y) = 0)
    (L d : ℝ) (lip : ∀ x ∈ D, ∀ y ∈ D, w x y ≠ 0 → |η x - η y| ≤ L)
    (degree : ∀ x ∈ D, ∑ y ∈ D, w x y ≤ d) :
    ∑ x ∈ D, ∑ y ∈ D, w x y * (η x*f x - η y*f y)^2 ≤
      L^2 * d * ∑ x ∈ D, (f x)^2 := by
  rw [harmonic_cutoff_identity D w sym f η harm]
  let E (x y : X) := w x y * (f x)^2
  have bound : ∑ x ∈ D, ∑ y ∈ D, E x y ≤ d * ∑ x ∈ D, (f x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    dsimp [E]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (degree x hx) (sq_nonneg _)
  have point (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
      w x y * (η x - η y)^2 * f x * f y ≤
        L^2/2 * (E x y + E y x) := by
    dsimp [E]
    rw [← sym x y]
    by_cases hz : w x y = 0
    · simp [hz]
    have hs := pow_le_pow_left₀ (abs_nonneg _) (lip _ hx _ hy hz) 2
    rw [sq_abs] at hs
    have hf : 2*(f x*f y) ≤ (f x)^2 + (f y)^2 := by nlinarith [sq_nonneg (f x - f y)]
    have hh := (mul_le_mul_of_nonneg_left hf (sq_nonneg (η x - η y))).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hh (pos x y)]
  calc
    _ ≤ ∑ x ∈ D, ∑ y ∈ D, L^2/2 * (E x y + E y x) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => point _ hx _ hy
    _ = L^2/2 * ((∑ x ∈ D, ∑ y ∈ D, E x y) + ∑ x ∈ D, ∑ y ∈ D, E y x) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [show (∑ x ∈ D, ∑ y ∈ D, E y x) = ∑ x ∈ D, ∑ y ∈ D, E x y from Finset.sum_comm]
      nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg L)]

/-- A maximal family of disjoint radius-r balls covers B(R) at radius 2r.
The local count also bounds the multiplicity of the cover at any point. -/
theorem cayley_packing_cover (S : Finset G) (R r : ℕ) :
    ∃ C : Finset G, C ⊆ ballFinset S R ∧
      (∀ x ∈ ballFinset S R, ∃ c ∈ C, c⁻¹*x ∈ ballFinset S (2*r)) ∧
      ∀ (D : Finset G), D ⊆ C → ∀ (z : G) (k : ℕ),
        (∀ c ∈ D, z⁻¹*c ∈ ballFinset S k) →
        D.card * GrowthFunction (S : Set G) r ≤ GrowthFunction (S : Set G) (k+r) := by
  classical
  let B := ballFinset S R
  let T := ballFinset S r
  let ball (c : G) := T.image (c*·)
  let fam := B.powerset.filter (fun C : Finset G => (C : Set G).PairwiseDisjoint ball)
  have mem (C : Finset G) : C ∈ fam ↔ C ⊆ B ∧ (C : Set G).PairwiseDisjoint ball := by simp [fam]
  obtain ⟨C,hC,hmax⟩ := fam.exists_max_image Finset.card ⟨∅, (mem _).mpr (by simp)⟩
  obtain ⟨hCB,hdis⟩ := (mem C).mp hC
  refine ⟨C, hCB, fun x hx => ?_, fun D hD z k hz => ?_⟩
  · by_cases hxC : x ∈ C
    · exact ⟨x,hxC,mem_ballFinset.mpr (by simpa using one_mem_cayleyBall (S:Set G) (2*r))⟩
    have hit : ∃ c ∈ C, ¬ Disjoint (ball x) (ball c) := by
      by_contra! hbad
      have hi : insert x C ∈ fam := (mem _).mpr ⟨Finset.insert_subset hx hCB, by
        rw [Finset.coe_insert]
        exact (Set.pairwiseDisjoint_insert_of_notMem hxC).mpr ⟨hdis,hbad⟩⟩
      have hh := hmax _ hi
      simp [Finset.card_insert_of_notMem hxC] at hh
    obtain ⟨c,hc,hh⟩ := hit
    obtain ⟨y,hy,hz⟩ := Finset.not_disjoint_iff.mp hh
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hy
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hz
    refine ⟨c,hc,mem_ballFinset.mpr ?_⟩
    have hxc : c⁻¹*x = b*a⁻¹ := by
      have h : x*a = c*b := he.trans hb'.symm
      calc c⁻¹*x = c⁻¹*(x*a)*a⁻¹ := by group
           _ = _ := by rw [h]; group
    rw [hxc, two_mul]
    exact cayleyBall_mul _ (mem_ballFinset.mp hb) (cayleyBall_inv _ (mem_ballFinset.mp ha))
  · have hsub : D.biUnion ball ⊆ (ballFinset S (k+r)).image (z*·) := by
      intro y hy
      obtain ⟨c,hc,hy'⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy'
      exact Finset.mem_image.mpr ⟨(z⁻¹*c)*a, mem_ballFinset.mpr (cayleyBall_mul _
        (mem_ballFinset.mp (hz _ hc)) (mem_ballFinset.mp ha)), by group⟩
    have hh := Finset.card_le_card hsub
    rw [Finset.card_biUnion (hdis.subset hD), Finset.card_image_of_injective _ (mul_right_injective z)] at hh
    have hb (c : G) : (ball c).card = T.card := Finset.card_image_of_injective _ (mul_right_injective c)
    have hc (n : ℕ) : (ballFinset S n).card = GrowthFunction (S:Set G) n :=
      (Set.ncard_eq_toFinset_card _ (cayleyBall_finite S.finite_toSet n)).symm
    simpa [hb, T, hc] using hh

/-- Translating the functions themselves retains an infinite image as soon as
one function takes infinitely many values. -/
theorem representation_of_translates (W : Submodule ℝ (G → ℝ)) [Module.Finite ℝ W]
    (hW : ∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W)
    (f : W) (hf : (Set.range f.val).Infinite) :
    ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ), Infinite ρ.range := by
  classical
  let shift (g : G) (v : W) : W := ⟨fun x => v.val (x*g), hW g v.val v.property⟩
  let action : G →* (W ≃ₗ[ℝ] W) := {
    toFun := fun g => {
      toFun := shift g
      invFun := shift g⁻¹
      left_inv := fun v => Subtype.ext (funext fun x => by simp [shift, mul_assoc])
      right_inv := fun v => Subtype.ext (funext fun x => by simp [shift, mul_assoc])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := by ext v x; change v.val (x*1) = _; rw [mul_one]; rfl
    map_mul' := by intro g h; ext v x; change v.val (x*(g*h)) = v.val ((x*g)*h); rw [mul_assoc] }
  let b := Module.finBasis ℝ W
  let e := (Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ W)
  let ρ := e.symm.toMonoidHom.comp action
  refine ⟨_, ρ, ?_⟩
  by_contra! hfin
  let evalAtOne (M : ρ.range) := (e M.val f).val 1
  apply hf
  apply (Set.finite_range evalAtOne).subset
  rintro _ ⟨g,rfl⟩
  use ρ.rangeRestrict g
  change ((e (e.symm (action g))) f).val 1 = f.val g
  rw [e.apply_symm_apply]
  change f.val (1*g) = _
  rw [one_mul]

/-- Maximum principle on a Cayley graph: a harmonic function of finite range
is constant, since every neighbor of a maximum is again a maximum. -/
theorem infinite_range_of_nonconstant_harmonic (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (f : G → ℝ) (harmonic : ∀ x, ∑ s ∈ S, f (s*x) = S.card * f x)
    (hne : ∃ x y, f x ≠ f y) : (Set.range f).Infinite := by
  intro hfin
  obtain ⟨_, ⟨z,rfl⟩, hmax'⟩ := Set.exists_max_image (Set.range f) id hfin (Set.range_nonempty f)
  have hmax (x : G) : f x ≤ f z := hmax' _ ⟨x,rfl⟩
  have neighbor (x : G) (hx : f x = f z) (s : G) (hs : s ∈ S) : f (s*x) = f z := by
    by_contra hne'
    have hlt : ∑ a ∈ S, f (a*x) < ∑ _a ∈ S, f z :=
      Finset.sum_lt_sum (fun a _ => hmax (a*x)) ⟨s,hs,lt_of_le_of_ne (hmax _) hne'⟩
    simp [harmonic, hx] at hlt
  have word (l : List G) (hl : ∀ s ∈ l, s ∈ S) : f (l.prod*z) = f z := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simpa [mul_assoc] using neighbor (l.prod*z) (ih (fun s hs => hl s (by simp [hs])))
        a (hl a (by simp))
  have constant (x : G) : f x = f z := by
    obtain ⟨_, l, _, hl, he⟩ := exists_cayleyBall_mem_of_closure_eq_top hgen (x*z⁻¹)
    have hh := word l (fun s hs => (hl s hs).elim id (fun h => by simpa using hsym _ h))
    simpa [he] using hh
  obtain ⟨x,y,hxy⟩ := hne
  exact hxy ((constant x).trans (constant y).symm)

/-- Harmonic functions whose change across a generator edge is uniformly bounded. -/
def lipschitzHarmonic (S : Finset G) : Submodule ℝ (G → ℝ) where
  carrier := {f | (∀ x, ∑ s ∈ S, f (s*x) = S.card * f x) ∧
    ∃ C : ℝ, ∀ s ∈ S, ∀ x, |f (s*x) - f x| ≤ C}
  zero_mem' := ⟨by simp, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf,C,hC⟩ ⟨hg,D,hD⟩
    refine ⟨fun x => ?_, C+D, fun s hs x => ?_⟩
    · simp [Finset.sum_add_distrib, hf, hg, mul_add]
    · change |(f (s*x)+g (s*x))-(f x+g x)| ≤ _
      rw [add_sub_add_comm]
      exact (abs_add_le ..).trans (add_le_add (hC _ hs _) (hD _ hs _))
  smul_mem' := by
    rintro c f ⟨hf,C,hC⟩
    refine ⟨fun x => ?_, |c| * C, fun s hs x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf]; ring
    · change |c*f (s*x) - c*f x| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _ hs _) (abs_nonneg _)

theorem representation_of_lipschitz_harmonic (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    [Module.Finite ℝ (lipschitzHarmonic S)] (f : lipschitzHarmonic S)
    (hne : ∃ x y, f.val x ≠ f.val y) :
    ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ), Infinite ρ.range := by
  apply representation_of_translates (lipschitzHarmonic S) _ f
    (infinite_range_of_nonconstant_harmonic S hsym hgen f.val f.2.1 hne)
  rintro g v ⟨hv,C,hC⟩
  exact ⟨fun x => by simpa only [mul_assoc] using hv (x*g),
    C, fun s hs x => by simpa only [mul_assoc] using hC s hs (x*g)⟩

open Filter Topology in
/-- Uniformly edge-Lipschitz approximate solutions with a nonvanishing edge
gradient have a nonconstant harmonic limit. A common ultrafilter takes all
pointwise limits and preserves the finite sum in the harmonic equation. -/
theorem harmonic_of_approximate (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (u : ℕ → G → ℝ)
    (hbase : ∀ n, u n 1 = 0) (hedge : ∀ n s, s ∈ S → ∀ x, |u n (s*x) - u n x| ≤ 1)
    (hnorm : ∀ n, 1 ≤ ∑ s ∈ S, |u n s|)
    (hdef : ∀ x, Tendsto (fun n => (∑ s ∈ S, u n (s*x)) - S.card * u n x) atTop (𝓝 0)) :
    ∃ f : lipschitzHarmonic S, ∃ x y, f.val x ≠ f.val y := by
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have bounded (x : G) : ∃ C : ℝ, ∀ n, |u n x| ≤ C := by
    obtain ⟨_,l,hlen,hl,rfl⟩ := exists_cayleyBall_mem_of_closure_eq_top hgen x
    refine ⟨l.length, fun n => ?_⟩
    clear hlen
    induction l with
    | nil => simp [hbase]
    | cons s l ih =>
      have hs : s ∈ S := (hl s (by simp)).elim id (fun h => by simpa using hsym _ h)
      have ht := ih (fun a ha => hl a (by simp [ha]))
      have hb := (abs_le.mp (hedge n s hs l.prod))
      rw [List.prod_cons, List.length_cons, Nat.cast_add_one, abs_le]
      exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have point (x : G) : ∃ a : ℝ, Tendsto (fun n => u n x) F (𝓝 a) := by
    obtain ⟨C,hC⟩ := bounded x
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
      (F.map (fun n => u n x)) (show ∀ᶠ n in (F : Filter ℕ), u n x ∈ Set.Icc (-C) C from
        Eventually.of_forall fun n => abs_le.mp (hC n))
    exact ⟨a,ha⟩
  choose f hf using point
  have hf0 : f 1 = 0 := tendsto_nhds_unique (hf 1) (by simpa only [hbase] using
    (tendsto_const_nhds (x := (0:ℝ)) (f := (F : Filter ℕ))))
  have hh (x : G) : ∑ s ∈ S, f (s*x) = S.card * f x := by
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique _ ((hdef x).mono_left hF)
    exact (tendsto_finsetSum S (fun s _ => hf (s*x))).sub (tendsto_const_nhds.mul (hf x))
  have hL : f ∈ lipschitzHarmonic S := ⟨hh, 1, fun s hs x =>
    le_of_tendsto_of_tendsto' ((hf (s*x)).sub (hf x)).abs tendsto_const_nhds
      (fun n => hedge n s hs x)⟩
  refine ⟨⟨f,hL⟩, ?_⟩
  have h1 : 1 ≤ ∑ s ∈ S, |f s| := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_finsetSum S (fun s _ => (hf s).abs)) hnorm
  by_contra! he
  have hzero (x : G) : f x = 0 := (he x 1).trans hf0
  simp [hzero] at h1
  linarith

/-- An infinite finitely generated abelian image already supplies an integer quotient. -/
theorem integer_quotient_of_abelian_image {A : Type*} [CommGroup A] [Group.FG G]
    (f : G →* A) (hi : Infinite f.range) : ∃ q : G →* Multiplicative ℤ, Function.Surjective q := by
  have : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  obtain ⟨ι, J, _, _, p, hp, e, ⟨b⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod f.range
  have ⟨j⟩ : Nonempty J := by
    by_contra! hJ
    let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite f.range := Finite.of_injective b b.injective
    exact not_finite f.range
  let proj : f.range →* Multiplicative ℤ := {
    toFun := fun x => (b x).1 j
    map_one' := by simp
    map_mul' := by intro x y; simp }
  have hproj : Function.Surjective proj := by
    intro z
    use b.symm (fun _ => z, 1)
    change (b (b.symm _)).1 j = z
    rw [b.apply_symm_apply]
  exact ⟨proj.comp f.rangeRestrict, hproj.comp f.rangeRestrict_surjective⟩

/-- The three remaining inputs, in representation-theoretic form. -/
theorem solution_of_representation_and_extensions
    (representation : ∀ (A : Type u) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∃ (n : ℕ) (ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℝ),
        Infinite ρ.range)
    (linearQuotient : ∀ (n : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)),
      Group.FG L → Infinite L → HasPolynomialGrowth L →
      Finite ((Matrix.GeneralLinearGroup.det).comp L.subtype).range → ∃ (H : Subgroup L),
        H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f)
    (extensionStep : ∀ (A : Type u) [Group A] [Group.FG A], HasPolynomialGrowth A →
      ∀ f : A →* Multiplicative ℤ, Function.Surjective f →
        Group.IsVirtuallyNilpotent f.ker → Group.IsVirtuallyNilpotent A) :
    type_of% @GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.{u} := by
  apply solution_of_cyclic_reduction _ extensionStep
  intro A _ _ _ hg
  obtain ⟨n, ρ, hI⟩ := representation A hg
  let p := ρ.rangeRestrict
  have hp : Function.Surjective p := ρ.rangeRestrict_surjective
  have hfg : Group.FG ρ.range := Group.fg_of_surjective hp
  let det := Matrix.GeneralLinearGroup.det.comp ρ.range.subtype
  obtain ⟨H, hH, f, hf⟩ : ∃ H : Subgroup ρ.range, H.FiniteIndex ∧
      ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
    cases finite_or_infinite det.range with
    | inl hfin => exact linearQuotient n ρ.range hfg hI (polynomial_of_surjection p hp hg) hfin
    | inr hinf =>
      obtain ⟨q,hq⟩ := integer_quotient_of_abelian_image det hinf
      let topMap : (⊤ : Subgroup ρ.range) →* ρ.range := (⊤ : Subgroup ρ.range).subtype
      have htop : Function.Surjective topMap := fun x => ⟨⟨x, Subgroup.mem_top _⟩, rfl⟩
      exact ⟨⊤, inferInstance, q.comp topMap, hq.comp htop⟩
  refine ⟨H.comap p, ⟨?_⟩, f.comp (p.subgroupComap H),
    hf.comp (p.subgroupComap_surjective_of_surjective H hp)⟩
  rw [H.index_comap_of_surjective hp]
  exact hH.index_ne_zero

/-- A finite-index subgroup of a finitely generated group contains a finite-index
characteristic subgroup. Intersect the kernels of all actions on its coset space. -/
theorem characteristic_refinement [Group.FG G] (N : Subgroup G) [N.FiniteIndex] :
    ∃ C : Subgroup G, C.Characteristic ∧ C.FiniteIndex ∧ C ≤ N := by
  classical
  let P := Equiv.Perm (G ⧸ N)
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let := hS.to_subtype
  have : Finite (G →* P) := Finite.of_injective
    (fun (f : G →* P) (s : S) => f s) (by
      intro f g h
      exact MonoidHom.eq_of_eqOn_dense hgen fun x hx => congrFun h ⟨x, hx⟩)
  let C : Subgroup G := ⨅ f : G →* P, f.ker
  refine ⟨C, Subgroup.characteristic_iff_le_comap.mpr ?_,
    Subgroup.finiteIndex_iInf (fun f => inferInstanceAs f.ker.FiniteIndex), ?_⟩
  · intro e x hx
    exact Subgroup.mem_iInf.mpr fun f => (Subgroup.mem_iInf.mp hx (f.comp e.toMonoidHom))
  · exact (iInf_le (fun f : G →* P => f.ker) (MulAction.toPermHom G (G ⧸ N))).trans
      (N.normalCore_eq_ker ▸ N.normalCore_le)

/-- Restricting a split extension to a characteristic subgroup of finite index in
the kernel preserves the quotient and gives a subgroup of finite index upstairs. -/
theorem restrict_split_extension {B : Type*} [Group B] (f : G →* B)
    (s : B →* G) (hs : ∀ b, f (s b) = b)
    (C : Subgroup f.ker) [C.Characteristic] [C.FiniteIndex] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Function.Surjective (f.comp H.subtype) ∧
      Nonempty ((f.comp H.subtype).ker ≃* C) := by
  let D := C.map f.ker.subtype
  have hD : D ≤ f.ker := by rintro _ ⟨a, _, rfl⟩; exact a.2
  let H := D ⊔ s.range
  have hd : D ≤ H := le_sup_left
  have hsH (b : B) : s b ∈ H := (show s.range ≤ H from le_sup_right) ⟨b, rfl⟩
  have hDH : (f.comp H.subtype).ker = D.subgroupOf H := by
    ext x
    change f (x : G) = 1 ↔ (x : G) ∈ D
    refine ⟨fun hx => ?_, fun hx => hD hx⟩
    obtain ⟨y, hy, _, ⟨b, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp x.2
    have hy' : f y = 1 := hD hy
    have hb : b = 1 := by simpa [← he, hy', hs] using hx
    simpa [← he, hb] using hy
  refine ⟨H, @Subgroup.finiteIndex_of_finite_quotient G _ H (by
    apply Finite.of_surjective (fun q : f.ker ⧸ C => (QuotientGroup.mk (q.out : G) : G ⧸ H))
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      let k : f.ker := ⟨x * (s (f x))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩
      refine ⟨QuotientGroup.mk k, QuotientGroup.eq.mpr ?_⟩
      let r : f.ker := (QuotientGroup.mk k : f.ker ⧸ C).out
      have hr : r⁻¹ * k ∈ C := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      have hm := H.mul_mem (hd (show ((r : G)⁻¹ * k) ∈ D from ⟨_, hr, rfl⟩)) (hsH (f x))
      simpa [k, mul_assoc] using hm), fun b => ⟨⟨s b, hsH b⟩, hs b⟩, ?_⟩
  rw [hDH]
  exact ⟨(Subgroup.subgroupOfEquivOfLe hd).trans
    (C.equivMapOfInjective f.ker.subtype f.ker.subtype_injective).symm⟩

/-- The cyclic extension step only needs the case of an actually nilpotent kernel. -/
theorem extension_of_nilpotent_kernel_case
    (step : ∀ (A : Type u) [Group A] [Group.FG A], HasPolynomialGrowth A →
      ∀ f : A →* Multiplicative ℤ, Function.Surjective f →
        Group.IsNilpotent f.ker → Group.IsVirtuallyNilpotent A)
    [Group.FG G] (hg : HasPolynomialGrowth G) (f : G →* Multiplicative ℤ)
    (hf : Function.Surjective f) (hv : Group.IsVirtuallyNilpotent f.ker) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨d, hd⟩ := exists_growth_degree hg
  have := kernel_fg hd f hf
  obtain ⟨N, hn, hi⟩ := hv
  obtain ⟨C, hc, hci, hCN⟩ := characteristic_refinement N
  have : Group.IsNilpotent C := Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hCN)
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let s := zpowersHom G t
  have hs : f.comp s = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [s] using ht
  obtain ⟨H, hI, hsur, ⟨e⟩⟩ := restrict_split_extension f s (DFunLike.congr_fun hs) C
  exact virtually_nilpotent_over_finite_index H
    (step H (polynomial_of_degree (subgroup_degree H hd)) _ hsur
      (Group.nilpotent_of_mulEquiv e.symm))


private theorem no_binary_packing {d : ℕ} (h : GrowthAtMost G d) {S : Set G} (hS : S.Finite)
    {k : ℕ} (hk : 0 < k) (pack : ∀ n, 2^n ≤ GrowthFunction S (k*n)) : False := by
  obtain ⟨C, hC, hb⟩ := h S hS
  let D := C * (k : ℝ)^d
  have hD : 0 < D := by dsimp [D]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ) < 2 by norm_num)
  obtain ⟨n, hn, hn'⟩ := ((hlim.eventually (gt_mem_nhds (inv_pos.mpr hD))).and
    (Filter.eventually_gt_atTop 0)).exists
  have hh := (show (2:ℝ)^n ≤ GrowthFunction S (k*n) by exact_mod_cast pack n).trans
    (hb _ (Nat.mul_pos hk hn'))
  change (n:ℝ)^d / 2^n < D⁻¹ at hn
  have hlt := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hn
  have hg : D * (n:ℝ)^d < (2:ℝ)^n := by
    simpa [← mul_assoc, ne_of_gt hD] using mul_lt_mul_of_pos_left hlt hD
  exact (not_lt_of_ge hh) (by simpa [D, mul_pow, mul_assoc] using hg)

/-- An additive character of a subgroup cannot be expanded by a factor of at least
two by conjugation in a polynomial-growth group. -/
theorem norm_lt_two_of_conjugation {d : ℕ} (h : GrowthAtMost G d)
    (K : Subgroup G) (t : G) (α : K →* K) (ha : ∀ x : K, (α x : G) = t*x*t⁻¹)
    (χ : K →* Multiplicative ℂ) (μ : ℂ)
    (he : ∀ x, (χ (α x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ‖μ‖ < 2 := by
  classical
  by_contra! hμ
  let v := (χ g).toAdd
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hg
  let digit (b : Bool) : K := if b then g else 1
  let a (b : Bool) := (χ (digit b)).toAdd
  have had (b c : Bool) : ‖a b - a c‖ ≤ ‖v‖ := by
    cases b <;> cases c <;> simp [a, digit, v]
  let S : Set G := {t, (g : G)}
  have hS : S.Finite := (Set.finite_singleton _).insert _
  let next (b : Bool) (x : K) := digit b * α x
  have eval (b : Bool) (x : K) : (χ (next b x)).toAdd = a b + μ * (χ x).toAdd := by
    simp [next, a, he]
  have bound (b : Bool) (n : ℕ) (x : K) (hx : (x : G) ∈ CayleyBall S n) :
      (next b x : G) ∈ CayleyBall S (n+3) := by
    have ht := mem_cayleyBall_one_of_mem (show t ∈ S from Set.mem_insert ..)
    have hd : (digit b : G) ∈ CayleyBall S 1 := by
      cases b
      · exact one_mem_cayleyBall ..
      · exact mem_cayleyBall_one_of_mem (by simp [digit, S])
    simpa [next, ha, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      cayleyBall_mul S hd (cayleyBall_mul S (cayleyBall_mul S ht hx) (cayleyBall_inv S ht))
  have pack (n : ℕ) : ∃ w : (Fin n → Bool) → K,
      (∀ i, (w i : G) ∈ CayleyBall S (3*n)) ∧
      ∀ i j, i ≠ j → ‖v‖ ≤ ‖(χ (w i)).toAdd - (χ (w j)).toAdd‖ := by
    induction n with
    | zero =>
      exact ⟨fun _ => 1, fun _ => one_mem_cayleyBall ..,
        fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    | succ n ih =>
      obtain ⟨w, hball, hsep⟩ := ih
      refine ⟨fun i => next (i 0) (w (Fin.tail i)), fun i => ?_, fun i j hij => ?_⟩
      · simpa [Nat.mul_succ] using bound (i 0) _ _ (hball (Fin.tail i))
      simp only [eval]
      by_cases ht : Fin.tail i = Fin.tail j
      · have h0 : i 0 ≠ j 0 := by
          intro hh
          exact hij (funext fun k => Fin.cases hh (congrFun ht) k)
        rw [ht, add_sub_add_right_eq_sub]
        cases hi : i 0 <;> cases hj : j 0 <;> simp_all [a, digit, v]
      · let z := (χ (w (Fin.tail i))).toAdd
        let z' := (χ (w (Fin.tail j))).toAdd
        have hh : ‖v‖ ≤ ‖z-z'‖ := hsep _ _ ht
        have hm : 2 * ‖v‖ ≤ ‖μ * (z-z')‖ := by rw [norm_mul]; gcongr
        have hr : μ * (z-z') = ((a (i 0) + μ*z) - (a (j 0) + μ*z')) -
            (a (i 0) - a (j 0)) := by ring
        rw [hr] at hm
        change ‖v‖ ≤ ‖(a (i 0) + μ*z) - (a (j 0) + μ*z')‖
        have hh' := norm_sub_le ((a (i 0) + μ*z) - (a (j 0) + μ*z')) (a (i 0) - a (j 0))
        linarith [had (i 0) (j 0)]
  apply no_binary_packing h hS (k := 3) (by decide)
  intro n
  obtain ⟨w, hb, hsep⟩ := pack n
  let p (i : Fin n → Bool) : G := w i
  have hp : Function.Injective p := by
    intro i j heq
    by_contra hne
    have hw : w i = w j := Subtype.ext heq
    simpa [hw, hv.not_ge] using hsep i j hne
  have hc := Set.ncard_le_ncard (show Set.range p ⊆ CayleyBall S (3*n) by
    rintro _ ⟨i,rfl⟩; exact hb i) (cayleyBall_finite hS _)
  simpa [Set.ncard_range_of_injective hp, GrowthFunction, Nat.card_fun] using hc

/-- Passing to powers rules out every eigencharacter with expanding eigenvalue. -/
theorem norm_le_one_of_conjugation {d : ℕ} (h : GrowthAtMost G d)
    (K : Subgroup G) [K.Normal] (t : G) (χ : K →* Multiplicative ℂ) (μ : ℂ)
    (he : ∀ x, (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ‖μ‖ ≤ 1 := by
  by_contra! hμ
  obtain ⟨k, _, hk⟩ := exists_nat_pow_near (by norm_num : (1:ℝ) ≤ 2) hμ
  have hpow (n : ℕ) (x : K) : (χ (MulAut.conjNormal (t^n) x)).toAdd = μ^n * (χ x).toAdd := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, he, ih, pow_succ', mul_assoc]
  have hb := norm_lt_two_of_conjugation h K (t^(k+1)) (MulAut.conjNormal _).toMonoidHom
    (MulAut.conjNormal_apply _) χ _ (hpow _) g hg
  rw [norm_pow] at hb
  exact (not_lt_of_ge hk.le) hb

/-- For a number-field valued additive character with nonzero image, the conjugation
eigenvalue is a root of unity. Its additive image supplies the integral lattice. -/
theorem pow_eq_one_of_conjugation {d : ℕ} (h : GrowthAtMost G d)
    (K : Subgroup G) [K.Normal] [Group.FG K] (t : G)
    {F : Type*} [Field F] [NumberField F] (χ : K →* Multiplicative F) (μ : F)
    (he : ∀ x, (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ∃ n : ℕ, ∃ _ : 0 < n, μ^n = 1 := by
  let L : Submodule ℤ F := χ.toAdditiveLeft.range.toIntSubmodule
  have hfg := AddGroup.fg_of_surjective χ.toAdditiveLeft.rangeRestrict_surjective
  have hL : L.FG := by
    apply (Submodule.fg_iff_addSubgroup_fg L).mpr
    exact (AddGroup.fg_iff_addSubgroup_fg _).mp hfg
  have hn : L ≠ ⊥ := by
    intro hh
    have hm : (χ g).toAdd ∈ L := ⟨g,rfl⟩
    rw [hh] at hm
    exact hg hm
  have hint : IsIntegral ℤ μ := isIntegral_of_smul_mem_submodule L hn hL μ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨MulAut.conjNormal t x, he x⟩)
  refine NumberField.Embeddings.pow_eq_one_of_norm_le_one F ℂ ?_ hint ?_
  · intro hz
    have hh := he ((MulAut.conjNormal t).symm g)
    exact hg (by simpa [hz] using hh)
  · intro φ
    let ψ := φ.toAddMonoidHom.toMultiplicative.comp χ
    apply norm_le_one_of_conjugation h K t ψ _ ?_ g
    · exact fun hz => hg ((map_eq_zero φ).mp hz)
    · intro x
      change φ ((χ (MulAut.conjNormal t x)).toAdd) = φ μ * φ (χ x).toAdd
      rw [he, map_mul]

variable {B : Type*} [Group B]

/-- If conjugation has finite image on the kernel of a map to a nilpotent group,
its centralizer is a finite-index nilpotent subgroup. -/
theorem virtually_nilpotent_of_finite_conjugation [Group.IsNilpotent B] (f : G →* B)
    [Finite (MulAut.conjNormal (H := f.ker)).range] : Group.IsVirtuallyNilpotent G := by
  let H := (MulAut.conjNormal (H := f.ker)).ker
  refine ⟨H, Subgroup.isNilpotent_of_ker_le_center (f.comp H.subtype) ?_, inferInstance⟩
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hy : MulAut.conjNormal (H := f.ker) (y : G) = 1 := y.property
  have he := DFunLike.congr_fun hy (⟨x, hx⟩ : f.ker)
  apply Subtype.ext
  apply mul_inv_eq_iff_eq_mul.mp
  exact congrArg Subtype.val he


private theorem nilpotent_of_injective {A B : Type*} [Group A] [Group B] [Group.IsNilpotent B]
    (f : A →* B) (hf : Function.Injective f) : Group.IsNilpotent A :=
  Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm

/-- Virtual nilpotence lifts through a central kernel. -/
theorem virtually_nilpotent_of_central_kernel (f : G →* B) (hf : Function.Surjective f)
    (hc : f.ker ≤ Subgroup.center G) (hv : Group.IsVirtuallyNilpotent B) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hn, hi⟩ := hv
  let H := N.comap f
  refine ⟨H, Subgroup.isNilpotent_of_ker_le_center (f.subgroupComap N) ?_, ⟨?_⟩⟩
  · intro x hx
    have hfx : f (x : G) = 1 := congrArg Subtype.val hx
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp (hc hfx) y)
  · rw [show H = N.comap f from rfl, N.index_comap_of_surjective hf]
    exact hi.index_ne_zero

/-- In a nilpotent-by-integer group, it suffices to find an infinite-order kernel
element central in a finite-index subgroup. Killing it lowers the growth exponent. -/
theorem extension_of_virtual_central_element
    (centralStep : ∀ (A : Type u) [Group A] [Group.FG A], HasPolynomialGrowth A →
      ∀ f : A →* Multiplicative ℤ, Group.IsNilpotent f.ker → Infinite f.ker →
        ∃ H : Subgroup A, H.FiniteIndex ∧ ∃ z : H, z ∈ Subgroup.center H ∧
          f z = 1 ∧ ¬ IsOfFinOrder z)
    [Group.FG G] (hg : HasPolynomialGrowth G) (f : G →* Multiplicative ℤ)
    (hf : Function.Surjective f) (hv : Group.IsVirtuallyNilpotent f.ker) :
    Group.IsVirtuallyNilpotent G := by
  apply extension_of_nilpotent_kernel_case _ hg f hf hv
  suffices aux : ∀ d (A : Type u) [Group A] [Group.FG A], GrowthAtMost A d →
      ∀ f : A →* Multiplicative ℤ, Group.IsNilpotent f.ker → Group.IsVirtuallyNilpotent A by
    intro A _ _ ha p _ hp
    obtain ⟨d, hd⟩ := exists_growth_degree ha
    exact aux d A hd p hp
  intro d
  induction d with
  | zero =>
    intro A _ _ hd _ _
    have := finite_of_degree_zero hd
    exact finite_case.2
  | succ d ih =>
    intro A _ _ hd p hp
    cases finite_or_infinite p.ker with
    | inl hfin => exact virtually_nilpotent_of_finite_conjugation p
    | inr hinf =>
      obtain ⟨H, hH, z, hz, hpz, hi⟩ := centralStep A (polynomial_of_degree hd) p hp hinf
      let Z := Subgroup.zpowers z
      have hZ : Z ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hz
      have : Z.Normal := ⟨fun x hx y => by
        simpa [Subgroup.mem_center_iff.mp (hZ hx) y, mul_assoc] using hx⟩
      let π := QuotientGroup.mk' Z
      let pH := p.comp H.subtype
      let p' := QuotientGroup.lift Z pH (Subgroup.zpowers_le.mpr hpz)
      have hπ := QuotientGroup.mk'_surjective Z
      have hd' := quotient_degree_drop π hπ z ((QuotientGroup.eq_one_iff z).mpr
        (Subgroup.mem_zpowers z)) hi (subgroup_degree H hd)
      let incl : pH.ker →* p.ker := (H.subtype.comp pH.ker.subtype).codRestrict p.ker
        (fun x => x.2)
      have : Group.IsNilpotent pH.ker := nilpotent_of_injective incl
        (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun a : p.ker => a.val) he)))
      have : Group.IsNilpotent (p'.ker.comap π) := by
        rwa [show p'.ker.comap π = pH.ker by ext; rfl]
      have hker : Group.IsNilpotent p'.ker := Group.nilpotent_of_surjective
        (π.subgroupComap p'.ker) (π.subgroupComap_surjective_of_surjective p'.ker hπ)
      exact virtually_nilpotent_over_finite_index H (virtually_nilpotent_of_central_kernel π hπ
        (by simpa [π] using hZ) (ih (H ⧸ Z) hd' p' hker))

/-- In an infinite solvable group the derived series cannot consist entirely of
finite-index subgroups. At the first infinite index the abelian quotient is infinite. -/
theorem virtual_integer_quotient_of_solvable [Group.FG G] [Infinite G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  by_contra hnone
  have hidx (n : ℕ) : (derivedSeries G n).FiniteIndex := by
    induction n with
    | zero => rw [derivedSeries_zero]; infer_instance
    | succ n ih =>
      let H := derivedSeries G n
      let p : H →* Abelianization H := Abelianization.of
      have : Finite p.range := by
        by_contra! hi
        exact hnone ⟨H, ih, integer_quotient_of_abelian_image p hi⟩
      have hc : (commutator H).FiniteIndex := by
        rw [← Abelianization.ker_of H]
        exact Subgroup.finiteIndex_ker p
      refine ⟨?_⟩
      rw [derivedSeries_succ, ← Subgroup.map_subtype_commutator, Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero hc.index_ne_zero ih.index_ne_zero
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have hbot := hn ▸ hidx n
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
    ⟨inferInstance, hbot⟩
  exact not_finite G

theorem virtual_integer_quotient_of_virtually_solvable [Group.FG G] [Infinite G]
    (V : Subgroup G) [V.FiniteIndex] [Group.IsSolvable V] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  have : Infinite V := by
    by_contra! hfin
    have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex V).mpr ⟨hfin, inferInstance⟩
    exact not_finite G
  obtain ⟨H, hi, p, hp⟩ := virtual_integer_quotient_of_solvable (G := V)
  let e := H.equivMapOfInjective V.subtype V.subtype_injective
  refine ⟨H.map V.subtype, ⟨?_⟩, p.comp e.symm.toMonoidHom, hp.comp e.symm.surjective⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero hi.index_ne_zero V.index_ne_zero_of_finite


private theorem central_power [Group.FG G] (x : G)
    (hx : QuotientGroup.mk' (Subgroup.center G) x ∈ Subgroup.center (G ⧸ Subgroup.center G))
    (tors : ∀ a ∈ Subgroup.center G, IsOfFinOrder a) :
    ∃ n : ℕ, 0 < n ∧ x^n ∈ Subgroup.center G := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have each (s : G) : ∃ n : ℕ, 0 < n ∧ Commute s (x^n) := by
    let a := s*x*s⁻¹*x⁻¹
    have ha : a ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (s*x*s⁻¹*x⁻¹) = 1
      have hh : π s * π x = π x * π s := Subgroup.mem_center_iff.mp hx _
      simp only [map_mul, map_inv, hh]
      group
    obtain ⟨n, hn, he⟩ := (tors a ha).exists_pow_eq_one
    refine ⟨n, hn, mul_inv_eq_iff_eq_mul.mp ?_⟩
    have hc : Commute a x := (Subgroup.mem_center_iff.mp ha x).symm
    rw [← conj_pow, show s*x*s⁻¹ = a*x by simp [a, mul_assoc], hc.mul_pow, he, one_mul]
  have common (S : Set G) (hs : S.Finite) : ∃ n : ℕ, 0 < n ∧ ∀ s ∈ S, Commute s (x^n) := by
    induction S, hs using Set.Finite.induction_on with
    | empty => exact ⟨1, by decide, by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨n, hn, hh⟩ := ih
      obtain ⟨m, hm, ha⟩ := each a
      refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
      rintro s (rfl | hs)
      · rw [pow_mul]; exact ha.pow_right _
      · rw [Nat.mul_comm, pow_mul]; exact (hh _ hs).pow_right _
  obtain ⟨S, hgen, hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨n, hn, hall⟩ := common S hs
  have htop : ⊤ ≤ Subgroup.centralizer ({x^n} : Set G) := by
    rw [← hgen, Subgroup.closure_le]
    intro s hs
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hall s hs).eq
  refine ⟨n, hn, Subgroup.mem_center_iff.mpr fun s => ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp (htop (Subgroup.mem_top s))

/-- An infinite finitely generated nilpotent group has an infinite-order central element. -/
theorem exists_infinite_order_center [Group.FG G] [Infinite G] [Group.IsNilpotent G] :
    ∃ x ∈ Subgroup.center G, ¬ IsOfFinOrder x := by
  suffices aux : ∀ c (A : Type u) [Group A] [Group.FG A] [Infinite A] [Group.IsNilpotent A],
      Group.nilpotencyClass A ≤ c → ∃ x ∈ Subgroup.center A, ¬ IsOfFinOrder x by
    exact aux _ G le_rfl
  intro c
  induction c with
  | zero =>
    intro A _ _ _ _ hc
    have := Group.nilpotencyClass_zero_iff_subsingleton.mp (Nat.le_zero.mp hc)
    exact (not_finite A).elim
  | succ c ih =>
    intro A _ _ _ _ hc
    by_contra! hall
    let Z := Subgroup.center A
    cases finite_or_infinite (A ⧸ Z) with
    | inl hf =>
      have hZ : Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      let : CommGroup Z := { Z.toGroup with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }
      have : Finite Z := CommGroup.finite_of_fg_isMulTorsion Z fun x => by
        obtain ⟨n, hn, he⟩ := (hall x x.2).exists_pow_eq_one
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩
      have : Finite A := (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨this, hZ⟩
      exact not_finite A
    | inr hi =>
      have hclass : Group.nilpotencyClass (A ⧸ Z) ≤ c := by
        rw [Group.nilpotencyClass_quotient_center]
        omega
      obtain ⟨y, hy, hinf⟩ := ih (A ⧸ Z) hclass
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨n, hn, hpow⟩ := central_power x hy hall
      obtain ⟨m, hm, he⟩ := ((hall _ hpow).of_pow hn.ne').exists_pow_eq_one
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩)

open Matrix in
/-- A nonzero free abelian quotient on which conjugation acts by an integer matrix
has a nonzero integral vector fixed by a positive power of that matrix. -/
theorem periodic_lattice_vector {d : ℕ} (h : GrowthAtMost G d)
    (K : Subgroup G) [K.Normal] [Group.FG K] (t : G)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (q : K →* Multiplicative (ι → ℤ)) (hq : Function.Surjective q)
    (ha : ∀ x, (q (MulAut.conjNormal t x)).toAdd = M *ᵥ (q x).toAdd) :
    ∃ m : ℕ, 0 < m ∧ ∃ v : ι → ℤ, v ≠ 0 ∧ M^m *ᵥ v = v := by
  classical
  let p := M.charpoly.map (algebraMap ℤ ℚ)
  let F := p.SplittingField
  have : NumberField F := NumberField.of_module_finite ℚ F
  let f := Int.castRingHom F
  let A := M.map f
  have hchar : A.charpoly = p.map (algebraMap ℚ F) := by
    change (M.map f).charpoly = (M.charpoly.map (algebraMap ℤ ℚ)).map (algebraMap ℚ F)
    rw [charpoly_map, Polynomial.map_map]
    exact congrArg (fun φ : ℤ →+* F => M.charpoly.map φ) (Subsingleton.elim _ _)
  have hs : A.charpoly.Splits := hchar ▸ Polynomial.SplittingField.splits p
  obtain ⟨μ, hμ⟩ := hs.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by
    rw [charpoly_natDegree_eq_dim]
    exact Fintype.card_ne_zero))
  rw [eval_charpoly] at hμ
  obtain ⟨w, hw, he⟩ := exists_vecMul_eq_zero_iff.mpr hμ
  have hwμ : w ᵥ* A = μ • w := by
    rw [vecMul_sub, sub_eq_zero] at he
    rw [← he]
    ext i
    simp [Matrix.scalar, Matrix.vecMul_diagonal, mul_comm]
  let χ : K →* Multiplicative F := {
    toFun := fun x => .ofAdd (w ⬝ᵥ (f ∘ (q x).toAdd))
    map_one' := by simp [dotProduct]
    map_mul' := by
      intro x y
      change _ = Multiplicative.ofAdd (_ + _)
      congr 1
      simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  have hχ (x : K) : (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd := by
    change w ⬝ᵥ (f ∘ (q _).toAdd) = μ * (w ⬝ᵥ (f ∘ (q x).toAdd))
    rw [ha, show f ∘ (M *ᵥ (q x).toAdd) = A *ᵥ (f ∘ (q x).toAdd) from
      funext (f.map_mulVec M _), dotProduct_mulVec, hwμ, smul_dotProduct, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw
  obtain ⟨g, hg⟩ := hq (.ofAdd (Pi.single i 1))
  have hnon : (χ g).toAdd ≠ 0 := by
    change w ⬝ᵥ (f ∘ (q g).toAdd) ≠ 0
    rw [hg]
    change w ⬝ᵥ (f ∘ Pi.single i (1:ℤ)) ≠ 0
    rw [show f ∘ (Pi.single i (1:ℤ)) = Pi.single i 1 by
      ext j
      by_cases hji : j = i <;> simp [hji, Function.comp_apply]]
    simpa using hi
  obtain ⟨m, hm, hroot⟩ := pow_eq_one_of_conjugation h K t χ μ hχ g hnon
  have hp (n : ℕ) : w ᵥ* A^n = μ^n • w := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hwμ, smul_smul, pow_succ]
  have hdet : (A^m - 1).det = 0 := exists_vecMul_eq_zero_iff.mp ⟨w, hw, by
    rw [vecMul_sub, hp, hroot, one_smul, vecMul_one, sub_self]⟩
  have hz : (M^m - 1).det = 0 := by
    apply (Int.cast_injective (α := F))
    change f _ = f 0
    simpa only [RingHom.map_det, map_sub, map_pow, map_one, map_zero,
      RingHom.mapMatrix_apply] using! hdet
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  exact ⟨m, hm, v, hv, by simpa [sub_mulVec, sub_eq_zero] using he⟩

open Matrix in
/-- Conjugation has a periodic element of infinite order in every infinite finitely
generated abelian normal subgroup of a group of polynomial growth. -/
theorem periodic_element_of_abelian {d : ℕ} (h : GrowthAtMost G d)
    (K : Subgroup G) [K.Normal] [Group.FG K] [Infinite K] [IsMulCommutative K] (t : G) :
    ∃ x : K, ¬ IsOfFinOrder x ∧ ∃ m : ℕ, 0 < m ∧ MulAut.conjNormal (t^m) x = x := by
  classical
  let : CommGroup K := { K.toGroup with mul_comm := fun a b => mul_comm' a b }
  obtain ⟨ι, J, _, _, p, hp, k, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod K
  let T := (i : ι) → Multiplicative (ZMod (p i ^ k i))
  let (i : ι) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Nonempty J := by
    by_contra! hj
    have : Finite K := Finite.of_injective e e.injective
    exact not_finite K
  let Λ := Multiplicative (J → ℤ)
  let E : K ≃* Λ × T := e.trans ((MulEquiv.funMultiplicative J ℤ).symm.prodCongr (MulEquiv.refl T))
  let q := (MonoidHom.fst Λ T).comp E.toMonoidHom
  let s := E.symm.toMonoidHom.comp (MonoidHom.inl Λ T)
  have hqs (v : Λ) : q (s v) = v := by simp [q, s]
  let α := MulAut.conjNormal (H := K) t
  let D := Nat.card T
  have hD : D ≠ 0 := Nat.card_pos.ne'
  have same {x y : K} (he : q x = q y) : x^D = y^D := by
    apply E.injective
    rw [map_pow, map_pow]
    apply Prod.ext
    · exact congrArg (·^D) he
    · exact pow_card_eq_one'.trans pow_card_eq_one'.symm
  let β := (q.comp α.toMonoidHom).comp s
  let L : (J → ℤ) →ₗ[ℤ] (J → ℤ) := (AddMonoidHom.toMultiplicative.symm β).toIntLinearMap
  let M := LinearMap.toMatrix' L
  have hα (x : K) : (q (α x)).toAdd = M *ᵥ (q x).toAdd := by
    rw [LinearMap.toMatrix'_mulVec]
    change q (α x) = q (α (s (q x)))
    apply pow_left_injective hD
    simpa only [map_pow] using congrArg (fun y => q (α y)) (same (hqs (q x)).symm)
  obtain ⟨m, hm, v, hv, hfix⟩ := periodic_lattice_vector h K t M q
    (fun v => ⟨s v, hqs v⟩) hα
  let x := s (.ofAdd v)
  have hx : q x ≠ 1 := by rw [hqs]; exact hv
  have hp' (n : ℕ) (y : K) : (q (MulAut.conjNormal (t^n) y)).toAdd = M^n *ᵥ (q y).toAdd := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' t, map_mul, MulAut.mul_apply, hα, ih, pow_succ', ← mulVec_mulVec]
  have hqx : q (MulAut.conjNormal (t^m) x) = q x := by
    apply Multiplicative.toAdd.injective
    rw [hp', show q x = .ofAdd v from hqs _]
    exact hfix
  refine ⟨x^D, ?_, m, hm, by rw [map_pow, same hqx]⟩
  intro hfin
  obtain ⟨n, hn, he⟩ := (hfin.of_pow hD).exists_pow_eq_one
  exact hx ((pow_eq_one_iff_left hn.ne').mp (by simpa only [map_pow, map_one] using congrArg q he))

private theorem finite_index_center_of_period (f : G →* Multiplicative ℤ) (hf : Function.Surjective f)
    (t : G) (ht : f t = Multiplicative.ofAdd 1) (z : f.ker)
    (hz : z ∈ Subgroup.center f.ker) (hi : ¬ IsOfFinOrder (z : G))
    (m : ℕ) (hm : 0 < m) (hcomm : Commute (t^m) (z : G)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ y : H, y ∈ Subgroup.center H ∧
      f y = 1 ∧ ¬ IsOfFinOrder y := by
  let P := (powMonoidHom (α := Multiplicative ℤ) m).range
  have hP : P.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hm.ne'
  let H := P.comap f
  let s := zpowersHom G (t^m)
  have hs : f.comp s = powMonoidHom m := by
    apply (zpowersHom _).symm.injective
    simp [s, ht]
  have hzH : (z : G) ∈ H := by
    change f z.val ∈ P
    rw [show f z.val = 1 from z.2]
    exact P.one_mem
  refine ⟨H, ⟨by rw [show H = P.comap f from rfl, P.index_comap_of_surjective hf]; exact hP.index_ne_zero⟩,
    ⟨z, hzH⟩, Subgroup.mem_center_iff.mpr ?_, z.2, fun hy => hi (by
      obtain ⟨n, hn, he⟩ := hy.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val he⟩)⟩
  intro a
  obtain ⟨b, hb⟩ := a.2
  have ha : (a : G)*(s b)⁻¹ ∈ f.ker := by
    change f (_ * _) = 1
    rw [map_mul, map_inv, show f (s b) = f a.val from (DFunLike.congr_fun hs b).trans hb]
    simp
  have hc : Commute ((a : G)*(s b)⁻¹) (z : G) := congrArg Subtype.val
    (Subgroup.mem_center_iff.mp hz ⟨_, ha⟩)
  have hb' : Commute (s b) (z : G) := hcomm.zpow_left b.toAdd
  exact Subtype.ext (by simpa [mul_assoc] using (hc.mul_left hb').eq)

private theorem central_element_surjective [Group.FG G] {d : ℕ} (h : GrowthAtMost G d)
    (f : G →* Multiplicative ℤ) (hf : Function.Surjective f)
    [Group.IsNilpotent f.ker] [Infinite f.ker] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ y : H, y ∈ Subgroup.center H ∧
      f y = 1 ∧ ¬ IsOfFinOrder y := by
  classical
  have := kernel_fg h f hf
  obtain ⟨a, ha, hinf⟩ := exists_infinite_order_center (G := f.ker)
  obtain ⟨t, ht⟩ := hf (.ofAdd 1)
  let D := (Subgroup.center f.ker).map f.ker.subtype
  let S : Set G := {t, (a : G)}
  let U := Subgroup.closure S
  have hS : S.Finite := (Set.finite_singleton _).insert _
  let := hS.to_subtype
  have htU : t ∈ U := Subgroup.subset_closure (Set.mem_insert ..)
  have haU : (a:G) ∈ U := Subgroup.subset_closure (by simp [S])
  let u : U := ⟨t, htU⟩
  let p := f.comp U.subtype
  let s := zpowersHom G t
  have hs : f.comp s = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [s] using ht
  have hsec : p.comp (zpowersHom U u) = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [p,u] using ht
  have hsur : Function.Surjective p := fun b => ⟨_, DFunLike.congr_fun hsec b⟩
  have hu : U ≤ D ⊔ s.range := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | hx)
    · exact (show s.range ≤ D ⊔ s.range from le_sup_right)
        ⟨.ofAdd 1, by simp [s]⟩
    · obtain rfl : x = a.val := hx
      exact (show D ≤ D ⊔ s.range from le_sup_left) ⟨a,ha,rfl⟩
  let inc : p.ker →* f.ker := (U.subtype.comp p.ker.subtype).codRestrict _ fun x => x.2
  have central (x : p.ker) : inc x ∈ Subgroup.center f.ker := by
    obtain ⟨y, ⟨b, hb, rfl⟩, _, ⟨v,rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp (hu x.val.2)
    have h1 : v = 1 := by
      have hh := congrArg f he
      simpa [show f b.val = 1 from b.2, show f (s v) = v from DFunLike.congr_fun hs v,
        show f (x.val : G) = 1 from x.2] using hh
    subst v
    have hh : b = inc x := Subtype.ext (by
      change (b:G) = (x.val:G)
      simpa using he)
    exact hh ▸ hb
  have inj : Function.Injective inc := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun a : f.ker => a.val) he))
  have : IsMulCommutative p.ker := ⟨⟨fun x y => inj (by
    rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp (central y) _)⟩⟩
  let a' : p.ker := ⟨⟨a,haU⟩, a.2⟩
  have : Infinite p.ker := by
    by_contra! hfin
    have hfina := isOfFinOrder_of_finite a'
    exact hinf (by
      obtain ⟨n, hn, he⟩ := hfina.exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      change inc a'^n = 1
      rw [← map_pow, he, map_one])
  have hd := subgroup_degree U h
  have := kernel_fg hd p hsur
  obtain ⟨x, hxi, m, hm, hfix⟩ := periodic_element_of_abelian hd p.ker u
  have hcomm : Commute (t^m) ((inc x : f.ker) : G) := mul_inv_eq_iff_eq_mul.mp
    (congrArg (fun y : p.ker => (y.val : G)) hfix)
  have hxi' : ¬ IsOfFinOrder ((inc x : f.ker) : G) :=
    fun hi => hxi ((f.ker.subtype_injective.comp inj).isOfFinOrder_iff.mp
      (show IsOfFinOrder ((f.ker.subtype.comp inc) x) from hi))
  exact finite_index_center_of_period f hf t ht _ (central x) hxi' m hm hcomm

/-- A polynomial-growth extension of a virtually nilpotent group by the integers
is virtually nilpotent. -/
theorem cyclic_extension [Group.FG G] (hg : HasPolynomialGrowth G)
    (f : G →* Multiplicative ℤ) (hf : Function.Surjective f) (hv : Group.IsVirtuallyNilpotent f.ker) :
    Group.IsVirtuallyNilpotent G := by
  apply extension_of_virtual_central_element _ hg f hf hv
  intro A _ _ hA p hnil hinf
  cases finite_or_infinite p.range with
  | inl hfin =>
    obtain ⟨x,hx,hi⟩ := exists_infinite_order_center (G := p.ker)
    exact ⟨p.ker, inferInstance, x, hx, x.2, hi⟩
  | inr hi =>
    let e := (intCyclicMulEquiv (G := p.range)).symm
    let q := e.toMonoidHom.comp p.rangeRestrict
    have hq : Function.Surjective q := e.surjective.comp p.rangeRestrict_surjective
    have hk : q.ker = p.ker := by ext; simp [q, MonoidHom.mem_ker]
    have : Group.IsNilpotent q.ker := hk ▸ hnil
    have : Infinite q.ker := hk ▸ hinf
    obtain ⟨d, hd⟩ := exists_growth_degree hA
    obtain ⟨H,hI,z,hz,hqz,hinf'⟩ := central_element_surjective hd q hq
    exact ⟨H, hI, z, hz, (show (z:A) ∈ p.ker from hk ▸ (show (z:A) ∈ q.ker from hqz)), hinf'⟩



theorem solution_of_representation_and_linear_quotient
    (representation : ∀ (A : Type u) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∃ (n : ℕ) (ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℝ),
        Infinite ρ.range)
    (linearQuotient : ∀ (n : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)),
      Group.FG L → Infinite L → HasPolynomialGrowth L →
      Finite ((Matrix.GeneralLinearGroup.det).comp L.subtype).range → ∃ (H : Subgroup L),
        H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f) :
    type_of% @GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.{u} :=
  solution_of_representation_and_extensions representation linearQuotient
    (fun _ _ _ hg f hf hv => cyclic_extension hg f hf hv)


theorem cayley_caccioppoli (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (f : G → ℝ)
    (harm : ∀ x, ∑ s ∈ S, f (s*x) = S.card * f x) (R : ℕ) :
    (R : ℝ)^2 * (∑ x ∈ ballFinset S R, ∑ s ∈ S, (f (s*x) - f x)^2) ≤
      S.card * ∑ x ∈ ballFinset S (2*R+1), (f x)^2 := by
  classical
  let len (x : G) := Nat.find (exists_cayleyBall_mem_of_closure_eq_top hgen x)
  have length_le (x : G) (n : ℕ) : len x ≤ n ↔ x ∈ CayleyBall (S : Set G) n :=
    ⟨fun h => cayleyBall_monotone _ h (Nat.find_spec (exists_cayleyBall_mem_of_closure_eq_top hgen x)),
      fun h => Nat.find_min' (exists_cayleyBall_mem_of_closure_eq_top hgen x) h⟩
  have shift (x s : G) (hs : s ∈ S) : len (s*x) ≤ len x + 1 := by
    apply (length_le ..).mpr
    simpa [Nat.add_comm] using cayleyBall_mul (S : Set G) (mem_cayleyBall_one_of_mem hs)
      ((length_le x (len x)).mp le_rfl)
  let D := ballFinset S (2*R+1)
  let η (x : G) : ℝ := (min R (2*R+1 - len x) : ℕ)
  let w (x y : G) : ℝ := if y*x⁻¹ ∈ S then 1 else 0
  have sym (x y : G) : w x y = w y x := by
    have e : y*x⁻¹ ∈ S ↔ x*y⁻¹ ∈ S :=
      ⟨fun h => by simpa using hsym _ h,fun h => by simpa using hsym _ h⟩
    simp only [w,e]
  have pos (x y : G) : 0 ≤ w x y := by dsimp [w]; split <;> norm_num
  have row (x : G) (F : G → ℝ) :
      ∑ y ∈ D, w x y * F y = ∑ y ∈ D.filter (fun y => y*x⁻¹ ∈ S), F y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y*x⁻¹ ∈ S <;> simp [w,h]
  have neighbors (x : G) : D.filter (fun y => y*x⁻¹ ∈ S) ⊆ S.image (·*x) := by
    intro y hy
    exact Finset.mem_image.mpr ⟨_,(Finset.mem_filter.mp hy).2,by simp⟩
  have full (x : G) (hx : len x ≤ 2*R) :
      D.filter (fun y => y*x⁻¹ ∈ S) = S.image (·*x) := by
    apply Finset.Subset.antisymm (neighbors x)
    intro y hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨mem_ballFinset.mpr ((length_le ..).mp (by
      have := shift x s hs; omega)),by simpa using hs⟩
  have fullrow (x : G) (hx : len x ≤ 2*R) (F : G → ℝ) :
      ∑ y ∈ D, w x y * F y = ∑ s ∈ S, F (s*x) := by
    rw [row,full x hx,Finset.sum_image (mul_left_injective x).injOn]
  have hh (x : G) (_ : x ∈ D) (hx : η x ≠ 0) :
      ∑ y ∈ D, w x y * (f x - f y) = 0 := by
    have hlen : len x ≤ 2*R := by
      by_contra! bad
      have : 2*R+1-len x = 0 := by omega
      simp [η,this] at hx
    rw [fullrow x hlen (fun y => f x - f y),Finset.sum_sub_distrib,harm]
    simp
  have slope (x : G) (_ : x ∈ D) (y : G) (_ : y ∈ D) (hne : w x y ≠ 0) :
      |η x - η y| ≤ 1 := by
    have hyx : y*x⁻¹ ∈ S := by by_contra h; simp [w,h] at hne
    have ha : len y ≤ len x + 1 := by simpa using shift x _ hyx
    have hb : len x ≤ len y + 1 := by
      simpa using shift y _ (hsym _ hyx)
    apply abs_le.mpr
    constructor
    · have h : min R (2*R+1-len y) ≤ min R (2*R+1-len x) + 1 := by omega
      have hreal : η y ≤ η x + 1 := by dsimp [η]; exact_mod_cast h
      linarith
    · have h : min R (2*R+1-len x) ≤ min R (2*R+1-len y) + 1 := by omega
      have hreal : η x ≤ η y + 1 := by dsimp [η]; exact_mod_cast h
      linarith
  have degree (x : G) (_ : x ∈ D) : ∑ y ∈ D, w x y ≤ S.card := by
    have h := Finset.card_le_card (neighbors x)
    rw [Finset.card_image_of_injective _ (mul_left_injective x)] at h
    simpa using (row x (fun _ => 1)).le.trans (by simpa using (show
      ((D.filter fun y => y*x⁻¹ ∈ S).card : ℝ) ≤ S.card by exact_mod_cast h))
  have cutoff (x : G) (hx : len x ≤ R+1) : η x = R := by
    dsimp [η]
    rw [min_eq_left (by omega)]
  let E (x : G) := ∑ y ∈ D, w x y * (η x*f x - η y*f y)^2
  have hsmall : (R : ℝ)^2 * (∑ x ∈ ballFinset S R, ∑ s ∈ S, (f (s*x)-f x)^2) =
      ∑ x ∈ ballFinset S R, E x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hlen := (length_le ..).mpr (mem_ballFinset.mp hx)
    dsimp [E]
    rw [fullrow x (by omega) (fun y => (η x*f x - η y*f y)^2),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [cutoff x (by omega),cutoff (s*x) ((shift x s hs).trans (by omega))]
    ring
  rw [hsmall]
  have hb := harmonic_cutoff_energy D w sym pos f η hh 1 S.card slope degree
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => mem_ballFinset.mpr
    (cayleyBall_monotone _ (by omega : R ≤ 2*R+1) (mem_ballFinset.mp hx)))
    (fun x _ _ => show 0 ≤ E x from Finset.sum_nonneg fun y _ =>
      mul_nonneg (pos x y) (sq_nonneg _))).trans (by simpa [E] using hb)

/-- On a finite-dimensional space of group functions, the ball quadratic form
is positive definite at every sufficiently large radius. -/
theorem eventually_ball_form_positive (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (V : Submodule ℝ (G → ℝ)) [FiniteDimensional ℝ V] :
    ∃ R : ℕ, ∀ r ≥ R, ∀ f : V, f ≠ 0 → 0 < ∑ x ∈ ballFinset S r, (f.val x)^2 := by
  classical
  let Z (r : ℕ) : Submodule ℝ V := {
    carrier := {f | ∀ x ∈ CayleyBall (S : Set G) r, f.val x = 0}
    zero_mem' := by simp
    add_mem' := by intro f g hf hg x hx; exact add_eq_zero_iff_neg_eq.mpr (by simp [hf x hx,hg x hx])
    smul_mem' := by intro c f hf x hx; change c * f.val x = 0; rw [hf x hx,mul_zero] }
  have anti : Antitone Z := fun _ _ h f hf x hx => hf x (cayleyBall_monotone _ h hx)
  let dim (r : ℕ) := Module.finrank ℝ (Z r)
  have ex : ∃ k, ∃ r, dim r = k := ⟨_,0,rfl⟩
  obtain ⟨R,hR⟩ := Nat.find_spec ex
  have stable (r : ℕ) (hr : R ≤ r) : Z r = Z R := by
    apply Submodule.eq_of_le_of_finrank_le (anti hr)
    change dim R ≤ dim r
    exact hR ▸ Nat.find_min' ex ⟨r,rfl⟩
  refine ⟨R,fun r hr f hn => ?_⟩
  by_contra! hle
  have hz : ∑ x ∈ ballFinset S r, (f.val x)^2 = 0 := le_antisymm hle (by positivity)
  have hf : f ∈ Z r := by
    intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f.val y))).mp hz x
      (mem_ballFinset.mpr hx)
    exact sq_eq_zero_iff.mp this
  apply hn
  apply Subtype.ext
  funext x
  obtain ⟨k,hk⟩ := exists_cayleyBall_mem_of_closure_eq_top hgen x
  have hm : f ∈ Z (max R k) := by rw [stable _ (le_max_left ..), ← stable r hr]; exact hf
  exact hm x (cayleyBall_monotone _ (le_max_right ..) hk)

/-- For k Lipschitz harmonic functions, the determinant of the ball Gram
matrix grows at most polynomially with exponent k(d+2). -/
theorem ball_gram_determinant_growth {d k : ℕ} (hg : GrowthAtMost G d) (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (f : Fin k → lipschitzHarmonic S) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ, 0 < r →
      |(Matrix.of fun i j : Fin k => ∑ x ∈ ballFinset S r, (f i).val x * (f j).val x).det| ≤
        A * (r : ℝ)^((d+2)*k) := by
  classical
  choose L hL using fun i => (f i).2.2
  let b (i : Fin k) := |(f i).val 1| + |L i|
  let B := 1 + ∑ i, b i
  have hb (i : Fin k) : 0 ≤ b i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 < B := by dsimp [B]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb i)]
  have bi (i : Fin k) : b i ≤ B := by
    dsimp [B]
    linarith [Finset.single_le_sum (s := Finset.univ) (fun i _ => hb i) (Finset.mem_univ i)]
  have path (i : Fin k) (l : List G) (hl : ∀ s ∈ l, s ∈ S) :
      |(f i).val l.prod| ≤ |(f i).val 1| + l.length * |L i| := by
    induction l with
    | nil => simp
    | cons s l ih =>
      have he := (hL i s (hl s (by simp)) l.prod).trans (le_abs_self _)
      have ht := ih (fun t hh => hl t (by simp [hh]))
      have htri := abs_add_le ((f i).val (s*l.prod) - (f i).val l.prod) ((f i).val l.prod)
      rw [sub_add_cancel] at htri
      simp only [List.prod_cons,List.length_cons,Nat.cast_add_one]
      linarith
  obtain ⟨C,hC,hvol⟩ := hg (S : Set G) S.finite_toSet
  let N := Fintype.card (Equiv.Perm (Fin k))
  refine ⟨(N : ℝ)*(C*B^2)^k,by dsimp [N]; positivity,fun r hr => ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hf (i : Fin k) (x : G) (hx : x ∈ ballFinset S r) : |(f i).val x| ≤ B*r := by
    obtain ⟨l,hn,hl,rfl⟩ := mem_ballFinset.mp hx
    have hh := path i l (fun s hs => (hl s hs).elim id (fun h => by simpa using hsym _ h))
    have hlen : (l.length : ℝ) ≤ r := by exact_mod_cast hn
    have hi := bi i
    dsimp [b] at hi
    nlinarith [mul_nonneg (sub_nonneg.mpr hlen) (abs_nonneg (L i)),
      mul_nonneg (sub_nonneg.mpr hr') (abs_nonneg ((f i).val 1)),
      mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg r)]
  let M := Matrix.of fun i j : Fin k => ∑ x ∈ ballFinset S r, (f i).val x * (f j).val x
  let D := (C*B^2)*(r : ℝ)^(d+2)
  have entry (i j : Fin k) : |M i j| ≤ D := by
    have card : (ballFinset S r).card = GrowthFunction (S:Set G) r :=
      (Set.ncard_eq_toFinset_card _ (cayleyBall_finite S.finite_toSet _)).symm
    calc
      _ ≤ ∑ x ∈ ballFinset S r, |(f i).val x * (f j).val x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ ballFinset S r, (B*r)^2 := Finset.sum_le_sum fun x hx => by
        rw [abs_mul,pow_two]; exact mul_le_mul (hf i x hx) (hf j x hx) (abs_nonneg _) (by positivity)
      _ = (GrowthFunction (S:Set G) r : ℝ)*(B*r)^2 := by simp [card]
      _ ≤ (C*r^d)*(B*r)^2 := mul_le_mul_of_nonneg_right (hvol r hr) (sq_nonneg _)
      _ = D := by simp only [D,pow_add]; ring
  change |M.det| ≤ _
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), D^k := Finset.sum_le_sum fun σ _ => by
      have hp := Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (M (σ i) i))
        (fun i _ => entry (σ i) i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simpa [h, Finset.abs_prod] using hp
    _ = _ := by simp [N,D,mul_pow,pow_mul,mul_assoc]

/-- In simultaneous diagonal coordinates, a determinant bound gives a coordinate
subspace of at least half the dimension on which the larger form is controlled. -/
theorem half_dimension_of_determinant_bound {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 1 ≤ a i) {C : ℝ} (hC : 1 < C)
    (det : ∏ i, a i ≤ C ^ Fintype.card ι) :
    ∃ good : Finset ι, Fintype.card ι ≤ 2 * good.card ∧
      ∀ x : ι → ℝ, (∀ i ∉ good, x i = 0) →
        ∑ i, a i * (x i)^2 ≤ C^2 * ∑ i, (x i)^2 := by
  classical
  let good := Finset.univ.filter fun i => a i ≤ C^2
  let bad := goodᶜ
  have high (i : ι) (hi : i ∈ bad) : C^2 ≤ a i := by
    have : ¬ a i ≤ C^2 := by simpa [bad,good] using hi
    exact le_of_lt (lt_of_not_ge this)
  have low : 1 ≤ ∏ i ∈ good, a i := Finset.one_le_prod fun i _ => ha i
  have hb : C^(2*bad.card) ≤ ∏ i, a i := calc
    _ = ∏ _i ∈ bad, C^2 := by simp [pow_mul]
    _ ≤ ∏ i ∈ bad, a i := Finset.prod_le_prod (fun _ _ => by positivity) high
    _ ≤ (∏ i ∈ good, a i) * ∏ i ∈ bad, a i :=
      le_mul_of_one_le_left (Finset.prod_nonneg (fun i _ => (ha i).trans' zero_le_one)) low
    _ = _ := Finset.prod_mul_prod_compl good a
  have count := (pow_le_pow_iff_right₀ hC).mp (hb.trans det)
  have card : bad.card = Fintype.card ι - good.card := Finset.card_compl good
  refine ⟨good,by omega,fun x hx => ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ good
  · exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (sq_nonneg _)
  · simp [hx i hi]

/-- A two-domain ping-pong action gives exponentially many distinct positive
words of each fixed length, which polynomial growth excludes. -/
theorem no_positive_ping_pong {X : Type*} [MulAction G X] {d : ℕ} (hg : GrowthAtMost G d)
    (a : Bool → G) (U : Bool → Set X) (hdis : Disjoint (U false) (U true))
    (base : ∃ x b, x ∈ U b)
    (move : ∀ i j x, x ∈ U j → a i • x ∈ U i) : False := by
  classical
  obtain ⟨x,b,hx⟩ := base
  let word (l : List Bool) := (l.map a).prod
  have cons (i : Bool) (l : List Bool) : word (i::l) = a i * word l := rfl
  have orbit (l : List Bool) : ∃ j, word l • x ∈ U j := by
    induction l with
    | nil => exact ⟨b,by simpa [word] using hx⟩
    | cons i l ih =>
      obtain ⟨j,hj⟩ := ih
      exact ⟨i,by simpa [cons,mul_smul] using move i j _ hj⟩
  have first (i : Bool) (l : List Bool) : word (i::l) • x ∈ U i := by
    obtain ⟨j,hj⟩ := orbit l
    simpa [cons,mul_smul] using move i j _ hj
  have uniqueWord (l k : List Bool) (hlen : l.length = k.length) (he : word l = word k) :
      l = k := by
    induction l generalizing k with
    | nil => simpa using hlen.symm
    | cons i l ih =>
      cases k with
      | nil => simp at hlen
      | cons j k =>
        have same : i = j := by
          have hi := first i l
          rw [he] at hi
          have hj := first j k
          cases i <;> cases j
          · rfl
          · exact (Set.disjoint_left.mp hdis hi hj).elim
          · exact (Set.disjoint_left.mp hdis hj hi).elim
          · rfl
        subst j
        exact congrArg (List.cons i) (ih k (by simpa using hlen) (mul_left_cancel he))
  let S := Set.range a
  have ball (l : List Bool) : word l ∈ CayleyBall S l.length := by
    induction l with
    | nil => exact one_mem_cayleyBall S 0
    | cons i l ih =>
      simpa [cons,Nat.add_comm] using cayleyBall_mul S
        (mem_cayleyBall_one_of_mem (show a i ∈ S from ⟨i,rfl⟩)) ih
  apply no_binary_packing hg (S := S) (Set.finite_range _) (k := 1) (by decide)
  intro n
  let w (v : Fin n → Bool) := word (List.ofFn v)
  have inj : Function.Injective w := fun v z he => List.ofFn_injective (uniqueWord _ _ (by simp) he)
  have hs : Set.range w ⊆ CayleyBall S n := by
    rintro _ ⟨v,rfl⟩
    simpa [w] using ball (List.ofFn v)
  simpa [Set.ncard_range_of_injective inj, GrowthFunction, Nat.card_fun] using
    Set.ncard_le_ncard hs (cayleyBall_finite (Set.finite_range _) _)

open scoped MonoidAlgebra
/-- Burnside's density theorem in finite dimension, obtained from Schur's
lemma and Jacobson density over the commutant. -/
theorem span_irreducible_representation {K A V : Type*} [Field K] [IsAlgClosed K]
    [Monoid A] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K A V) [ρ.IsIrreducible] :
    Submodule.span K (Set.range ρ) = ⊤ := by
  classical
  apply top_unique
  intro f _
  let E := Module.End K[A] ρ.asModule
  let F : ρ.asModule →ₗ[K] ρ.asModule := ρ.asModuleEquiv.symm.toLinearMap.comp
    (f.comp ρ.asModuleEquiv.toLinearMap)
  let F' : ρ.asModule →ₗ[E] ρ.asModule := {
    toFun := F
    map_add' := F.map_add
    map_smul' := by
      intro e x
      obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K
        (A := K[A]) (V := ρ.asModule)).surjective e
      change F (c • x) = c • F x
      exact F.map_smul c x }
  let b := Module.finBasis K ρ.asModule
  obtain ⟨r,hr⟩ := jacobson_density F' (Finset.univ.image b)
  have h : ρ.asAlgebraHom r = f := by
    apply (b.map ρ.asModuleEquiv).ext
    intro i
    have hi := congrArg ρ.asModuleEquiv (hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)))
    simpa [F', F, Representation.asModuleEquiv_map_smul] using hi.symm
  rw [← h]
  clear h hr
  induction r using MonoidAlgebra.induction_on with
  | of a => simpa using Submodule.subset_span (R := K) (Set.mem_range_self a (f := ρ))
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul c a ha => simpa only [map_smul] using Submodule.smul_mem _ c ha

/-- If the matrices in a representation span the full matrix algebra, their
traces distinguish group elements after multiplication by finitely many test
matrices. A finite trace set then forces the matrix image to be finite. -/
theorem finite_matrix_image_of_finite_traces {K : Type*} [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (span : Submodule.span K (Set.range fun g => (ρ g).val) = ⊤)
    (tr : (Set.range fun g => (ρ g).val.trace).Finite) : Finite ρ.range := by
  classical
  let A (g : G) := (ρ g).val
  obtain ⟨t, hsub, _, ht, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Set.range A)
  choose rep hrep using fun x : t => hsub x.2
  let T := Set.range fun g => (A g).trace
  have : Finite T := tr.to_subtype
  let code (g : G) (x : t) : T := ⟨(A (g * rep x)).trace, ⟨_,rfl⟩⟩
  have entry (g : G) (x : t) : (code g x).val = (A g * x.val).trace := by
    change (A (g * rep x)).trace = _
    rw [show A (g * rep x) = A g * A (rep x) by simp [A],hrep]
  let encode (x : ρ.range) := code (Classical.choose x.2)
  apply Finite.of_injective encode
  intro x y he
  let g := Classical.choose x.2
  let h := Classical.choose y.2
  have eq (z : Matrix (Fin n) (Fin n) K) (hz : z ∈ Submodule.span K (t : Set _)) :
      (A g * z).trace = (A h * z).trace := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      simpa only [entry] using congrArg Subtype.val (congrFun (show code g = code h from he) ⟨z,hz⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add,ha,hb]
    | smul c a _ ha => simp [ha]
  have mats : A g = A h := Matrix.ext_iff_trace_mul_right.mpr (fun z =>
    eq z (by rw [ht,span]; trivial))
  apply Subtype.ext
  exact (Classical.choose_spec x.2).symm.trans ((Units.ext mats).trans (Classical.choose_spec y.2))

open scoped Pointwise in
/-- Over an algebraically closed field, a finite-dimensional irreducible
matrix representation with a finite set of possible eigenvalues has finite image. -/
theorem finite_irreducible_image_of_finite_spectrum {K G : Type*} [Field K] [IsAlgClosed K]
    [Group G] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (irr : Representation.IsIrreducible <|
      Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ))
    (T : Finset K) (spec : ∀ g : G, ∀ z ∈ (ρ g).val.charpoly.roots, z ∈ T) : Finite ρ.range := by
  classical
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  let π : Representation K G (Fin n → K) := e.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  have : π.IsIrreducible := irr
  apply finite_matrix_image_of_finite_traces ρ
  · have full := span_irreducible_representation π
    apply top_unique
    intro m _
    have hm : e m ∈ Submodule.span K (Set.range π) := by rw [full]; trivial
    have hh : ∀ p ∈ Submodule.span K (Set.range π),
        e.symm p ∈ Submodule.span K (Set.range fun g => (ρ g).val) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨g,rfl⟩ := hp
        exact e.symm_apply_apply (ρ g).val ▸ Submodule.subset_span (Set.mem_range_self g)
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul c x _ hx => simpa using Submodule.smul_mem _ c hx
    simpa using hh _ hm
  · apply (n • T).finite_toSet.subset
    rintro _ ⟨g,rfl⟩
    change (ρ g).val.trace ∈ n • T
    rw [Matrix.trace_eq_sum_roots_charpoly]
    have sums (s : Multiset K) (hs : ∀ z ∈ s, z ∈ T) : s.sum ∈ s.card • T := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        simp only [Multiset.sum_cons,Multiset.card_cons,succ_nsmul']
        exact Finset.add_mem_add (hs z (by simp)) (ih fun a ha => hs a (by simp [ha]))
    have count := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (ρ g).val.charpoly)
    simpa [count, Matrix.charpoly_natDegree_eq_dim] using sums _ (spec g)

/-- If an eigenvector orbit meets the complement of a hyperplane only on the
original line, distinct translates of the line are linearly independent.
Its stabilizer therefore has finite index. An infinite-order eigenvalue then
gives that stabilizer an integer quotient. -/
theorem virtual_integer_quotient_of_orbit_hyperplane [Group.FG G]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (v : V) (φ : V →ₗ[K] K) (hv : φ v ≠ 0)
    (line : ∀ x : G, φ (ρ x v) ≠ 0 → ∃ c : Kˣ, ρ x v = (c : K) • v)
    (g : G) (eigenvalue : Kˣ) (hg : ρ g v = (eigenvalue : K) • v) (horder : ¬ IsOfFinOrder eigenvalue) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  classical
  have hv₀ : v ≠ 0 := fun h => hv (by simp [h])
  let H : Subgroup G := {
    carrier := {x | ∃ c : Kˣ, ρ x v = (c : K) • v}
    one_mem' := ⟨1,by simp⟩
    mul_mem' := by
      rintro x y ⟨c,hc⟩ ⟨e,he⟩
      exact ⟨e*c,by simp [map_mul, he, hc, mul_smul]⟩
    inv_mem' := by
      rintro x ⟨c,hc⟩
      refine ⟨c⁻¹, (ρ x).injective ?_⟩
      simp [map_inv, hc, smul_smul] }
  let w (i : G ⧸ H) : V := ρ i.out v
  let p (i : G ⧸ H) : V →ₗ[K] K := φ.comp (ρ i.out⁻¹).toLinearMap
  have eval (i j : G ⧸ H) : p i (w j) = φ (ρ (i.out⁻¹ * j.out) v) := by
    simp [p,w]
  have diag (i : G ⧸ H) : p i (w i) ≠ 0 := by simpa [eval] using hv
  have off (i j : G ⧸ H) (hne : i ≠ j) : p i (w j) = 0 := by
    by_contra h
    rw [eval] at h
    have hm : i.out⁻¹ * j.out ∈ H := line _ h
    exact hne (by simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hm)
  have indep : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s c he i hi
    have hh := congrArg (p i) he
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [off i j hji.symm,mul_zero])] at hh
    exact (mul_eq_zero.mp hh).resolve_right (diag i)
  have : Finite (G ⧸ H) := indep.finite
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose char hchar using (fun x : H => show ∃ c : Kˣ, ρ x.val v = (c : K) • v from x.2)
  let χ : H →* Kˣ := {
    toFun := char
    map_one' := by
      apply Units.ext
      apply smul_left_injective K hv₀
      simpa using (hchar 1).symm
    map_mul' := by
      intro x y
      apply Units.ext
      apply smul_left_injective K hv₀
      change (char (x*y) : K) • v = _
      rw [← hchar]
      change ρ ((x : G)*(y : G)) v = ((char x : K)*(char y : K)) • v
      rw [map_mul, LinearEquiv.mul_apply, hchar y, map_smul, hchar x, smul_smul, mul_comm] }
  let t : H := ⟨g,eigenvalue,hg⟩
  have ht : χ t = eigenvalue := Units.ext (smul_left_injective K hv₀ ((hchar t).symm.trans hg))
  have hi : Infinite χ.range := by
    by_contra! hf
    obtain ⟨n,hn,hpow⟩ := (isOfFinOrder_of_finite (χ.rangeRestrict t)).exists_pow_eq_one
    apply horder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩)
    rw [← ht]
    exact congrArg Subtype.val hpow
  exact ⟨H,inferInstance,integer_quotient_of_abelian_image χ hi⟩

/-- If a faithful group representation has finite images on an invariant
subspace and its quotient, their common kernel is abelian and of finite index. -/
theorem virtually_abelian_of_finite_block_images {G K V : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) (faith : Function.Injective ρ)
    (W : Submodule K V) (hinv : ∀ g, W ≤ W.comap (ρ g))
    [Finite (ρ.subrepresentation W hinv).asGroupHom.range]
    [Finite (ρ.quotient W hinv).asGroupHom.range] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a b : H, a*b = b*a := by
  let p := (ρ.subrepresentation W hinv).asGroupHom
  let q := (ρ.quotient W hinv).asGroupHom
  let H := p.ker ⊓ q.ker
  refine ⟨H, inferInstanceAs (p.ker ⊓ q.ker).FiniteIndex, ?_⟩
  have fixed (g : H) (w : V) (hw : w ∈ W) : ρ g.val w = w := by
    have h : p g.val = 1 := g.2.1
    exact congrArg (fun u : Units (Module.End K W) => (u.val ⟨w,hw⟩).val) h
  have diff (g : H) (v : V) : ρ g.val v - v ∈ W := by
    have h : q g.val = 1 := g.2.2
    apply (Submodule.Quotient.eq W).mp
    exact congrArg (fun u : Units (Module.End K (V ⧸ W)) => u.val (Submodule.Quotient.mk v)) h
  intro a b
  apply Subtype.ext
  apply faith
  ext v
  change ρ (a.val*b.val) v = ρ (b.val*a.val) v
  simp only [map_mul,Module.End.mul_apply]
  have hab := fixed a _ (diff b v)
  have hba := fixed b _ (diff a v)
  rw [map_sub] at hab hba
  rw [sub_eq_iff_eq_add] at hab hba
  rw [hab,hba]
  abel

open Filter Topology in
/-- A rank-one contraction on bounded subsets of an affine projective chart
forces an integer quotient when its attracting line carries a nontorsion
eigenvalue. This argument also works in a reducible exterior power. -/
theorem virtual_integer_quotient_of_rank_one_contraction [Group.FG G] {d : ℕ}
    (growth : GrowthAtMost G d) {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (cont : ∀ g, Continuous (ρ g)) (φ : V →L[K] K)
    (v : V) (hv : φ v = 1)
    (contract : ∀ B ε : ℝ, 0 < ε → ∃ a : G, ∃ c : K, c ≠ 0 ∧
      ∀ w : V, φ w = 1 → ‖w‖ ≤ B → dist (c • ρ a w) v < ε)
    (g : G) (c₀ : Kˣ) (heig : ρ g v = (c₀ : K) • v) (horder : ¬ IsOfFinOrder c₀) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  classical
  apply virtual_integer_quotient_of_orbit_hyperplane ρ v φ.toLinearMap (by simp [hv]) _ g c₀ heig horder
  intro x hx
  change φ (ρ x v) ≠ 0 at hx
  by_contra notLine
  let chart (w : V) := (φ w)⁻¹ • w
  have hchart {w : V} (hw : φ w ≠ 0) : ContinuousAt chart w :=
    (φ.continuous.continuousAt.inv₀ hw).smul continuousAt_id
  have scale (c : K) (hc : c ≠ 0) (w : V) : chart (c • w) = chart w := by
    simp [chart,smul_smul,hc]
  let q := chart (ρ x v)
  have ne : v ≠ q := by
    intro h
    apply notLine
    refine ⟨Units.mk0 _ hx, ?_⟩
    change ρ x v = φ (ρ x v) • v
    calc
      _ = φ (ρ x v) • q := by simp [q,chart,smul_smul,hx]
      _ = _ := congrArg (fun z => φ (ρ x v) • z) h.symm
  let r := dist v q / 3
  have hr : 0 < r := div_pos (dist_pos.mpr ne) (by norm_num)
  let center (b : Bool) := if b then q else v
  let U (b : Bool) := {z : V | φ z ≠ 0 ∧ dist (chart z) (center b) < r}
  have dis : Disjoint (U false) (U true) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h := dist_triangle v (chart z) q
    have h₁ : dist (chart z) v < r := hz.2
    have h₂ : dist (chart z) q < r := hz'.2
    rw [dist_comm v (chart z)] at h
    dsimp [r] at h₁ h₂
    linarith [dist_nonneg (x := v) (y := q)]
  have eventually_mem {w : V} (hw : φ w ≠ 0) (b : Bool) (he : chart w = center b) :
      ∀ᶠ z in 𝓝 w, z ∈ U b :=
    ((φ.continuous.continuousAt.eventually_ne hw).and
      ((hchart hw).preimage_mem_nhds (t := Metric.ball (center b) r) (by rw [he]; exact Metric.ball_mem_nhds _ hr)))
  have hv' : φ v ≠ 0 := hv ▸ one_ne_zero
  have h₀ := eventually_mem hv' false (by simp [chart,hv,center])
  have h₁ : ∀ᶠ z in 𝓝 v, ρ x z ∈ U true := (cont x).continuousAt (x := v) (eventually_mem hx true rfl)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (h₀.and h₁)
  let B := max ‖v‖ ‖q‖ + r
  obtain ⟨a,c,hc,ha⟩ := contract B ε hε
  let : MulAction G V := MulAction.compHom V ρ
  let gens (b : Bool) := if b then x*a else a
  apply no_positive_ping_pong growth gens U dis ⟨v,false,h₀.self_of_nhds⟩
  intro i j z hz
  have hz' : φ z ≠ 0 := hz.1
  have size : ‖chart z‖ ≤ B := by
    have hj := hz.2.le
    have hc' : ‖center j‖ ≤ max ‖v‖ ‖q‖ := by cases j <;> simp [center]
    have tri := dist_triangle (chart z) (center j) 0
    simp only [dist_zero_right] at tri
    change dist (chart z) (center j) ≤ r at hj
    dsimp [B]; linarith
  have hit := hsub (ha (chart z) (by simp [chart,hz']) size)
  let t := c * (φ z)⁻¹
  have ht : t ≠ 0 := mul_ne_zero hc (inv_ne_zero hz')
  have unscale (b : Bool) (w : V) (h : t • w ∈ U b) : w ∈ U b := by
    exact ⟨fun hw => h.1 (by simp [hw]), by simpa [scale t ht] using h.2⟩
  cases i
  · change ρ a z ∈ U false
    apply unscale
    simpa only [chart,map_smul,smul_smul,t] using hit.1
  · change ρ (x*a) z ∈ U true
    apply unscale
    have hhit : ρ x (c • ρ a (chart z)) ∈ U true := hit.2
    simpa only [chart,map_smul,smul_smul,t,map_mul,LinearEquiv.mul_apply] using hhit
open Filter Topology in
/-- Operator-norm convergence of rescaled group elements to a rank-one
projection supplies uniform contraction in the affine chart. -/
theorem virtual_integer_quotient_of_rank_one_limit [Group.FG G] {d : ℕ}
    (growth : GrowthAtMost G d) {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (cont : ∀ g, Continuous (ρ g)) (φ : V →L[K] K)
    (v : V) (hv : φ v = 1) (A : ℕ → V →L[K] V)
    (scaled : ∀ n, ∃ a : G, ∃ c : K, c ≠ 0 ∧ ∀ w : V, A n w = c • ρ a w)
    (limit : Tendsto A atTop (𝓝 (φ.smulRight v)))
    (g : G) (c₀ : Kˣ) (heig : ρ g v = (c₀ : K) • v) (horder : ¬ IsOfFinOrder c₀) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  apply virtual_integer_quotient_of_rank_one_contraction growth ρ cont φ v hv _ g c₀ heig horder
  intro B ε hε
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  have hev : ∀ᶠ n in atTop, dist (A n) (φ.smulRight v) < ε / M :=
    limit (Metric.ball_mem_nhds _ (div_pos hε hM))
  obtain ⟨n,hn⟩ := hev.exists
  change dist (A n) (φ.smulRight v) < ε/M at hn
  rw [dist_eq_norm] at hn
  obtain ⟨a,c,hc,hA⟩ := scaled n
  refine ⟨a,c,hc,fun w hw hB => ?_⟩
  have h := (A n - φ.smulRight v).le_opNorm_of_le (hB.trans (le_max_left B 1))
  have hh := h.trans_lt ((lt_div_iff₀ hM).mp hn)
  simpa [dist_eq_norm,hw,hA] using hh

section Eigenvalues
open Polynomial IntermediateField
open scoped IntermediateField
/-- Extending the ground field by finitely many algebraic elements can
increase the degree bound by at most the degree of the extension. -/
private theorem minpoly_degree_tower_bound (K E Ω : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    [FiniteDimensional K E] (z : Ω) (hz : IsIntegral K z) :
    (minpoly K z).natDegree ≤ Module.finrank K E * (minpoly E z).natDegree := by
  let L := E⟮z⟯
  let y : L := AdjoinSimple.gen E z
  let : FiniteDimensional E L := adjoin.finiteDimensional hz.tower_top
  let : FiniteDimensional K L := Module.Finite.trans E L
  have heq : minpoly K y = minpoly K z :=
    (minpoly.algHom_eq (L.val.restrictScalars K) Subtype.val_injective y).symm
  rw [← heq, ← adjoin.finrank hz.tower_top, Module.finrank_mul_finrank]
  exact minpoly.natDegree_le y

private theorem rational_function_constant (K : Type*) [Field K] (x : RatFunc K)
    (hx : IsIntegral K x) : x ∈ Set.range (algebraMap K (RatFunc K)) := by
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := K[X]))
  have hpi : IsIntegral K p :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K K[X] (RatFunc K))
      (RatFunc.algebraMap_injective K)).mp (hp ▸ hx)
  have hd : p.natDegree = 0 := by
    by_contra hn
    exact p.transcendental hn (by simp [show p ≠ 0 from fun he => hn (by simp [he])]) hpi.isAlgebraic
  refine ⟨p.coeff 0, ?_⟩
  rw [← hp, Polynomial.eq_C_of_natDegree_eq_zero hd]
  simp

/-- A transcendental simple extension preserves the minimal polynomial degree
of every element algebraic over the ground field. -/
private theorem minpoly_degree_transcendental (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (x z : Ω) (hx : Transcendental K x) (hz : IsIntegral K z) :
    (minpoly K z).natDegree = (minpoly K⟮x⟯ z).natDegree := by
  let E := K⟮x⟯
  let e := RatFunc.algEquivOfTranscendental x hx
  have hl : minpoly E z ∈ lifts (algebraMap K E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    let c := (minpoly E z).coeff i
    have hc : IsIntegral K c := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic hz) (minpoly.monic hz.tower_top) (minpoly.dvd_map_of_isScalarTower K E z) i
    obtain ⟨a,ha⟩ := rational_function_constant K _ (hc.map e.symm.toAlgHom)
    exact ⟨a, (e.commutes a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply c))⟩
  rw [← minpoly.map_algebraMap hz hl, natDegree_map]

/-- A finitely generated field of coefficients gives a single degree bound
over the ground field for every algebraic element of bounded relative degree. -/
theorem fg_minpoly_degree_bound {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) (hK : K.FG) :
    ∃ D : ℕ, ∀ z : Ω, IsIntegral F z →
      (minpoly F z).natDegree ≤ D * (minpoly K z).natDegree := by
  refine IntermediateField.induction_on_adjoin_fg (fun L => ∃ D : ℕ, ∀ z : Ω, IsIntegral F z →
    (minpoly F z).natDegree ≤ D * (minpoly L z).natDegree) ?_ ?_ K hK
  · exact ⟨_, fun z hz => minpoly_degree_tower_bound F _ Ω z hz⟩
  · intro K x ih
    obtain ⟨D,hD⟩ := ih
    by_cases hx : IsIntegral K x
    · let := adjoin.finiteDimensional hx
      refine ⟨D * Module.finrank K K⟮x⟯, fun z hz => ?_⟩
      have hh := Nat.mul_le_mul_left D (minpoly_degree_tower_bound K K⟮x⟯ Ω z hz.tower_top)
      rw [Nat.mul_assoc]
      exact (hD z hz).trans hh
    · refine ⟨D, fun z hz => ?_⟩
      have ht : Transcendental K x := fun h => hx h.isIntegral
      exact (hD z hz).trans_eq (congrArg (D * ·) (minpoly_degree_transcendental K Ω x z ht hz.tower_top))

private theorem totient_order_bound (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  suffices H : ∀ a : ℕ, a ≤ 2 * a.totient ^ 2 ∧ (¬ 2 ∣ a → a ≤ a.totient ^ 2) from (H n).1
  refine induction_on_primes (motive := fun a => a ≤ 2 * a.totient^2 ∧
    (¬ 2 ∣ a → a ≤ a.totient^2)) (by simp) (by simp) ?_
  intro p a hp ha
  by_cases hd : p ∣ a
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd, mul_pow]
    have hp2 : p ≤ p^2 := by nlinarith [hp.two_le]
    constructor
    · calc
        p*a ≤ p^2 * (2*a.totient^2) := Nat.mul_le_mul hp2 ha.1
        _ = _ := by ring
    · intro h
      exact Nat.mul_le_mul hp2 (ha.2 fun hh => h (dvd_mul_of_dvd_right hh _))
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, mul_pow]
    by_cases h2 : p = 2
    · subst p
      simp only [Nat.reduceSub, one_pow, one_mul]
      exact ⟨Nat.mul_le_mul_left 2 (ha.2 hd), fun h => False.elim (h (dvd_mul_right ..))⟩
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have hp2 : p ≤ (p-1)^2 := by
        nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),
          Nat.mul_le_mul_left (p-1) (show 2 ≤ p-1 by omega)]
      constructor
      · calc
          p*a ≤ (p-1)^2 * (2*a.totient^2) := Nat.mul_le_mul hp2 ha.1
          _ = _ := by ring
      · intro h
        exact Nat.mul_le_mul hp2 (ha.2 fun hh => h (dvd_mul_of_dvd_right hh _))

/-- Only finitely many roots of unity in a characteristic-zero field have
bounded degree over a fixed finitely generated field of coefficients. -/
theorem fg_finite_roots_of_unity {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) (hK : K.FG) (n : ℕ) :
    ∃ T : Finset Ω, ∀ z : Ω, IsOfFinOrder z → (minpoly K z).natDegree ≤ n → z ∈ T := by
  classical
  obtain ⟨D,hD⟩ := fg_minpoly_degree_bound K hK
  refine ⟨(Finset.range (2*(D*n)^2+1)).biUnion (fun m => nthRootsFinset m (1 : Ω)), ?_⟩
  intro z hz hn
  have hm := orderOf_pos_iff.mpr hz
  have hp := IsPrimitiveRoot.orderOf z
  have hi : IsIntegral ℚ z := (hp.isIntegral hm).tower_top
  have ht : (orderOf z).totient ≤ D*n := by
    rw [← natDegree_cyclotomic (orderOf z) ℚ, cyclotomic_eq_minpoly_rat hp hm]
    exact (hD z hi).trans (Nat.mul_le_mul_left D hn)
  apply Finset.mem_biUnion.mpr
  refine ⟨orderOf z, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
    (mem_nthRootsFinset hm _).mpr (pow_orderOf_eq_one z)⟩
  exact (totient_order_bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

private theorem fg_matrix_coefficients {G Ω : Type*} [Group G] [Group.FG G] [Field Ω]
    [CharZero Ω] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) Ω) :
    ∃ K : IntermediateField ℚ Ω, K.FG ∧ ∀ g i j, (ρ g).val i j ∈ K := by
  classical
  obtain ⟨S,hS,hSf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  let := hSf.fintype
  let t : S × Fin n × Fin n → Ω := fun a => (ρ a.1.val).val a.2.1 a.2.2
  let K := IntermediateField.adjoin ℚ (Set.range t)
  have hK : K.FG := fg_adjoin_of_finite (Set.finite_range t)
  let P : Submonoid G :=
    { carrier := {g | ∀ i j, (ρ g).val i j ∈ K}
      one_mem' := by
        intro i j
        simp [Matrix.one_apply, apply_ite]
      mul_mem' := by
        intro a b ha hb i j
        simp only [map_mul, Units.val_mul, Matrix.mul_apply]
        exact K.sum_mem fun k _ => K.mul_mem (ha i k) (hb k j) }
  have htop : ⊤ ≤ P := by
    rw [← hS, Submonoid.closure_le]
    exact fun g hg i j => IntermediateField.subset_adjoin ℚ _ ⟨(⟨g,hg⟩,i,j), rfl⟩
  exact ⟨K,hK,fun g => htop (show g ∈ ⊤ from trivial)⟩

/-- All torsion eigenvalues of a finitely generated matrix group belong to
one finite set, including when its generators have transcendental entries. -/
theorem finite_torsion_eigenvalues {G Ω : Type*} [Group G] [Group.FG G] [Field Ω]
    [CharZero Ω] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) Ω) :
    ∃ T : Finset Ω, ∀ g : G, ∀ z ∈ (ρ g).val.charpoly.roots, IsOfFinOrder z → z ∈ T := by
  classical
  obtain ⟨K,hK,entries⟩ := fg_matrix_coefficients ρ
  obtain ⟨T,hT⟩ := fg_finite_roots_of_unity K hK n
  refine ⟨T, fun g z hz ht => hT z ht ?_⟩
  let A : Matrix (Fin n) (Fin n) K := fun i j => ⟨(ρ g).val i j, entries g i j⟩
  have hmap : A.map (algebraMap K Ω) = (ρ g).val := rfl
  have hroot := (Polynomial.mem_roots'.mp hz).2
  rw [← hmap, Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
  have hdiv := minpoly.dvd K z (show aeval z A.charpoly = 0 from hroot)
  simpa [Matrix.charpoly_natDegree_eq_dim] using natDegree_le_of_dvd hdiv A.charpoly_monic.ne_zero

/-- Torsion eigenvalue ratios and torsion determinant force every eigenvalue
to be torsion: multiply the ratios over all roots, counted with multiplicity. -/
theorem torsion_eigenvalue_of_torsion_ratios {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) Ω) (hd : IsOfFinOrder A.det)
    {z : Ω} (hz : z ∈ A.charpoly.roots)
    (hr : ∀ w ∈ A.charpoly.roots, IsOfFinOrder (z / w)) : IsOfFinOrder z := by
  have prod (s : Multiset Ω) (h : ∀ w ∈ s, IsOfFinOrder (z / w)) :
      IsOfFinOrder (z ^ s.card / s.prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      have hw := h w (by simp)
      have hs := ih fun x hx => h x (by simp [hx])
      simpa only [Multiset.card_cons, Multiset.prod_cons, pow_succ', div_mul_div_comm] using
        hw.mul hs
  have hh := (prod _ hr).mul hd
  rw [← A.det_eq_prod_roots_charpoly, div_mul_cancel₀ _ hd.isUnit.ne_zero] at hh
  exact hh.of_pow (Multiset.card_pos_iff_exists_mem.mpr ⟨z,hz⟩).ne'

end Eigenvalues

/-- The irreducible torsion-ratio case has finite image when the determinant
has finite image. This bypasses the conjugation representation. -/
theorem finite_irreducible_image_of_torsion_ratios {K A : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Group A] [Group.FG A] {n : ℕ}
    (ρ : A →* Matrix.GeneralLinearGroup (Fin n) K)
    (irr : Representation.IsIrreducible <|
      Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ))
    [Finite (Matrix.GeneralLinearGroup.det.comp ρ).range]
    (hr : ∀ g : A, ∀ z ∈ (ρ g).val.charpoly.roots, ∀ w ∈ (ρ g).val.charpoly.roots,
      IsOfFinOrder (z / w)) : Finite ρ.range := by
  obtain ⟨T,hT⟩ := finite_torsion_eigenvalues ρ
  apply finite_irreducible_image_of_finite_spectrum ρ irr T
  intro g z hz
  apply hT g z hz
  apply torsion_eigenvalue_of_torsion_ratios _ _ hz (hr g z hz)
  let d := Matrix.GeneralLinearGroup.det.comp ρ
  obtain ⟨m,hm,he⟩ := (isOfFinOrder_of_finite (d.rangeRestrict g)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg
    (fun a : d.range => (a.val : Kˣ).val) he⟩

/-- Passing to an image or passing to finite index preserves the conclusion
needed in the linear-group reduction. -/
def HasVirtualIntegerQuotient (A : Type*) [Group A] : Prop :=
  ∃ H : Subgroup A, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f

private theorem virtual_integer_quotient_pullback {A : Type*} [Group A] (p : G →* A)
    (hp : Function.Surjective p) (h : HasVirtualIntegerQuotient A) : HasVirtualIntegerQuotient G := by
  obtain ⟨H,hH,f,hf⟩ := h
  refine ⟨H.comap p, ⟨?_⟩, f.comp (p.subgroupComap H),
    hf.comp (p.subgroupComap_surjective_of_surjective H hp)⟩
  rw [H.index_comap_of_surjective hp]
  exact hH.index_ne_zero

private theorem virtual_integer_quotient_over_finite_index (J : Subgroup G) [J.FiniteIndex]
    (h : HasVirtualIntegerQuotient J) : HasVirtualIntegerQuotient G := by
  obtain ⟨H,hi,p,hp⟩ := h
  let e := H.equivMapOfInjective J.subtype J.subtype_injective
  refine ⟨H.map J.subtype, ⟨?_⟩, p.comp e.symm.toMonoidHom, hp.comp e.symm.surjective⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero hi.index_ne_zero J.index_ne_zero_of_finite

universe v

/-- For a proper invariant subspace at finite index, the integer-quotient
problem passes to either smaller block as soon as that block is infinite.
When both blocks are finite the common kernel is abelian. -/
theorem virtual_integer_quotient_of_block_reduction [Group.FG G] [Infinite G]
    {K : Type*} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (J : Subgroup G) [J.FiniteIndex] (ρ : Representation K J V) (hf : Function.Injective ρ)
    (W : Submodule K V) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) (hi : ∀ g, W ≤ W.comap (ρ g))
    (smaller : ∀ (U : Type v) [AddCommGroup U] [Module K U] [FiniteDimensional K U],
      Module.finrank K U < Module.finrank K V → ∀ π : Representation K J U,
        Infinite π.asGroupHom.range → HasVirtualIntegerQuotient π.asGroupHom.range) :
    HasVirtualIntegerQuotient G := by
  apply virtual_integer_quotient_over_finite_index J
  let p := (ρ.subrepresentation W hi).asGroupHom
  let q := (ρ.quotient W hi).asGroupHom
  have liftBlock {A : Type v} [Group A] (f : J →* A) (h : HasVirtualIntegerQuotient f.range) :
      HasVirtualIntegerQuotient J :=
    virtual_integer_quotient_pullback f.rangeRestrict f.rangeRestrict_surjective h
  cases finite_or_infinite p.range with
  | inr hp => exact liftBlock p (smaller W (Submodule.finrank_lt htop) _ hp)
  | inl hp =>
    cases finite_or_infinite q.range with
    | inr hq =>
      have hpos := Submodule.one_le_finrank_iff.mpr hbot
      have hdim := W.finrank_quotient_add_finrank
      exact liftBlock q (smaller (V ⧸ W) (by omega) _ hq)
    | inl hq =>
      obtain ⟨H,hH,hab⟩ := virtually_abelian_of_finite_block_images ρ hf W hi
      have : Group.IsSolvable H := Group.isSolvable_of_comm hab
      have : Infinite J := by
        by_contra! hj
        have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex J).mpr ⟨hj,inferInstance⟩
        exact not_finite G
      exact virtual_integer_quotient_of_virtually_solvable H

section HarmonicExistence
open scoped RealInnerProductSpace
/-- A vector with small average displacement compared with its largest generator
displacement gives a normalized, uniformly Lipschitz approximate harmonic function. -/
theorem approximate_harmonic_of_displacement {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (w : E)
    (s₀ : G) (hs₀ : s₀ ∈ S) (ε : ℝ)
    (maximal : ∀ s ∈ S, ‖ρ s⁻¹ w - w‖ ≤ ‖ρ s₀⁻¹ w - w‖)
    (positive : 0 < ‖ρ s₀⁻¹ w - w‖)
    (defect : ‖∑ s ∈ S, (ρ s⁻¹ w - w)‖ ≤ ε * ‖ρ s₀⁻¹ w - w‖) :
    ∃ u : G → ℝ, u 1 = 0 ∧ (∀ s ∈ S, ∀ x, |u (s*x) - u x| ≤ 1) ∧
      1 ≤ ∑ s ∈ S, |u s| ∧ ∀ x, |(∑ s ∈ S, u (s*x)) - S.card * u x| ≤ ε := by
  classical
  let v := ρ s₀⁻¹ w - w
  let u (x : G) := ⟪ρ x⁻¹ w - w, v⟫ / ‖v‖^2
  have hn : 0 < ‖v‖^2 := sq_pos_of_pos positive
  have diff (s x : G) : u (s*x) - u x = ⟪ρ x⁻¹ (ρ s⁻¹ w - w), v⟫ / ‖v‖^2 := by
    simp only [u, ← sub_div, ← inner_sub_left, sub_sub_sub_cancel_right, mul_inv_rev, map_mul, map_sub]
    rfl
  refine ⟨u, by simp only [u, inv_one, map_one]; change ⟪w-w,v⟫ / _ = 0; simp, fun s hs x => ?_, ?_, fun x => ?_⟩
  · rw [diff, abs_div, abs_of_pos hn, div_le_one hn]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [LinearIsometryEquiv.norm_map, sq]
      exact mul_le_mul_of_nonneg_right (maximal s hs) (norm_nonneg _))
  · have hself : u s₀ = 1 := by
      change ⟪v,v⟫ / ‖v‖^2 = 1
      rw [real_inner_self_eq_norm_sq, div_self hn.ne']
    simpa only [hself, abs_one] using Finset.single_le_sum (fun s _ => abs_nonneg (u s)) hs₀
  · have hsum : (∑ s ∈ S, u (s*x)) - S.card * u x =
        ⟪ρ x⁻¹ (∑ s ∈ S, (ρ s⁻¹ w - w)), v⟫ / ‖v‖^2 := by
      calc
        _ = ∑ s ∈ S, (u (s*x) - u x) := by simp [Finset.sum_sub_distrib, nsmul_eq_mul]
        _ = _ := by simp only [diff, map_sum, sum_inner, Finset.sum_div]
    rw [hsum, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc
      _ ≤ ‖ρ x⁻¹ (∑ s ∈ S, (ρ s⁻¹ w - w))‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε * ‖v‖) * ‖v‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right defect (norm_nonneg _)
      _ = _ := by ring


/-- Permuting the group coordinates by left multiplication gives an isometric
representation on square-summable real functions. -/
noncomputable def regularHilbertAction (G : Type*) [Group G] :
    G →* (lp (fun _ : G => ℝ) 2) ≃ₗᵢ[ℝ] (lp (fun _ : G => ℝ) 2) := by
  let H := lp (fun _ : G => ℝ) 2
  let shift (g : G) (w : H) : H :=
    ⟨fun y => w (g⁻¹ * y), memℓp_gen <| (Equiv.mulLeft g⁻¹).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp w.2)⟩
  let act (g : G) : H ≃ₗᵢ[ℝ] H :=
    { toFun := shift g
      invFun := shift g⁻¹
      left_inv := fun w => by ext y; simp [shift]
      right_inv := fun w => by ext y; simp [shift]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun w => by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal)) <|
          (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖w i‖ ^ (2 : ENNReal).toReal) }
  exact
    { toFun := act
      map_one' := by ext w y; change w ((1 : G)⁻¹*y) = w y; simp
      map_mul' := fun g h => by
        ext w y
        change w ((g*h)⁻¹*y) = w (h⁻¹*(g⁻¹*y))
        simp [mul_assoc] }

private theorem displacement_pairing {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (x y : E) :
    (∑ s ∈ S, ⟪ρ s⁻¹ x - x, ρ s⁻¹ y - y⟫) = -2 * ⟪x, ∑ s ∈ S, (ρ s⁻¹ y - y)⟫ := by
  have flip (s : G) : ⟪ρ s⁻¹ x, y⟫ = ⟪x, ρ s y⟫ := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, map_inv]
    rfl
  have reindex : (∑ s ∈ S, ⟪x, ρ s y⟫) = ∑ s ∈ S, ⟪x, ρ s⁻¹ y⟫ := by
    apply Finset.sum_nbij' (·⁻¹) (·⁻¹) hsym hsym <;> simp
  simp only [inner_sub_left, inner_sub_right, LinearIsometryEquiv.inner_map_map,
    flip, inner_sum, Finset.sum_sub_distrib, reindex]
  ring

/-- Almost invariant vectors in a representation with no fixed vectors
give arbitrarily small harmonicity defect relative to a generator gradient.
The range of the averaging Laplacian is dense by the energy identity. -/
theorem exists_small_average_displacement {G E : Type*} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hne : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (fixed : ∀ x : E, (∀ s ∈ S, ρ s⁻¹ x = x) → x = 0)
    (almost : ∀ η : ℝ, 0 < η → ∃ x : E, 0 < ‖x‖ ∧
      ∀ s ∈ S, ‖ρ s⁻¹ x - x‖ ≤ η * ‖x‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ (y : E) (s₀ : G), s₀ ∈ S ∧ (∀ s ∈ S, ‖ρ s⁻¹ y - y‖ ≤ ‖ρ s₀⁻¹ y - y‖) ∧
      0 < ‖ρ s₀⁻¹ y - y‖ ∧ ‖∑ s ∈ S, (ρ s⁻¹ y - y)‖ ≤ ε * ‖ρ s₀⁻¹ y - y‖ := by
  classical
  let B : E →ₗ[ℝ] E := ∑ s ∈ S, ((ρ s⁻¹).toLinearEquiv.toLinearMap - LinearMap.id)
  have evalB (y : E) : B y = ∑ s ∈ S, (ρ s⁻¹ y - y) := by simp [B]
  have dense : DenseRange B := by
    change Dense (B.range : Set E)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    apply le_bot_iff.mp
    intro x hx
    apply fixed
    have hz : ⟪x, B x⟫ = 0 := B.range.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hx
    rw [evalB] at hz
    have he := displacement_pairing ρ S hsym x x
    simp only [real_inner_self_eq_norm_sq, hz, mul_zero] at he
    intro s hs
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp he s hs)))
  by_contra hbad
  have control (y : E) (s : G) (hs : s ∈ S) : ε * ‖ρ s⁻¹ y - y‖ ≤ ‖B y‖ := by
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun t => ‖ρ t⁻¹ y - y‖) hne
    by_cases h : 0 < ‖ρ a⁻¹ y - y‖
    · exact (mul_le_mul_of_nonneg_left (hmax s hs) hε.le).trans (le_of_not_ge fun H =>
        hbad ⟨y,a,ha,hmax,h,evalB y ▸ H⟩)
    · exact (mul_nonpos_of_nonneg_of_nonpos hε.le ((hmax s hs).trans (not_lt.mp h))).trans (norm_nonneg _)
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  obtain ⟨x,hx,hgrad⟩ := almost (ε / S.card) (div_pos hε hcard)
  have estimate (y : E) : - (2 * ε * ⟪x, B y⟫) ≤ ε * ‖x‖ * ‖B y‖ := by
    have hi (s : G) (hs : s ∈ S) : ε * ⟪ρ s⁻¹ x-x, ρ s⁻¹ y-y⟫ ≤
        (ε / S.card * ‖x‖) * ‖B y‖ := calc
      _ ≤ ε * (‖ρ s⁻¹ x-x‖ * ‖ρ s⁻¹ y-y‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm ..) hε.le
      _ = ‖ρ s⁻¹ x-x‖ * (ε * ‖ρ s⁻¹ y-y‖) := by ring
      _ ≤ _ := mul_le_mul (hgrad s hs) (control y s hs) (by positivity) (by positivity)
    have ht := Finset.sum_le_sum hi
    rw [← Finset.mul_sum, displacement_pairing ρ S hsym, ← evalB] at ht
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    field_simp [hcard.ne'] at ht
    nlinarith
  have bound (z : E) : -(2 * ε * ⟪x,z⟫) ≤ ε * ‖x‖ * ‖z‖ := by
    refine dense.induction_on (p := fun t => -(2 * ε * ⟪x,t⟫) ≤ ε * ‖x‖ * ‖t‖) z ?_ estimate
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hh := bound (-x)
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hh
  nlinarith [mul_pos hε (sq_pos_of_pos hx)]

private theorem regularHilbertAction_apply {G : Type*} [Group G] (g : G)
    (w : lp (fun _ : G => ℝ) 2) (y : G) : regularHilbertAction G g w y = w (g⁻¹*y) := rfl

private theorem regular_no_fixed_vectors {G : Type*} [Group G] [Infinite G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (w : lp (fun _ : G => ℝ) 2)
    (hw : ∀ s ∈ S, regularHilbertAction G s⁻¹ w = w) : w = 0 := by
  let P : Subgroup G :=
    { carrier := {g | regularHilbertAction G g w = w}
      one_mem' := by rw [Set.mem_ofPred_eq,map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change regularHilbertAction G (a*b) w = w
        rw [map_mul]
        change regularHilbertAction G a (regularHilbertAction G b w) = w
        rw [show regularHilbertAction G b w = w from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change regularHilbertAction G a⁻¹ w = w
        rw [map_inv]
        exact (regularHilbertAction G a).symm_apply_eq.mpr ha.symm }
  have htop : ⊤ ≤ P := by
    rw [← hgen, Subgroup.closure_le]
    intro s hs
    change s ∈ P
    simpa only [inv_inv] using P.inv_mem (show s⁻¹ ∈ P from hw s hs)
  have const (g : G) : w g = w 1 := by
    have h := htop (show g⁻¹ ∈ (⊤ : Subgroup G) from trivial)
    simpa only [regularHilbertAction_apply,inv_inv,mul_one] using
      congrArg (fun (v : lp (fun _ : G => ℝ) 2) => v 1) (show regularHilbertAction G g⁻¹ w = w from h)
  have hz : w 1 = 0 := by
    by_contra hn
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp w.2
    simp_rw [const] at h
    have : Finite G := Finite.of_summable_const (by positivity) h
    exact not_finite G
  ext y
  exact (const y).trans hz

private theorem regular_almost_invariant {G : Type*} [Group G] (S B D : Finset G)
    (hB : B.Nonempty) (hBD : B ⊆ D)
    (hSB : ∀ s ∈ S, ∀ x ∈ B, s⁻¹*x ∈ D) {η : ℝ} (hη : 0 < η)
    (hc : (D.card : ℝ) ≤ (1+η^2/4)*B.card) :
    ∃ w : lp (fun _ : G => ℝ) 2, 0 < ‖w‖ ∧
      ∀ s ∈ S, ‖regularHilbertAction G s⁻¹ w - w‖ ≤ η * ‖w‖ := by
  classical
  let W (T : Finset G) : lp (fun _ : G => ℝ) 2 := ∑ x ∈ T, lp.single 2 x 1
  have evalW (T : Finset G) (x : G) : W T x = if x ∈ T then 1 else 0 := by
    simp only [W, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  have pair (T U : Finset G) (h : T ⊆ U) : ⟪W T, W U⟫ = (T.card : ℝ) := by
    change ⟪∑ x ∈ T, lp.single 2 x 1, W U⟫ = _
    simp only [sum_inner,lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one, evalW]
    rw [Finset.sum_congr rfl (fun i hi => if_pos (h hi))]
    simp
  have size (T : Finset G) : ‖W T‖^2 = T.card := by
    rw [← real_inner_self_eq_norm_sq]
    exact pair _ _ fun _ h => h
  have hpos : 0 < ‖W B‖ := by
    have h : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
    nlinarith [size B, norm_nonneg (W B)]
  refine ⟨W B,hpos, fun s hs => ?_⟩
  let T := B.image (s⁻¹*·)
  have hTD : T ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hSB s hs x hx
  have hsize : T.card = B.card := Finset.card_image_of_injective _ (mul_right_injective s⁻¹)
  have hshift : regularHilbertAction G s⁻¹ (W B) = W T := by
    ext y
    simp only [regularHilbertAction_apply, inv_inv, evalW]
    have he : y ∈ T ↔ s*y ∈ B := by
      constructor
      · rintro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        simpa using hx
      · intro hy
        exact Finset.mem_image.mpr ⟨s*y,hy,by simp⟩
    simp only [he]
  have distBound (A : Finset G) (hA : A ⊆ D) (hsizeA : A.card = B.card) :
      ‖W A - W D‖ ≤ η * ‖W B‖ / 2 := by
    have he := norm_sub_sq_real (W A) (W D)
    rw [size,size,pair A D hA,hsizeA] at he
    have hsq : ‖W A - W D‖ ^ 2 ≤ (η * ‖W B‖ / 2)^2 := by
      rw [div_pow, mul_pow, size]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hshift]
  calc
    _ ≤ ‖W T - W D‖ + ‖W B - W D‖ := by simpa only [dist_eq_norm] using dist_triangle_right (W T) (W B) (W D)
    _ ≤ _ := by linarith [distBound T hTD hsize, distBound B hBD rfl]

open Filter Topology in
/-- An infinite group of polynomial growth admits a nonconstant Lipschitz
harmonic function for each finite symmetric generating set. -/
theorem nonconstant_lipschitz_harmonic [Infinite G] {d : ℕ} (hg : GrowthAtMost G d)
    (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ f : lipschitzHarmonic S, ∃ x y, f.val x ≠ f.val y := by
  classical
  have hne : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.coe_empty, Subgroup.closure_empty] at hgen
    exact bot_ne_top hgen
  have almost (η : ℝ) (hη : 0 < η) : ∃ w : lp (fun _ : G => ℝ) 2, 0 < ‖w‖ ∧
      ∀ s ∈ S, ‖regularHilbertAction G s⁻¹ w - w‖ ≤ η * ‖w‖ := by
    obtain ⟨r,_,hr⟩ := arbitrarily_small_relative_boundary hg S.finite_toSet
      (show 0 < η^2/4 by positivity) 0
    have card (k : ℕ) : (ballFinset S k).card = GrowthFunction (S : Set G) k :=
      (Set.ncard_eq_toFinset_card _ (cayleyBall_finite S.finite_toSet _)).symm
    apply regular_almost_invariant S (ballFinset S r) (ballFinset S (r+1))
      ⟨1,mem_ballFinset.mpr (one_mem_cayleyBall ..)⟩
    · exact fun x hx => mem_ballFinset.mpr (cayleyBall_monotone _ (by omega) (mem_ballFinset.mp hx))
    · intro s hs x hx
      apply mem_ballFinset.mpr
      simpa only [Nat.add_comm 1 r] using cayleyBall_mul (S : Set G)
        (mem_cayleyBall_one_of_mem (hsym s hs)) (mem_ballFinset.mp hx)
    · exact hη
    · simpa only [card] using hr
  have approx (n : ℕ) := exists_small_average_displacement (regularHilbertAction G) S hne hsym
    (regular_no_fixed_vectors S hgen) almost (1/((n:ℝ)+1)) (by positivity)
  choose w s hs hm hp hd using approx
  choose f hf using fun n => approximate_harmonic_of_displacement (regularHilbertAction G)
    S (w n) (s n) (hs n) _ (hm n) (hp n) (hd n)
  apply harmonic_of_approximate S hsym hgen f (fun n => (hf n).1) (fun n => (hf n).2.1)
    (fun n => (hf n).2.2.1)
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).2.2.2 x)
    tendsto_one_div_add_atTop_nhds_zero_nat

end HarmonicExistence


private theorem ball_card_eq_growth (S : Finset G) (n : ℕ) :
    (ballFinset S n).card = GrowthFunction (S : Set G) n :=
  (Set.ncard_eq_toFinset_card _ (cayleyBall_finite S.finite_toSet n)).symm

/-- Change the order of summation over a family of translated balls.
Each vertex contributes precisely once per ball containing it. -/
private theorem center_sum_by_vertex [DecidableEq G] (C B D : Finset G) (h : ∀ c ∈ C, ∀ x ∈ B, c*x ∈ D)
    (f : G → ℝ) :
    (∑ c ∈ C, ∑ x ∈ B, f (c*x)) =
      ∑ y ∈ D, ((C.filter fun c => c⁻¹*y ∈ B).card : ℝ) * f y := by
  classical
  have row (c : G) (hc : c ∈ C) :
      (∑ x ∈ B, f (c*x)) = ∑ y ∈ D, if c⁻¹*y ∈ B then f y else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (fun _ _ _ _ he => mul_left_cancel he)]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨h c hc x hx,by simpa⟩
    · intro hy
      exact Finset.mem_image.mpr ⟨c⁻¹*y,(Finset.mem_filter.mp hy).2,by simp⟩
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem generator_energy_eq {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (f : G → ℝ) (x : G) : (∑ s ∈ ballFinset S 1, (f (x*s)-f x)^2) =
      ∑ s ∈ S, (f (x*s)-f x)^2 := by
  classical
  have he : ballFinset S 1 = insert 1 S := by
    ext y
    constructor
    · intro hy
      obtain ⟨l,hlen,hl,rfl⟩ := mem_ballFinset.mp hy
      cases l with
      | nil => simp
      | cons s l =>
        have hem : l = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
        subst l
        have hh := hl s (by simp)
        have hs := hh.elim id (fun hi => by simpa using hsym _ hi)
        simpa using (show s = 1 ∨ s ∈ S from Or.inr hs)
    · intro hy
      rcases Finset.mem_insert.mp hy with rfl | hs
      · exact mem_ballFinset.mpr (one_mem_cayleyBall ..)
      · exact mem_ballFinset.mpr (mem_cayleyBall_one_of_mem hs)
  rw [he]
  by_cases h1 : 1 ∈ S
  · rw [Finset.insert_eq_of_mem h1]
  · simp [Finset.sum_insert h1]

/-- At two separated scales, functions with zero average on every covering
ball have their large-ball mass controlled by the edge energy. The number
of centers and the overlap both come from disjoint smaller balls. -/
theorem packing_poincare_average_kernel (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (R r : ℕ) (hsep : 6*r ≤ R) :
    ∃ C : Finset G, C.card * GrowthFunction (S : Set G) r ≤ GrowthFunction (S : Set G) (R+r) ∧
    ∀ f : G → ℝ, (∀ c ∈ C, ∑ x ∈ ballFinset S (2*r), f (c*x) = 0) →
      2 * (GrowthFunction (S : Set G) (2*r) : ℝ) * GrowthFunction (S : Set G) r *
        (∑ x ∈ ballFinset S R, (f x)^2) ≤
      (GrowthFunction (S : Set G) (4*r) : ℝ) * (4*(r:ℝ))^2 * GrowthFunction (S : Set G) (7*r) *
        ∑ x ∈ ballFinset S (2*R), ∑ s ∈ S, (f (x*s)-f x)^2 := by
  classical
  obtain ⟨C,hC,cover,pack⟩ := cayley_packing_cover S R r
  refine ⟨C,pack C (fun _ h => h) 1 R (fun c hc => by simpa using hC hc),fun f hz => ?_⟩
  let E (y : G) := ∑ s ∈ S, (f (y*s)-f y)^2
  let V (k : ℕ) : ℝ := GrowthFunction (S : Set G) k
  have incl (k : ℕ) (hk : k ≤ R) (c : G) (hc : c ∈ C) (x : G) (hx : x ∈ ballFinset S k) :
      c*x ∈ ballFinset S (2*R) := mem_ballFinset.mpr
    (cayleyBall_monotone _ (by omega : R+k ≤ 2*R)
      (cayleyBall_mul _ (mem_ballFinset.mp (hC hc)) (mem_ballFinset.mp hx)))
  have mass : (∑ y ∈ ballFinset S R, (f y)^2) ≤ ∑ c ∈ C, ∑ x ∈ ballFinset S (2*r), (f (c*x))^2 := by
    rw [center_sum_by_vertex C _ _ (incl (2*r) (by omega)) (fun y => (f y)^2)]
    calc
      _ ≤ ∑ y ∈ ballFinset S R, ((C.filter (fun c => c⁻¹*y ∈ ballFinset S (2*r))).card : ℝ)*(f y)^2 := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨c,hc,hm⟩ := cover y hy
        have hp : 1 ≤ (C.filter (fun c => c⁻¹*y ∈ ballFinset S (2*r))).card :=
          Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hm⟩⟩
        exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hp)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => mem_ballFinset.mpr
        (cayleyBall_monotone _ (by omega : R ≤ 2*R) (mem_ballFinset.mp hy))) (fun _ _ _ => by positivity)
  have overlap : V r * (∑ c ∈ C, ∑ x ∈ ballFinset S (6*r), E (c*x)) ≤
      V (7*r) * ∑ y ∈ ballFinset S (2*R), E y := by
    rw [center_sum_by_vertex C _ _ (incl (6*r) hsep) E,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    let D := C.filter (fun c => c⁻¹*y ∈ ballFinset S (6*r))
    have hr := pack D (Finset.filter_subset ..) y (6*r) fun c hc => by
      simpa only [mul_inv_rev,inv_inv] using mem_ballFinset.mpr
        (cayleyBall_inv (S : Set G) (mem_ballFinset.mp (Finset.mem_filter.mp hc).2))
    change V r * (D.card * E y) ≤ _
    rw [← mul_assoc, mul_comm (V r)]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change (D.card : ℝ) * (GrowthFunction (S : Set G) r : ℝ) ≤ (GrowthFunction (S : Set G) (7*r) : ℝ)
    rw [show 7*r = 6*r+r by omega]
    exact_mod_cast hr
  have localBound (c : G) (hc : c ∈ C) :
      2 * V (2*r) * (∑ x ∈ ballFinset S (2*r), (f (c*x))^2) ≤
      V (4*r) * (4*(r:ℝ))^2 * ∑ x ∈ ballFinset S (6*r), E (c*x) := by
    have hp := discrete_poincare S (2*r) (fun y => f (c*y))
    simpa only [hz c hc, zero_div, sub_zero, ball_card_eq_growth, Nat.cast_mul, Nat.cast_ofNat,
      show 2*(2*r) = 4*r by omega, show 3*(2*r) = 6*r by omega,
      show 2*(2*(r:ℝ)) = 4*r by ring, ← mul_assoc c, generator_energy_eq hsym, V,E] using hp
  have hs := Finset.sum_le_sum localBound
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hv (k : ℕ) : 0 ≤ V k := Nat.cast_nonneg _
  change 2*V (2*r)*V r*_ ≤ V (4*r)*(4*(r:ℝ))^2*V (7*r)*_
  calc
    _ = V r * (2*V (2*r) * (∑ y ∈ ballFinset S R, (f y)^2)) := by ring
    _ ≤ V r * (V (4*r)*(4*(r:ℝ))^2 * ∑ c ∈ C, ∑ x ∈ ballFinset S (6*r), E (c*x)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left mass (by positivity)).trans hs) (hv r)
    _ = (V (4*r)*(4*(r:ℝ))^2) * (V r * ∑ c ∈ C, ∑ x ∈ ballFinset S (6*r), E (c*x)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (V (4*r)*(4*(r:ℝ))^2)]
      exact mul_le_mul_of_nonneg_left overlap (mul_nonneg (hv _) (sq_nonneg _))

private theorem sum_ball_inv (S : Finset G) (k : ℕ) (f : G → ℝ) :
    (∑ x ∈ ballFinset S k, f x⁻¹) = ∑ x ∈ ballFinset S k, f x := by
  have h (x : G) (hx : x ∈ ballFinset S k) := mem_ballFinset.mpr (cayleyBall_inv _ (mem_ballFinset.mp hx))
  apply Finset.sum_nbij' (·⁻¹) (·⁻¹) h h <;> simp

/-- A harmonic function of controlled quadratic growth, whose means vanish
on the covering balls, vanishes on the central ball. -/
theorem injectivity_of_cover_means (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (R r : ℕ) (hR : 0 < R) (hsep : 6*r ≤ R)
    (M K : ℝ) (hM : 0 ≤ M)
    (small : (GrowthFunction (S : Set G) (7*r) : ℝ) ≤ M * GrowthFunction (S : Set G) r)
    (absorb : M^2 * (4*(r:ℝ))^2 * S.card * K < 2*(2*(R:ℝ))^2) :
    ∃ C : Finset G, C.card * GrowthFunction (S : Set G) r ≤ GrowthFunction (S : Set G) (R+r) ∧
      ∀ f : lipschitzHarmonic S, (∀ c ∈ C, ∑ x ∈ ballFinset S (2*r), f.val ((c*x)⁻¹) = 0) →
      (∑ x ∈ ballFinset S (16*R), (f.val x)^2) ≤ K * ∑ x ∈ ballFinset S R, (f.val x)^2 →
      (∑ x ∈ ballFinset S R, (f.val x)^2) = 0 := by
  classical
  obtain ⟨C,hc,hP⟩ := packing_poincare_average_kernel S hsym R r hsep
  refine ⟨C,hc,fun f hz hg => ?_⟩
  let E (y : G) := ∑ s ∈ S, (f.val (s*y)-f.val y)^2
  let Q (k : ℕ) := ∑ x ∈ ballFinset S k, (f.val x)^2
  let V (k : ℕ) : ℝ := GrowthFunction (S : Set G) k
  have hm {i j : ℕ} (h : i ≤ j) : V i ≤ V j := by
    dsimp [V]
    exact_mod_cast Set.ncard_le_ncard (cayleyBall_monotone (S : Set G) h) (cayleyBall_finite S.finite_toSet _)
  have hv (k : ℕ) : 0 < V k := by
    dsimp [V]
    exact_mod_cast (Set.ncard_pos (cayleyBall_finite S.finite_toSet k)).mpr ⟨1,one_mem_cayleyBall ..⟩
  have edges (y : G) : (∑ s ∈ S, (f.val ((y*s)⁻¹)-f.val y⁻¹)^2) = E y⁻¹ := by
    simp only [mul_inv_rev]
    apply Finset.sum_nbij' (·⁻¹) (·⁻¹) hsym hsym <;> simp
  have p := hP (fun x => f.val x⁻¹) hz
  simp only [edges, sum_ball_inv S _ E, sum_ball_inv S R (fun x => (f.val x)^2)] at p
  have p' : 2 * V (2*r) * V r * Q R ≤ V (4*r) * (4*(r:ℝ))^2 * V (7*r) *
      ∑ y ∈ ballFinset S (2*R), E y := p
  have h4 : V (4*r) ≤ M * V (2*r) := (hm (by omega : 4*r ≤ 7*r)).trans
    (small.trans (mul_le_mul_of_nonneg_left (hm (by omega : r ≤ 2*r)) hM))
  have h7 : V (7*r) ≤ M * V r := small
  have hp : 2 * Q R ≤ M^2 * (4*(r:ℝ))^2 * ∑ y ∈ ballFinset S (2*R), E y := by
    apply le_of_mul_le_mul_left (a := V (2*r)*V r) _ (mul_pos (hv _) (hv _))
    calc
      _ = 2*V (2*r)*V r*Q R := by ring
      _ ≤ _ := p'
      _ ≤ (M*V (2*r))*(4*(r:ℝ))^2*(M*V r)*∑ y ∈ ballFinset S (2*R), E y := by
        have he : 0 ≤ ∑ y ∈ ballFinset S (2*R), E y := Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        gcongr
      _ = _ := by ring
  have hcac := cayley_caccioppoli S hsym hgen f.val f.2.1 (2*R)
  have grow : Q (2*(2*R)+1) ≤ K * Q R :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => mem_ballFinset.mpr
      (cayleyBall_monotone _ (by omega : 2*(2*R)+1 ≤ 16*R) (mem_ballFinset.mp hx)))
      (fun _ _ _ => sq_nonneg _)).trans hg
  have hcac' : (2*(R:ℝ))^2 * (∑ y ∈ ballFinset S (2*R), E y) ≤ (S.card : ℝ) * (K * Q R) :=
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcac :
      (2*(R:ℝ))^2 * (∑ y ∈ ballFinset S (2*R), E y) ≤ (S.card : ℝ) * Q (2*(2*R)+1)) |>.trans
      (mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg _))
  by_contra hn
  have pos : 0 < Q R := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hn)
  have h := mul_lt_mul_of_pos_right absorb pos
  have h1 := mul_le_mul_of_nonneg_left hp (sq_nonneg (2*(R:ℝ)))
  have h2 := mul_le_mul_of_nonneg_left hcac' (mul_nonneg (sq_nonneg M) (sq_nonneg (4*(r:ℝ))))
  linarith

/-- Apply the paired scale lemma to log volume plus normalized log determinant.
Both individual increments are nonnegative, so each inherits the joint bound. -/
theorem paired_volume_gram_scales (V Q : ℕ → ℝ) (vpos : ∀ n, 0 < V n)
    (vm : Monotone V) (N : ℕ) (qpos : ∀ n ≥ N, 0 < Q n)
    (qm : ∀ i ≥ N, ∀ j ≥ i, Q i ≤ Q j) (k : ℕ) (hk : 0 < k)
    (d : ℕ) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (vub : ∀ n, V n ≤ C * ((16:ℝ)^n)^d)
    (qub : ∀ n, Q n ≤ D * ((16:ℝ)^n)^((d+2)*k))
    (a : ℝ) (ha : 3*((2*(d:ℝ)+2)*Real.log 16) < a) (w : ℕ) (hw : 0 < w) :
    ∃ i ≥ N, ∃ j, i+w < j ∧ j < i+3*w ∧
      V (j+1) ≤ Real.exp (w*a)*V i ∧ V (i+1) ≤ Real.exp a * V i ∧
      Q (j+1) ≤ (Real.exp a)^k * Q j := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let h (i : ℕ) := Real.log (V (N+i)) + Real.log (Q (N+i))/(k:ℝ)
  have vmono {i j : ℕ} (hij : i ≤ j) : Real.log (V i) ≤ Real.log (V j) :=
    Real.log_le_log (vpos _) (vm hij)
  have qmono {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) : Real.log (Q i) ≤ Real.log (Q j) :=
    Real.log_le_log (qpos i hi) (qm i hi j hij)
  have hh : Monotone h := fun i j hij => add_le_add (vmono (by omega))
    (div_le_div_of_nonneg_right (qmono (by omega) (by omega)) hk'.le)
  let slope := (2*(d:ℝ)+2)*Real.log 16
  have ub (i : ℕ) : h i ≤ (Real.log C + Real.log D / k + slope*N) + slope*i := by
    have hv := Real.log_le_log (vpos _) (vub (N+i))
    have hq := Real.log_le_log (qpos (N+i) (by omega)) (qub (N+i))
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow] at hv
    rw [Real.log_mul hD.ne' (by positivity), Real.log_pow, Real.log_pow] at hq
    have hq' := div_le_div_of_nonneg_right hq hk'.le
    dsimp [h,slope]
    push_cast at hv hq' ⊢
    calc
      _ ≤ _ := add_le_add hv hq'
      _ = _ := by field_simp; ring
  obtain ⟨i,_,j,hij,hji,hl,hi,hj⟩ := paired_good_scales h hh _ slope a ub ha w 0 hw
  have volume (i j : ℕ) (hij : i ≤ j) (b : ℝ) (hb : h j - h i < b) :
      V (N+j) ≤ Real.exp b * V (N+i) := by
    have hq := div_le_div_of_nonneg_right (qmono (i := N+i) (j := N+j) (by omega) (by omega)) hk'.le
    dsimp [h] at hb
    have hlog : Real.log (V (N+j)) ≤ b + Real.log (V (N+i)) := by linarith
    simpa only [Real.exp_log (vpos _), Real.exp_add] using Real.exp_le_exp.mpr hlog
  refine ⟨N+i,by omega,N+j,by omega,by omega,?_,?_,?_⟩
  · exact volume i (j+1) (by omega) _ hl
  · exact volume i (i+1) (by omega) _ hi
  · have hv := vmono (i := N+j) (j := N+(j+1)) (by omega)
    dsimp [h] at hj
    have hr : (Real.log (Q (N+(j+1))) - Real.log (Q (N+j)))/(k:ℝ) ≤ a := by
      rw [sub_div]; linarith
    have hb := (div_le_iff₀ hk').mp hr
    have hlog : Real.log (Q (N+(j+1))) ≤ k*a + Real.log (Q (N+j)) := by linarith
    simpa only [Real.exp_log (qpos (N+(j+1)) (by omega)), Real.exp_log (qpos (N+j) (by omega)), Real.exp_add, Real.exp_nat_mul, Nat.add_assoc] using
      Real.exp_le_exp.mpr hlog

section GramForms
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
/-- Simultaneously normalize two positive quadratic forms with the second
dominating the first. The determinant ratio is the product of the resulting
weights, each of which is at least one. -/
theorem relative_gram_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hBA : (B-A).PosSemidef) :
    ∃ (P : (Matrix ι ι ℝ)ˣ) (a : ι → ℝ), (∀ i, 1 ≤ a i) ∧
      (P.val)ᴴ * A * P.val = 1 ∧ (P.val)ᴴ * B * P.val = diagonal a ∧
      B.det = A.det * ∏ i, a i := by
  classical
  obtain ⟨U,hU,hfac⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  obtain ⟨u,rfl⟩ := hU
  let T := (↑u⁻¹ : Matrix ι ι ℝ)
  have normal : Tᴴ * A * T = 1 := by
    rw [hfac, ← Matrix.star_eq_conjTranspose, mul_assoc, mul_assoc]
    dsimp only [T]
    simp [← star_mul]
  let C := Tᴴ * (B-A) * T
  have hC : C.PosSemidef := hBA.conjTranspose_mul_mul_same T
  let O := hC.isHermitian.eigenvectorUnitary
  let P := u⁻¹ * Unitary.toUnits O
  let a (i : ι) := 1+hC.isHermitian.eigenvalues i
  have diag : (O.val)ᴴ * C * O.val = diagonal hC.isHermitian.eigenvalues := by
    exact hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have pval : P.val = T * O.val := rfl
  have normP : (P.val)ᴴ * A * P.val = 1 := by
    rw [pval,conjTranspose_mul]
    calc
      _ = O.valᴴ * (Tᴴ * A * T) * O.val := by simp only [mul_assoc]
      _ = _ := by rw [normal,mul_one,← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have diffP : (P.val)ᴴ * (B-A) * P.val = diagonal hC.isHermitian.eigenvalues := by
    rw [pval, conjTranspose_mul]
    simpa only [C,mul_assoc] using diag
  have normB : (P.val)ᴴ * B * P.val = diagonal a := by
    rw [mul_sub, sub_mul,normP] at diffP
    rw [sub_eq_iff_eq_add.mp diffP]
    ext i j
    by_cases h : i = j
    · subst j; simp [a, add_comm]
    · simp [h]
  refine ⟨P,a,fun i => by dsimp [a]; linarith [hC.eigenvalues_nonneg i],normP,normB,?_⟩
  have h₁ := congrArg Matrix.det normP
  have h₂ := congrArg Matrix.det normB
  simp only [det_mul, det_conjTranspose, star_trivial, det_one, det_diagonal] at h₁ h₂
  calc
    B.det = (P.val.det * A.det * P.val.det)*B.det := by rw [h₁,one_mul]
    _ = A.det * (P.val.det * B.det * P.val.det) := by ring
    _ = _ := by rw [h₂]

/-- Gram matrix of a finite family of functions restricted to a finite set. -/
noncomputable def sampleGram {ι X : Type*} (f : ι → X → ℝ) (S : Finset X) :
    Matrix ι ι ℝ := Matrix.of fun i j => ∑ x ∈ S, f i x * f j x

private theorem sampleGram_symm {ι X : Type*} (f : ι → X → ℝ) (S : Finset X) :
    (sampleGram f S).IsHermitian := by
  ext i j
  simp [sampleGram, Matrix.conjTranspose_apply, mul_comm]

private theorem sampleGram_eval {ι X : Type*} [Fintype ι] (f : ι → X → ℝ)
    (S : Finset X) (c : ι → ℝ) :
    c ⬝ᵥ ((sampleGram f S) *ᵥ c) = ∑ x ∈ S, (∑ i, c i * f i x)^2 := by
  simp only [sampleGram, dotProduct, Matrix.mulVec, Matrix.of_apply]
  trans ∑ i, ∑ x ∈ S, ∑ j, (c i * f i x) * (c j * f j x)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [sq,Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem sampleGram_nested {ι X : Type*} [Fintype ι] (f : ι → X → ℝ)
    {S T : Finset X} (h : S ⊆ T) : (sampleGram f T - sampleGram f S).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((sampleGram_symm f T).sub (sampleGram_symm f S))
  intro c
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sampleGram_eval, sub_nonneg]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

private theorem sampleGram_positive {ι X : Type*} [Fintype ι] (f : ι → X → ℝ)
    (S : Finset X) (h : ∀ c : ι → ℝ, c ≠ 0 → 0 < ∑ x ∈ S, (∑ i, c i * f i x)^2) :
    (sampleGram f S).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (sampleGram_symm f S)
  simpa only [star_trivial, sampleGram_eval] using h

/-- At a scale with bounded determinant ratio, injectivity on all vectors
with small quadratic growth already bounds half of the total dimension. -/
theorem dimension_bound_of_gram_means {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hBA : (B-A).PosSemidef)
    (M : ℝ) (hM : 1 < M) (hd : B.det ≤ M^Fintype.card ι * A.det)
    (L : (ι → ℝ) →ₗ[ℝ] (J → ℝ))
    (hk : ∀ x : ι → ℝ, L x = 0 → x ⬝ᵥ (B *ᵥ x) ≤ M^2 * (x ⬝ᵥ (A *ᵥ x)) → x = 0) :
    Fintype.card ι ≤ 2 * Fintype.card J := by
  classical
  obtain ⟨P,a,ha,h₁,h₂,he⟩ := relative_gram_diagonalization A B hA hBA
  rw [he,mul_comm A.det] at hd
  obtain ⟨good,hgood,hquad⟩ := half_dimension_of_determinant_bound a ha hM
    (le_of_mul_le_mul_right hd hA.det_pos)
  let I : (good → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w i => if h : i ∈ good then w ⟨i,h⟩ else 0
      map_add' := fun x y => by ext i; by_cases hi : i ∈ good <;> simp [hi]
      map_smul' := fun r x => by ext i; by_cases hi : i ∈ good <;> simp [hi] }
  let N := L.comp (P.val.mulVecLin.comp I)
  have congrQ (F : Matrix ι ι ℝ) (v : ι → ℝ) :
      (P.val *ᵥ v) ⬝ᵥ (F *ᵥ (P.val *ᵥ v)) = v ⬝ᵥ ((P.valᴴ * F * P.val) *ᵥ v) := by
    simp only [← mulVec_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
      dotProduct_mulVec v P.valᵀ, vecMul_transpose]
  have hinj : Function.Injective N := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    let v := I w
    have hv := hquad v (by intro i hi; simp [v,I,hi])
    have hs : (P.val *ᵥ v) ⬝ᵥ (B *ᵥ (P.val *ᵥ v)) ≤ M^2 * ((P.val *ᵥ v) ⬝ᵥ (A *ᵥ (P.val *ᵥ v))) := by
      rw [congrQ,congrQ,h₁,h₂,one_mulVec]
      simpa only [dotProduct, mulVec_diagonal, sq, mul_left_comm, mul_assoc] using hv
    have zero : P.val *ᵥ v = 0 := hk _ hw hs
    have zv : v = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit)
      (by simpa only [mulVec_zero] using zero)
    ext i
    simpa [v,I,i.property] using congrFun zv i
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim
  omega

end GramForms

open Matrix in
/-- The space of Lipschitz harmonic functions on a group of polynomial growth
is finite dimensional. The bound on the number of independent functions
depends only on the exponent and the number of generators. -/
theorem finite_lipschitz_harmonic {d : ℕ} (hg : GrowthAtMost G d)
    (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    Module.Finite ℝ (lipschitzHarmonic S) := by
  classical
  let a := 3*((2*(d:ℝ)+2)*Real.log 16)+1
  let M := Real.exp a
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 1 < M := Real.one_lt_exp_iff.mpr ha
  obtain ⟨w,hw⟩ := exists_nat_gt (M^2 * 16 * S.card * M^2 + 6)
  have hwpos : 0 < w := by
    exact_mod_cast (show (0:ℝ) < w by linarith [show 0 ≤ M^2*16*S.card*M^2 by positivity])
  let k := 2 * ⌈Real.exp (w*a)⌉₊ + 1
  have hk : 0 < k := Nat.succ_pos _
  by_contra hn
  have hRank := le_of_not_gt (mt Module.rank_lt_aleph0_iff.mp hn)
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_rank ((show (k : Cardinal) < Cardinal.aleph0 from Cardinal.natCast_lt_aleph0).le.trans hRank)
  let F := Fintype.linearCombination ℝ f
  let L := (lipschitzHarmonic S).subtype.comp F
  have inj : Function.Injective L := Subtype.val_injective.comp hf.fintypeLinearCombination_injective
  let FF (i : Fin k) := (f i).val
  have ev (v : Fin k → ℝ) (x : G) : L v x = ∑ i, v i * FF i x := by
    simp [L,F,FF,Fintype.linearCombination_apply, Finset.sum_apply]
  let Gram (r : ℕ) := sampleGram FF (ballFinset S r)
  let V (r : ℕ) : ℝ := GrowthFunction (S : Set G) r
  have vp (r : ℕ) : 0 < V r := by
    dsimp [V]
    exact_mod_cast (Set.ncard_pos (cayleyBall_finite S.finite_toSet r)).mpr ⟨1,one_mem_cayleyBall ..⟩
  have vm : Monotone V := fun i j hij => Nat.cast_le.mpr
    (Set.ncard_le_ncard (cayleyBall_monotone _ hij) (cayleyBall_finite S.finite_toSet _))
  have nested {r t : ℕ} (h : r ≤ t) : (Gram t-Gram r).PosSemidef :=
    sampleGram_nested FF fun _ hx => mem_ballFinset.mpr (cayleyBall_monotone _ h (mem_ballFinset.mp hx))
  obtain ⟨N,hN⟩ := eventually_ball_form_positive S hgen L.range
  have positive (r : ℕ) (hr : N ≤ r) : (Gram r).PosDef := by
    apply sampleGram_positive
    intro v hv
    have hh := hN r hr (L.rangeRestrict v) (by
      intro h
      apply hv
      apply inj
      rw [map_zero]
      exact congrArg Subtype.val h)
    change 0 < ∑ x ∈ ballFinset S r, (L v x)^2 at hh
    simpa only [ev] using hh
  have monoDet {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) : (Gram i).det ≤ (Gram j).det := by
    obtain ⟨_,b,hb,_,_,he⟩ := relative_gram_diagonalization _ _ (positive i hi) (nested hij)
    rw [he]
    exact le_mul_of_one_le_right (positive i hi).det_pos.le (Finset.one_le_prod fun i _ => hb i)
  obtain ⟨D,hD,hd⟩ := ball_gram_determinant_growth hg S hsym f
  obtain ⟨C,hC,hv⟩ := hg (S : Set G) S.finite_toSet
  let radius (i : ℕ) := 16^i
  have rp (i : ℕ) : 0 < radius i := pow_pos (by decide) _
  have rm : Monotone radius := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have rbig (i : ℕ) : i ≤ radius i := (Nat.lt_pow_self (by decide : 1 < 16)).le
  obtain ⟨i,hi,j,hij,_,hvol,hlocal,hdet⟩ := paired_volume_gram_scales
    (fun i => V (radius i)) (fun i => (Gram (radius i)).det) (fun i => vp _) (vm.comp rm) N
    (fun i hi => (positive _ (hi.trans (rbig i))).det_pos)
    (fun i hi _ hij => monoDet (hi.trans (rbig i)) (rm hij)) k hk d C D hC hD
    (fun i => by simpa [radius,V] using hv (radius i) (rp i))
    (fun i => by simpa [Gram,FF,sampleGram,radius] using
      (le_abs_self _).trans (hd (radius i) (rp i)))
    a (by dsimp [a]; linarith) w hwpos
  let r := radius i
  let R := radius j
  have rs (m : ℕ) : radius (m+1) = 16*radius m := pow_succ' ..
  have sep : w*r ≤ R := calc
    w*r ≤ radius w * r := Nat.mul_le_mul_right _ (rbig w)
    _ = radius (i+w) := by simp [radius,r,pow_add,mul_comm]
    _ ≤ R := rm (by omega)
  have w6 : 6 ≤ w := by
    exact_mod_cast (show (6:ℝ) ≤ w by linarith [show 0 ≤ M^2*16*S.card*M^2 by positivity])
  have hsep : 6*r ≤ R := (Nat.mul_le_mul_right _ w6).trans sep
  have absor : M^2*(4*(r:ℝ))^2*S.card*M^2 < 2*(2*(R:ℝ))^2 := by
    have h1 : M^2*16*S.card*M^2 < w := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos (Nat.cast_pos.mpr (rp i)))
    have h3 : (w:ℝ)*r ≤ R := by exact_mod_cast sep
    have h4 : (r:ℝ) ≤ R := by exact_mod_cast rm (by omega : i ≤ j)
    have h5 := mul_le_mul h3 h4 (Nat.cast_nonneg r) (Nat.cast_nonneg R)
    nlinarith [sq_nonneg (R:ℝ)]
  have loc : V (7*r) ≤ M * V r := (vm (by rw [rs]; change 7*r ≤ 16*r; omega)).trans hlocal
  obtain ⟨J,hcard,hnull⟩ := injectivity_of_cover_means S hsym hgen R r (rp j) hsep M (M^2)
    (Real.exp_pos _).le loc absor
  have cardBound : (J.card : ℝ) ≤ Real.exp (w*a) := by
    apply le_of_mul_le_mul_right _ (vp r)
    exact (show (J.card:ℝ)*V r ≤ V (R+r) by dsimp [V]; exact_mod_cast hcard).trans
      ((vm (by rw [rs]; change R+r ≤ 16*R; have := rm (by omega : i ≤ j); omega)).trans hvol)
  let avg : (Fin k → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v c => ∑ x ∈ ballFinset S (2*r), L v ((c.val*x)⁻¹)
      map_add' := fun v z => by ext c; simp [Finset.sum_add_distrib]
      map_smul' := fun t v => by ext c; simp [Finset.mul_sum] }
  have quad (m : ℕ) (v : Fin k → ℝ) :
      v ⬝ᵥ (Gram m *ᵥ v) = ∑ x ∈ ballFinset S m, (L v x)^2 := by
    simp only [Gram, sampleGram_eval, ev]
  have hRA : N ≤ R := (hi.trans (by omega : i ≤ j)).trans (rbig j)
  have dim := dimension_bound_of_gram_means (Gram R) (Gram (16*R)) (positive R hRA)
    (nested (by omega)) M hM (by simpa only [rs,Fintype.card_fin] using hdet) avg (by
      intro v havg hquad
      rw [quad,quad] at hquad
      have hz := hnull (F v) (fun c hc => congrFun havg ⟨c,hc⟩) hquad
      by_contra hv
      have hp := (positive R hRA).dotProduct_mulVec_pos hv
      simp only [star_trivial,quad] at hp
      exact hp.ne' hz)
  simp only [Fintype.card_fin,Fintype.card_coe] at dim
  have hcard' : J.card ≤ ⌈Real.exp (w*a)⌉₊ := by exact_mod_cast cardBound.trans (Nat.le_ceil _)
  dsimp [k] at dim
  omega

/-- It suffices to treat a complex matrix group containing a pair of
eigenvalues with nontorsion ratio. Dimension induction handles proper
invariant subspaces; irreducible groups with only torsion ratios have
either an infinite determinant image or finite image. -/
theorem linear_quotient_of_mixed_eigenvalues
    (mixed : ∀ (n : ℕ) (A : Type) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∀ ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ → ∀ g : A, ∀ z ∈ (ρ g).val.charpoly.roots,
        ∀ w ∈ (ρ g).val.charpoly.roots, ¬ IsOfFinOrder (z/w) → HasVirtualIntegerQuotient A) :
    ∀ (n : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)), Group.FG L →
      Infinite L → HasPolynomialGrowth L → HasVirtualIntegerQuotient L := by
  classical
  have step (n : ℕ) : ∀ (A : Type) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∀ ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ → HasVirtualIntegerQuotient A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A _ _ _ hg ρ faith
      let π : Representation ℂ A (Fin n → ℂ) :=
        Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ)
      have hπ : Function.Injective π := Matrix.toLinAlgEquiv'.injective.comp
        (Units.val_injective.comp faith)
      by_cases hred : ∃ W : Subrepresentation π, W ≠ ⊥ ∧ W ≠ ⊤
      · obtain ⟨W,h₀,h₁⟩ := hred
        let J := (⊤ : Subgroup A)
        let τ := π.comp J.subtype
        apply virtual_integer_quotient_of_block_reduction J τ (hπ.comp J.subtype_injective)
          W.toSubmodule (fun h => h₀ (Subrepresentation.toSubmodule_injective h))
          (fun h => h₁ (Subrepresentation.toSubmodule_injective h))
          (fun g _ hx => W.apply_mem_toSubmodule g.val hx)
        intro U _ _ _ hdim η hInf
        let p := η.asGroupHom
        have : Group.FG p.range := Group.fg_of_surjective p.rangeRestrict_surjective
        have hJ : HasPolynomialGrowth J := by
          obtain ⟨d,hd⟩ := exists_growth_degree hg
          exact polynomial_of_degree (subgroup_degree J hd)
        let e := Matrix.GeneralLinearGroup.toLin' (Module.finBasis ℂ U)
        exact ih (Module.finrank ℂ U) (by simpa using hdim) p.range
          (polynomial_of_surjection p.rangeRestrict p.rangeRestrict_surjective hJ)
          (e.symm.toMonoidHom.comp p.range.subtype) (e.symm.injective.comp p.range.subtype_injective)
      · have hn : n ≠ 0 := by
          rintro rfl
          have : Finite A := Finite.of_injective ρ faith
          exact not_finite A
        let : NeZero n := ⟨hn⟩
        have : Nontrivial (Subrepresentation π) :=
          ⟨⊥,⊤,fun h => bot_ne_top (α := Submodule ℂ (Fin n → ℂ)) (congrArg Subrepresentation.toSubmodule h)⟩
        have hirr : π.IsIrreducible := IsSimpleOrder.of_forall_eq_top fun W hb =>
          Classical.byContradiction fun ht => hred ⟨W,hb,ht⟩
        let det := Matrix.GeneralLinearGroup.det.comp ρ
        cases finite_or_infinite det.range with
        | inr hd =>
          obtain ⟨q,hq⟩ := integer_quotient_of_abelian_image det hd
          exact ⟨⊤,inferInstance,q.comp (⊤ : Subgroup A).subtype,
            hq.comp fun x => ⟨⟨x,trivial⟩,rfl⟩⟩
        | inl hd =>
          by_contra H
          have torsion (g : A) (z : ℂ) (hz : z ∈ (ρ g).val.charpoly.roots) (w : ℂ)
              (hw : w ∈ (ρ g).val.charpoly.roots) : IsOfFinOrder (z/w) :=
            Classical.byContradiction fun h => H (mixed n A hg ρ faith g z hz w hw h)
          have := finite_irreducible_image_of_torsion_ratios ρ hirr torsion
          have : Finite A := Finite.of_injective ρ.rangeRestrict (fun _ _ h => faith (congrArg Subtype.val h))
          exact not_finite A
  intro n L _ _ hg
  let p := (Matrix.GeneralLinearGroup.map Complex.ofRealHom).comp L.subtype
  apply step n L hg p
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  apply Complex.ofReal_injective
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin n) ℂ => m.val i j) hab

/-- Every infinite finitely generated group of polynomial growth admits
a finite-dimensional real linear representation with infinite image. -/
theorem infinite_linear_image_of_polynomial_growth [Group.FG G] [Infinite G]
    (hg : HasPolynomialGrowth G) :
    ∃ n : ℕ, ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ, Infinite ρ.range := by
  classical
  obtain ⟨T,hT⟩ := (inferInstance : Group.FG G).out
  let S := T ∪ T.image (·⁻¹)
  have hs : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (by simpa using ht)
  have hgen : Subgroup.closure (S : Set G) = ⊤ :=
    top_unique (hT ▸ Subgroup.closure_mono (show (T : Set G) ⊆ (S : Set G) from Finset.subset_union_left))
  obtain ⟨d,hd⟩ := exists_growth_degree hg
  have := finite_lipschitz_harmonic hd S hs hgen
  obtain ⟨f,hf⟩ := nonconstant_lipschitz_harmonic hd S hs hgen
  exact representation_of_lipschitz_harmonic S hs hgen f hf

/-- The remaining group-theoretic input concerns complex matrix groups with
a nontorsion eigenvalue ratio. All harmonic-function hypotheses have been discharged. -/
theorem solution_of_mixed_eigenvalues
    (mixed : ∀ (n : ℕ) (A : Type) [Group A] [Group.FG A] [Infinite A],
      HasPolynomialGrowth A → ∀ ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ → ∀ g : A, ∀ z ∈ (ρ g).val.charpoly.roots,
        ∀ w ∈ (ρ g).val.charpoly.roots, ¬ IsOfFinOrder (z/w) → HasVirtualIntegerQuotient A) :
    type_of% @GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.{u} :=
  solution_of_representation_and_linear_quotient (fun _ _ _ _ => infinite_linear_image_of_polynomial_growth)
    (fun n L hfg hi hg _ => linear_quotient_of_mixed_eigenvalues mixed n L hfg hi hg)


section AbsoluteValues
open Polynomial IntermediateField
open scoped IntermediateField
private theorem countable_fg_coefficients {k E : Type*} [Field k] [Countable k] [Field E]
    [Algebra k E] (L : IntermediateField k E) (hL : L.FG) : Countable L := by
  classical
  obtain ⟨s,rfl⟩ := hL
  let ev (q : MvPolynomial s k × MvPolynomial s k) : E :=
    MvPolynomial.aeval (fun t : s => t.val) q.1 / MvPolynomial.aeval (fun t : s => t.val) q.2
  let : Countable (MvPolynomial s k) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max_lift.trans (by simp [Cardinal.mk_le_aleph0]))
  apply (Set.countable_range ev).mono
  intro x hx
  obtain ⟨f,g,h⟩ := (IntermediateField.mem_adjoin_iff k x).mp hx
  exact ⟨(f,g),h.symm⟩

private theorem embed_fg_field {k E F : Type*} [Field k] [Countable k] [Field E]
    [Algebra k E] [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
    (K : IntermediateField k E) (hK : K.FG) : Nonempty (K →ₐ[k] F) := by
  suffices H : Countable K ∧ Nonempty (K →ₐ[k] F) from H.2
  refine IntermediateField.induction_on_adjoin_fg (fun L => Countable L ∧ Nonempty (L →ₐ[k] F))
    ?_ ?_ K hK
  · exact ⟨countable_fg_coefficients _ fg_bot,⟨(Algebra.ofId k F).comp (botEquiv k E).toAlgHom⟩⟩
  · intro L x ih
    obtain ⟨hL,⟨σ⟩⟩ := ih
    let : Algebra L F := σ.toRingHom.toAlgebra
    let : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
    refine ⟨countable_fg_coefficients L⟮x⟯ (fg_adjoin_of_finite (Set.finite_singleton x)),?_⟩
    suffices H : Nonempty (L⟮x⟯ →ₐ[L] F) from ⟨H.some.restrictScalars k⟩
    by_cases hx : IsAlgebraic L x
    · let := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
      exact IntermediateField.nonempty_algHom_of_splits fun y =>
        ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩
    · obtain ⟨y,hy⟩ := ((Algebraic.countable L F).dense_compl F).nonempty
      let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans
        (RatFunc.algEquivOfTranscendental y hy)
      exact ⟨(L⟮y⟯).val.comp e.toAlgHom⟩

/-- An embedding of a countable subfield into a complete algebraically closed
valued field extends over any finitely generated extension. -/
theorem extend_fg_embedding {k E F : Type*} [Field k] [Countable k] [Field E] [Algebra k E]
    [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F]
    (hE : (⊤ : IntermediateField k E).FG) (σ : k →+* F) :
    ∃ τ : E →+* F, ∀ x : k, τ (algebraMap k E x) = σ x := by
  let : Algebra k F := σ.toAlgebra
  obtain ⟨j⟩ := embed_fg_field (F := F) _ hE
  let τ := j.comp (IntermediateField.topEquiv (F := k) (E := E)).symm.toAlgHom
  exact ⟨τ.toRingHom,τ.commutes⟩

/-- At least one complex or nonarchimedean absolute value sees a nontorsion
nonzero element of a number field outside its closed unit ball. -/
theorem number_field_detects_nontorsion {K : Type} [Field K] [NumberField K] (x : K)
    (hx : x ≠ 0) (ht : ¬ IsOfFinOrder x) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : K →+* F), 1 < ‖σ x‖ := by
  classical
  by_cases hi : IsIntegral ℤ x
  · refine ⟨ℂ,inferInstance,inferInstance,inferInstance,?_⟩
    by_contra! h
    obtain ⟨m,hm,he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx hi h
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  let P := minpoly ℚ x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have hbad : ∃ i, (P.coeff i).den ≠ 1 := by
    by_contra! h
    have hl := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap ℤ ℚ) P).mpr
      (fun i => ⟨(P.coeff i).num, (Rat.den_eq_one_iff _).mp (h i)⟩)
    obtain ⟨f,hf,_,hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
    exact hi ⟨f,hmon,by change Polynomial.aeval x f = 0; rw [← Polynomial.aeval_map_algebraMap ℚ x,hf]; exact minpoly.aeval ℚ x⟩
  obtain ⟨i,hi⟩ := hbad
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hi
  let : Fact p.Prime := ⟨hp⟩
  let F := PadicComplex p
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_⟩
  by_contra! hall
  let B : Subring F :=
    { carrier := {y | ‖y‖ ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by intro y h; simpa using h
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
      mul_mem' := fun ha hb => by rw [Set.mem_ofPred_eq,norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb }
  let Q := P.map (algebraMap ℚ F)
  have liftQ : Q ∈ Polynomial.lifts B.subtype := by
    apply (IsAlgClosed.splits Q).mem_lift_of_roots_mem_range (hm.map _) B.subtype
    intro z hz
    have hh : z ∈ P.rootSet F := by simpa [Polynomial.rootSet_def,Polynomial.aroots_def,Q] using hz
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K F x] at hh
    obtain ⟨φ,rfl⟩ := hh
    exact ⟨⟨φ x,hall φ⟩,rfl⟩
  obtain ⟨b,hb⟩ := (Polynomial.lifts_iff_coeff_lifts Q).mp liftQ i
  have bnd : ‖(algebraMap ℚ F) (P.coeff i)‖ ≤ 1 := by
    rw [← Polynomial.coeff_map, ← hb]
    exact b.property
  have eqn : (algebraMap ℚ F) (P.coeff i) = algebraMap ℚ_[p] F ((P.coeff i : ℚ) : ℚ_[p]) := by simp
  rw [eqn, norm_algebraMap'] at bnd
  exact (Rat.padicValuation_le_one_iff.mp ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp bnd)) hdiv

private theorem transport_transcendental {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] (x : E) (z : F) (hx : Transcendental k x) (hz : Transcendental k z) :
    ∃ σ : k⟮x⟯ →+* F, σ (AdjoinSimple.gen k x) = z := by
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans (RatFunc.algEquivOfTranscendental z hz)
  refine ⟨(k⟮z⟯).val.toRingHom.comp e.toRingEquiv.toRingHom,?_⟩
  change ((RatFunc.algEquivOfTranscendental z hz)
    ((RatFunc.algEquivOfTranscendental x hx).symm (AdjoinSimple.gen k x)) : F) = z
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

/-- Every nontorsion nonzero element of a finitely generated characteristic-zero
field expands at an embedding into a complete algebraically closed normed field. -/
theorem fg_field_detects_nontorsion {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG) (x : K) (hx : x ≠ 0) (ht : ¬IsOfFinOrder x) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : K →+* F), 1 < ‖σ x‖ := by
  let L := ℚ⟮x⟯
  let y : L := AdjoinSimple.gen ℚ x
  have hL : (⊤ : IntermediateField L K).FG :=
    IntermediateField.FG.of_restrictScalars (K := ℚ) (by simpa using hK)
  let : Countable L := countable_fg_coefficients L (fg_adjoin_of_finite (Set.finite_singleton x))
  suffices H : ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : L →+* F), 1 < ‖σ y‖ by
    obtain ⟨F,_,_,_,σ,hs⟩ := H
    obtain ⟨j,hj⟩ := extend_fg_embedding hL σ
    exact ⟨F,inferInstance,inferInstance,inferInstance,j,(hj y).symm ▸ hs⟩
  by_cases h : IsAlgebraic ℚ x
  · let : FiniteDimensional ℚ L := adjoin.finiteDimensional h.isIntegral
    let : NumberField L := NumberField.of_module_finite ℚ L
    apply number_field_detects_nontorsion y (fun h => hx (congrArg Subtype.val h))
    intro hy
    obtain ⟨m,hm,he⟩ := hy.exists_pow_eq_one
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Subtype.val he⟩)
  · obtain ⟨z,hz,hn⟩ := ((Algebraic.countable ℚ ℂ).dense_compl ℂ).exists_mem_open
      (U := {z : ℂ | 1 < ‖z‖}) (isOpen_lt continuous_const continuous_norm) (NormedField.exists_one_lt_norm ℂ)
    obtain ⟨σ,hσ⟩ := transport_transcendental x z h hz
    exact ⟨ℂ,inferInstance,inferInstance,inferInstance,σ,hσ.symm ▸ hn⟩

end AbsoluteValues

section CompoundMatrices
open Matrix Module
/-- A complete invariant flag for one endomorphism, constructed by restricting
to the kernel of a dual eigenvector and adjoining one last basis vector. -/
theorem triangular_basis {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = n → ∀ T : Module.End K V, ∃ b : Module.Basis (Fin n) K V,
      (LinearMap.toMatrix b b T).IsUpperTriangular := by
  induction n with
  | zero =>
    intro V _ _ _ hn T
    exact ⟨Module.finBasisOfFinrankEq K V hn,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hn T
    have : Nontrivial (Module.Dual K V) := (Module.finrank_pos_iff (R := K)).mp (by simp [hn])
    obtain ⟨mu,hmu⟩ := Module.End.exists_eigenvalue T.dualMap
    obtain ⟨φ,hφ⟩ := hmu.exists_hasEigenvector
    obtain ⟨y,hy⟩ := LinearMap.surjective hφ.2 (1 : K)
    let W := φ.ker
    have dimW : Module.finrank K W = n := by
      have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hφ.2
      change Module.finrank K (LinearMap.ker φ) = n
      omega
    have hW (x : V) (hx : x ∈ W) : T x ∈ W := by
      change φ (T x) = 0
      have ht := LinearMap.congr_fun hφ.apply_eq_smul x
      simpa [LinearMap.dualMap_apply,show φ x = 0 from hx] using ht
    obtain ⟨b,hb⟩ := ih W dimW (T.restrict hW)
    have li (c : K) (x : V) (hx : x ∈ W) (he : c • y + x = 0) : c = 0 := by
      simpa [map_add,hy,show φ x = 0 from hx] using congrArg φ he
    have sp (x : V) : ∃ c : K, x+c • y ∈ W := ⟨-φ x,by change φ (x+_) = 0; simp [hy]⟩
    let B := Module.Basis.mkFinSnoc b y li sp
    have incl (i : Fin n) : B i.castSucc = (b i).val := by simp [B,Module.Basis.coe_mkFinSnoc]
    have repr (i : Fin n) : (B.coord i.castSucc).comp W.subtype = b.coord i := by
      apply b.ext
      intro j
      simp [Module.Basis.coord_apply,← incl, Finsupp.single_apply]
    have last : (B.coord (Fin.last n)).comp W.subtype = 0 := by
      apply b.ext
      intro j
      simp [Module.Basis.coord_apply,← incl]
    refine ⟨B,fun {i j} hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last i) hj)
    | cast j =>
      rw [LinearMap.toMatrix_apply,incl]
      let z := (T.restrict hW) (b j)
      change B.coord i z.val = 0
      induction i using Fin.lastCases with
      | last => exact LinearMap.congr_fun last z
      | cast i =>
        apply (LinearMap.congr_fun (repr i) z).trans
        simpa only [LinearMap.toMatrix_apply,Module.Basis.coord_apply,z] using hb (Fin.castSucc_lt_castSucc_iff.mp hj)

open Set.powersetCard
/-- The compound matrix is multiplicative because it represents the functorial
exterior power in the basis indexed by subsets. -/
noncomputable def compoundRepresentation {G K V : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ)
    (ρ : Representation K G V) : G →* Matrix (Set.powersetCard (Fin n) r) (Set.powersetCard (Fin n) r) K :=
  (LinearMap.toMatrixAlgEquiv (b.exteriorPower r)).toMonoidHom.comp
    { toFun := fun g => exteriorPower.map r (ρ g)
      map_one' := by rw [map_one]; exact exteriorPower.map_id
      map_mul' := fun g h => by rw [map_mul]; exact exteriorPower.map_comp (ρ h) (ρ g) }

theorem compound_entry {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ) (ρ : Representation K G V) (g : G)
    (I J : Set.powersetCard (Fin n) r) :
    compoundRepresentation b r ρ g I J =
      ((LinearMap.toMatrix b b (ρ g)).submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)).det := by
  change LinearMap.toMatrixAlgEquiv (b.exteriorPower r) (exteriorPower.map r (ρ g)) I J = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rw [exteriorPower.basis_repr_apply,exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family,exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.transpose_apply,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
/-- In the determinant expansion every off-diagonal permutation would have
to lower at least one weight and raise none. -/
private theorem det_of_strict_weight {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    (A : Matrix I I R) (w : I → ℕ) (h : ∀ i j, i ≠ j → A i j ≠ 0 → w i < w j) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply,Finset.sum_eq_single 1]
  · simp
  · intro σ _ hσ
    suffices he : (∏ i, A (σ i) i) = 0 by simp [he]
    by_contra hn
    have nz := Finset.prod_ne_zero_iff.mp hn
    have move : ∃ i, σ i ≠ i := by
      by_contra! hfix
      exact hσ (Equiv.ext hfix)
    obtain ⟨i,hi⟩ := move
    have le (j : I) (_ : j ∈ Finset.univ) : w (σ j) ≤ w j := by
      by_cases hj : σ j = j
      · rw [hj]
      · exact (h _ _ hj (nz j (Finset.mem_univ _))).le
    have hh := Finset.sum_lt_sum le ⟨i,Finset.mem_univ _,h _ _ hi (nz i (Finset.mem_univ _))⟩
    exact (not_lt_of_ge (Equiv.sum_comp σ w).ge) hh
  · simp

private theorem charpoly_of_strict_weight {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A : Matrix I I K) (w : I → ℕ) (h : ∀ i j, i ≠ j → A i j ≠ 0 → w i < w j) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (A i i)) := by
  rw [Matrix.charpoly,det_of_strict_weight A.charmatrix w]
  · simp
  · intro i j hij hn
    apply h i j hij
    intro he
    exact hn (by simp [Matrix.charmatrix,Matrix.scalar_apply,hij,he])

private theorem compound_weight {K : Type*} [Field K] {n r : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsUpperTriangular) (I J : Set.powersetCard (Fin n) r) (hIJ : I ≠ J)
    (hm : (A.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)).det ≠ 0) :
    (∑ i : Fin r, ((ofFinEmbEquiv.symm I i : Fin n) : ℕ)) <
      ∑ i : Fin r, ((ofFinEmbEquiv.symm J i : Fin n) : ℕ) := by
  classical
  let e := ofFinEmbEquiv.symm I
  let f := ofFinEmbEquiv.symm J
  rw [Matrix.det_apply] at hm
  obtain ⟨σ,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have nz (i : Fin r) : A (e (σ i)) (f i) ≠ 0 := by
    intro hz
    apply hn
    have : (∏ j, A (e (σ j)) (f j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    change _ • (∏ j, A (e (σ j)) (f j)) = 0
    rw [this,smul_zero]
  have le (i : Fin r) : e (σ i) ≤ f i := le_of_not_gt fun h => nz i (hA h)
  have strict : ∃ i, e (σ i) < f i := by
    by_contra! hall
    have heq (i) := (le i).antisymm (hall i)
    apply hIJ
    ext x
    change x ∈ I ↔ x ∈ J
    rw [← mem_range_ofFinEmbEquiv_symm_iff_mem I,← mem_range_ofFinEmbEquiv_symm_iff_mem J]
    change x ∈ Set.range e ↔ x ∈ Set.range f
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨σ.symm j,by simpa using (heq (σ.symm j)).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨σ j,heq j⟩
  obtain ⟨i,hi⟩ := strict
  have hh := Finset.sum_lt_sum (s := Finset.univ) (f := fun j => (e (σ j)).val)
    (g := fun j => (f j).val) (fun j _ => le j) ⟨i,Finset.mem_univ _,hi⟩
  exact (Equiv.sum_comp σ (fun j => (e j).val)) ▸ hh

/-- The characteristic roots of the compound are the products of the
diagonal entries over the selected subsets, with multiplicity. -/
theorem compound_roots {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ) (ρ : Representation K G V) (g : G)
    (htri : (LinearMap.toMatrix b b (ρ g)).IsUpperTriangular) :
    (compoundRepresentation b r ρ g).charpoly.roots = Finset.univ.val.map
      (fun I : Set.powersetCard (Fin n) r => ∏ j : Fin r,
        (LinearMap.toMatrix b b (ρ g)) (ofFinEmbEquiv.symm I j) (ofFinEmbEquiv.symm I j)) := by
  classical
  let A := LinearMap.toMatrix b b (ρ g)
  let B := compoundRepresentation b r ρ g
  let w (I : Set.powersetCard (Fin n) r) := ∑ j : Fin r, ((ofFinEmbEquiv.symm I j : Fin n) : ℕ)
  have ch := charpoly_of_strict_weight B w (fun I J hIJ h => compound_weight A htri I J hIJ
    ((compound_entry b r ρ g I J) ▸ h))
  have diag (I : Set.powersetCard (Fin n) r) : B I I = ∏ j, A (ofFinEmbEquiv.symm I j) (ofFinEmbEquiv.symm I j) := by
    rw [show B I I = _ from compound_entry b r ρ g I I]
    apply Matrix.det_of_isUpperTriangular
    exact fun _ _ h => htri ((ofFinEmbEquiv.symm I).strictMono h)
  change B.charpoly.roots = _
  rw [ch,Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,diag,A]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

end CompoundMatrices

section SpectralLimit
open Filter Topology Polynomial Module
/-- Summing the first-order recurrence bounds every partial sum by the
initial value and the sum of the forcing terms. -/
private theorem summable_contracting_recurrence (a e : ℕ → ℝ) (q : ℝ)
    (hq : q < 1) (ha : ∀ n, 0 ≤ a n) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (step : ∀ n, a (n+1) ≤ q*a n + e n) : Summable a := by
  apply summable_of_sum_range_le ha (c := (a 0 + ∑' n, e n)/(1-q))
  intro n
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hsums : (∑ i ∈ Finset.range n, a (i+1)) + a 0 = (∑ i ∈ Finset.range n, a i) + a n := by
    rw [← Finset.sum_range_succ', ← Finset.sum_range_succ]
  have hb := hs.sum_le_tsum (Finset.range n) (fun i _ => he i)
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  linarith [ha n]

/-- If a product of linear factors annihilates a vector and all its roots
are smaller in norm than c, the norms of the normalized powers are summable. -/
private theorem summable_scaled_powers {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] (T : Module.End K V) (c : K) (hc : c ≠ 0)
    (s : Multiset K) (low : ∀ a ∈ s, ‖a‖ < ‖c‖) (x : V)
    (hx : (aeval T ((s.map fun a => X - C a).prod)) x = 0) :
    Summable (fun n : ℕ => ‖(c⁻¹)^n • (T^n) x‖) := by
  induction s using Multiset.induction_on generalizing x with
  | empty =>
    have h : x = 0 := by simpa using hx
    simp [h]
  | cons a s ih =>
    let y := T x - a • x
    have ann : (aeval T ((s.map fun b => X-C b).prod)) y = 0 := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply] at hx
      simpa [y,Module.algebraMap_end_apply] using hx
    have sy := ih (fun b hb => low b (by simp [hb])) y ann
    let u (n : ℕ) := c⁻¹^n • (T^n) x
    let v (n : ℕ) := c⁻¹^n • (T^n) y
    have recur (n : ℕ) : u (n+1) = (a/c) • u n + c⁻¹ • v n := by
      simp only [u,v,y,pow_succ, Module.End.mul_apply, map_sub, map_smul,
        smul_sub, smul_smul,div_eq_mul_inv]
      module
    apply summable_contracting_recurrence (fun n => ‖u n‖) (fun n => ‖c⁻¹‖ * ‖v n‖) ‖a/c‖
    · rw [norm_div,div_lt_one (norm_pos_iff.mpr hc)]
      exact low _ (by simp)
    · exact fun _ => norm_nonneg _
    · exact fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sy.mul_left _
    · intro n
      rw [recur]
      simpa only [norm_smul] using norm_add_le ((a/c) • u n) (c⁻¹ • v n)

/-- Operator norm convergence follows from convergence on a finite basis. -/
private theorem tendsto_on_basis {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (A : ℕ → V →L[K] V) (P : V →L[K] V) (h : ∀ x : V, Tendsto (fun n => A n x) atTop (𝓝 (P x))) :
    Tendsto A atTop (𝓝 P) := by
  let b := Module.finBasis K V
  let f i := (b.coord i).toContinuousLinearMap
  have expand (T : V →L[K] V) : (∑ i, (f i).smulRight (T (b i))) = T := by
    ext x
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
    change (∑ i, (b.repr x i) • T (b i)) = T x
    simpa only [map_sum,map_smul] using congrArg T (b.sum_repr x)
  have hi (i) := ((ContinuousLinearMap.smulRightL K V V (f i)).continuous.tendsto (P (b i))).comp (h (b i))
  have hh := tendsto_finsetSum Finset.univ (fun i _ => hi i)
  change Tendsto (fun n => ∑ i, (f i).smulRight (A n (b i))) atTop (𝓝 (∑ i, (f i).smulRight (P (b i)))) at hh
  simpa only [expand] using hh

/-- Normalized powers converge to a rank-one projection if exactly one root of
the characteristic polynomial has maximal modulus and this root is simple. -/
theorem limit_of_dominant_simple_root {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsAlgClosed K] [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (T : Module.End K V) (c : K) (hc : c ≠ 0) (s : Multiset K)
    (hs : T.charpoly.roots = c ::ₘ s) (low : ∀ a ∈ s, ‖a‖ < ‖c‖) :
    ∃ (φ : V →L[K] K) (v : V), φ v = 1 ∧ T v = c • v ∧
      Tendsto (fun n : ℕ => (c⁻¹^n) • (LinearMap.toContinuousLinearMap (T^n : Module.End K V))) atTop (𝓝 (φ.smulRight v)) := by
  classical
  have hnot : c ∉ s := fun h => (lt_irrefl _) (low c h)
  have hroot : c ∈ T.charpoly.roots := hs ▸ Multiset.mem_cons_self _ _
  have heig := (T.hasEigenvalue_iff_isRoot_charpoly c).mpr ((mem_roots T.charpoly_monic.ne_zero).mp hroot)
  obtain ⟨v,hv⟩ := heig.exists_hasEigenvector
  have hdim : Module.finrank K (T.eigenspace c) = 1 := by
    have h := T.finrank_eigenspace_le c
    rw [← Polynomial.count_roots,hs] at h
    have hp := Submodule.one_le_finrank_iff.mpr heig
    exact le_antisymm (by simpa [Multiset.count_eq_zero.mpr hnot] using h) hp
  let q : K[X] := (s.map fun a => X-C a).prod
  have eval_ne (t : Multiset K) (ht : c ∉ t) : ((t.map fun a => X-C a).prod).eval c ≠ 0 := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h => ht (by simp [h]))) (ih fun h => ht (by simp [h]))
  have hq : q.eval c ≠ 0 := eval_ne s hnot
  have fac : T.charpoly = (X-C c)*q := by
    rw [(IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic,hs]
    simp only [Multiset.map_cons,Multiset.prod_cons,q]
  have inLine (x : V) : (aeval T q) x ∈ T.eigenspace c := by
    have h := T.aeval_self_charpoly
    rw [fac,map_mul] at h
    apply Module.End.mem_eigenspace_iff.mpr
    exact sub_eq_zero.mp (by simpa [Module.End.mul_apply,Module.algebraMap_end_apply]
      using LinearMap.congr_fun h x)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hv.2
  let φ := ((q.eval c)⁻¹ • (d.comp (aeval T q))).toContinuousLinearMap
  have φval (x : V) : φ x = (q.eval c)⁻¹ * d ((aeval T q) x) := rfl
  have one : φ v = 1 := by
    simp only [φval, Module.End.aeval_apply_of_hasEigenvector hv, map_smul,hd,smul_eq_mul,mul_one]
    exact inv_mul_cancel₀ hq
  refine ⟨φ,v,one,hv.apply_eq_smul,tendsto_on_basis _ _ fun x => ?_⟩
  have hin := inLine x
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim hv.1 hv.2] at hin
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hin
  have ann : aeval T q (x - φ x • v) = 0 := by
    rw [map_sub,map_smul,Module.End.aeval_apply_of_hasEigenvector hv,φval,← ha,map_smul,hd]
    simp [smul_smul,hq,mul_comm]
  have hlim := (summable_scaled_powers T c hc s low _ ann).tendsto_atTop_zero
  have hlim' := tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  have eqn (n : ℕ) : c⁻¹^n • (T^n) (x-φ x • v) = c⁻¹^n • (T^n) x - φ x • v := by
    rw [map_sub,map_smul,hv.pow_apply,smul_sub,smul_smul,smul_smul]
    congr 2
    rw [inv_pow]
    field_simp [hc]
  change Tendsto (fun n : ℕ => c⁻¹^n • (T^n) x) atTop (𝓝 (φ x • v))
  simpa only [eqn,sub_add_cancel,zero_add] using hlim'.add_const (φ x • v)

end SpectralLimit


/-- Re-embed the coefficient field of the group together with the given roots.
The group law and the two root identities survive the field change. -/
theorem transport_mixed_eigenvalues {G : Type*} [Group G] [Group.FG G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G) (z w : ℂ)
    (hz : z ∈ (ρ g).val.charpoly.roots) (hw : w ∈ (ρ g).val.charpoly.roots)
    (hn : ¬ IsOfFinOrder (z/w)) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (π : G →* Matrix.GeneralLinearGroup (Fin n) F) (a b : F),
        a ∈ (π g).val.charpoly.roots ∧ b ∈ (π g).val.charpoly.roots ∧ ‖b‖ < ‖a‖ := by
  classical
  obtain ⟨K₀,hK₀,hentries⟩ := fg_matrix_coefficients ρ
  let K := K₀ ⊔ IntermediateField.adjoin ℚ ({z,w} : Set ℂ)
  have hK : K.FG := IntermediateField.fg_sup hK₀ (IntermediateField.fg_adjoin_of_finite (by simp))
  have hm {t : ℂ} (h : t ∈ ({z,w} : Set ℂ)) : t ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ ({z,w} : Set ℂ) ≤ K) (IntermediateField.subset_adjoin ℚ _ h)
  let a : K := ⟨z,hm (by simp)⟩
  let b : K := ⟨w,hm (by simp)⟩
  let M (h : G) : Matrix (Fin n) (Fin n) K := fun i j =>
    ⟨(ρ h).val i j,(le_sup_left : K₀ ≤ K) (hentries h i j)⟩
  have mval (h : G) : (M h).map (algebraMap K ℂ) = (ρ h).val := rfl
  let p : G →* Matrix (Fin n) (Fin n) K :=
    { toFun := M
      map_one' := by
        apply Matrix.map_injective (algebraMap K ℂ).injective
        change (M 1).map (algebraMap K ℂ) = (1 : Matrix (Fin n) (Fin n) K).map (algebraMap K ℂ)
        rw [mval,map_one,Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)]
      map_mul' := fun h j => by
        apply Matrix.map_injective (algebraMap K ℂ).injective
        simp only [Matrix.map_mul (f := algebraMap K ℂ),mval,map_mul,Units.val_mul] }
  have nz (t : ℂ) (h : t ∈ (ρ g).val.charpoly.roots) : t ≠ 0 := by
    intro he
    have hz' := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.mem_roots'.mp h).2
    rw [he, spectrum.zero_mem_iff] at hz'
    exact hz' (ρ g).isUnit
  have hnK : ¬ IsOfFinOrder (a/b) := by
    intro h
    obtain ⟨m,hm,hh⟩ := h.exists_pow_eq_one
    exact hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Subtype.val hh⟩)
  have topfg : (⊤ : IntermediateField ℚ K).FG := by
    apply IntermediateField.fg_top_iff.mpr
    have transfer (α β : Algebra ℚ K) (h : @Algebra.EssFiniteType ℚ K _ _ α) :
        @Algebra.EssFiniteType ℚ K _ _ β := (Subsingleton.elim α β) ▸ h
    exact transfer _ _ (IntermediateField.essFiniteType_iff.mpr hK)
  obtain ⟨F,_,_,_,σ,hs⟩ := fg_field_detects_nontorsion topfg (a/b)
    (div_ne_zero (fun h => nz z hz (congrArg Subtype.val h)) (fun h => nz w hw (congrArg Subtype.val h))) hnK
  let π := (Matrix.GeneralLinearGroup.map σ).comp p.toHomUnits
  have pm : (π g).val = (M g).map σ := rfl
  have root (v : K) (h : v.val ∈ (ρ g).val.charpoly.roots) : σ v ∈ (π g).val.charpoly.roots := by
    rw [pm,Matrix.charpoly_map]
    apply (Polynomial.mem_roots ((M g).charpoly_monic.map σ).ne_zero).mpr
    apply Polynomial.IsRoot.map
    rw [← mval g,Matrix.charpoly_map] at h
    exact (Polynomial.mem_roots'.mp h).2.of_map (algebraMap K ℂ).injective
  refine ⟨F,inferInstance,inferInstance,inferInstance,π,σ a,σ b,root a hz,root b hw,?_⟩
  have hnz : σ b ≠ 0 := (map_ne_zero σ).mpr fun h => nz w hw (congrArg Subtype.val h)
  rwa [map_div₀,norm_div,one_lt_div (norm_pos_iff.mpr hnz)] at hs


private theorem virtual_quotient_of_separated_roots {G F : Type*} [Group G] [Group.FG G]
    [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F] {n : ℕ}
    (growth : HasPolynomialGrowth G) (π : G →* Matrix.GeneralLinearGroup (Fin n) F)
    (g : G) (a b : F) (ha : a ∈ (π g).val.charpoly.roots) (hb : b ∈ (π g).val.charpoly.roots)
    (hl : ‖b‖ < ‖a‖) : HasVirtualIntegerQuotient G := by
  classical
  let D := Matrix.GeneralLinearGroup.det.comp π
  cases finite_or_infinite D.range with
  | inr hi =>
    obtain ⟨q,hq⟩ := integer_quotient_of_abelian_image D hi
    exact ⟨⊤,inferInstance,q.comp (⊤ : Subgroup G).subtype,hq.comp fun x => ⟨⟨x,trivial⟩,rfl⟩⟩
  | inl hfin =>
    let τ : Representation F G (Fin n → F) := Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp π)
    obtain ⟨e,he⟩ := triangular_basis n (Fin n → F) (by simp) (τ g)
    let A := LinearMap.toMatrix e e (τ g)
    let v (i : Fin n) := A i i
    have charEq : A.charpoly = (π g).val.charpoly :=
      ((τ g).charpoly_toMatrix e).trans (Matrix.charpoly_toLin' _)
    have roots : (π g).val.charpoly.roots = Finset.univ.val.map v := by
      rw [← charEq,Matrix.charpoly_of_isUpperTriangular A he,Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,v]
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    obtain ⟨ia,_,hea⟩ := Multiset.mem_map.mp (roots ▸ ha)
    obtain ⟨ib,_,heb⟩ := Multiset.mem_map.mp (roots ▸ hb)
    obtain ⟨j,_,hmax⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) ⟨ia,Finset.mem_univ _⟩
    let M := ‖v j‖
    have leM (i : Fin n) : ‖v i‖ ≤ M := hmax i (Finset.mem_univ _)
    have detNorm : ‖(π g).val.det‖ = 1 :=
      ((Units.coeHom F).comp D.range.subtype).isOfFinOrder (isOfFinOrder_of_finite (D.rangeRestrict g)) |>.norm_eq_one
    have prodNorm : (∏ i, ‖v i‖) = 1 := by
      rw [← norm_prod]
      simpa only [Matrix.det_eq_prod_roots_charpoly,roots,Finset.prod_eq_multiset_prod] using detNorm
    have pos (i : Fin n) : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (by
      intro h
      have := Finset.prod_eq_zero (f := fun j => ‖v j‖) (s := Finset.univ) (Finset.mem_univ i) h.symm
      linarith [prodNorm])
    have hM : 1 < M := by
      by_contra! h
      have lt := Finset.prod_lt_prod (s := Finset.univ) (fun i _ => pos i)
        (g := fun _ => (1:ℝ)) (fun i _ => (leM i).trans h)
        ⟨ib,Finset.mem_univ _,(show ‖v ib‖ < ‖v ia‖ by rwa [heb,hea]).trans_le ((leM ia).trans h)⟩
      simp [prodNorm] at lt
    let J := Finset.univ.filter (fun i => ‖v i‖ = M)
    let r := J.card
    let I : Set.powersetCard (Fin n) r := ⟨J,rfl⟩
    let root (s : Set.powersetCard (Fin n) r) := ∏ i : Fin r, v (Set.powersetCard.ofFinEmbEquiv.symm s i)
    have mem (s : Set.powersetCard (Fin n) r) (i : Fin r) :
        Set.powersetCard.ofFinEmbEquiv.symm s i ∈ s :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨_,rfl⟩
    have mainNorm : ‖root I‖ = M^r := by
      rw [show ‖root I‖ = _ from norm_prod ..]
      calc
        _ = ∏ _i : Fin r, M := Finset.prod_congr rfl fun i _ => (Finset.mem_filter.mp (mem I i)).2
        _ = _ := by simp
    have gt : 1 < ‖root I‖ := by
      rw [mainNorm]
      have hp : 0 < J.card := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
      exact one_lt_pow₀ hM hp.ne'
    have low (s : Set.powersetCard (Fin n) r) (h : s ≠ I) : ‖root s‖ < ‖root I‖ := by
      obtain ⟨u,hus,hu⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s I).mp h
      obtain ⟨i,rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s u).mpr hus
      rw [mainNorm, show ‖root s‖ = _ from norm_prod ..]
      have hi : ‖v (Set.powersetCard.ofFinEmbEquiv.symm s i)‖ < M :=
        (leM _).lt_of_ne fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simpa using Finset.prod_lt_prod (s := Finset.univ) (g := fun _ : Fin r => M)
        (fun i _ => pos (Set.powersetCard.ofFinEmbEquiv.symm s i)) (fun i _ => leM _)
        ⟨i,Finset.mem_univ _,hi⟩
    let B := compoundRepresentation e r τ
    let U := Set.powersetCard (Fin n) r → F
    let β := (LinearMap.GeneralLinearGroup.generalLinearEquiv F U).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp B.toHomUnits)
    let T : Module.End F U := (β g).toLinearMap
    have ch : T.charpoly = (B g).charpoly := Matrix.charpoly_toLin' _
    let rest := ((Finset.univ.erase I).val).map root
    have hc : T.charpoly.roots = root I ::ₘ rest := by
      rw [ch,compound_roots e r τ g he]
      simpa only [Multiset.map_cons,Finset.erase_val,rest] using congrArg (Multiset.map root) (Multiset.cons_erase (Finset.mem_univ I)).symm
    have hl' (x : F) (hx : x ∈ rest) : ‖x‖ < ‖root I‖ := by
      obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp hx
      exact low s (Finset.mem_erase.mp hs).1
    have nz : root I ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans gt)
    obtain ⟨φ,z,hz,heig,hlim⟩ := limit_of_dominant_simple_root T (root I) nz rest hc hl'
    obtain ⟨d,hd⟩ := exists_growth_degree growth
    refine virtual_integer_quotient_of_rank_one_limit hd β (fun h => (β h).toLinearMap.continuous_of_finiteDimensional)
      φ z hz (fun t : ℕ => ((root I)⁻¹^t) • (LinearMap.toContinuousLinearMap (T^t : Module.End F U))) ?_ hlim g
      (Units.mk0 (root I) nz) heig ?_
    · intro t
      exact ⟨g^t,(root I)⁻¹^t,pow_ne_zero _ (inv_ne_zero nz),fun w => by
        change (root I)⁻¹^t • ((T^t) w) = (root I)⁻¹^t • β (g^t) w
        rw [map_pow β,Module.End.pow_apply,LinearEquiv.pow_apply]
        rfl⟩
    · intro h
      exact gt.ne' ((Units.coeHom F).isOfFinOrder h).norm_eq_one

end OMA

theorem GromovRootCopy.root_solution : type_of% @GromovPolynomialGrowth.GromovPolynomialGrowthTheorem := by
  apply OMA.solution_of_mixed_eigenvalues
  intro n A _ _ _ hg ρ _ g z hz w hw ht
  obtain ⟨F,_,_,_,π,a,b,ha,hb,hlt⟩ := OMA.transport_mixed_eigenvalues ρ g z w hz hw ht
  exact OMA.virtual_quotient_of_separated_roots hg π g a b ha hb hlt

theorem OMA.solution : OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H1 := by
  intro G _ hfg hpg
  haveI := hfg
  exact (GromovRootCopy.root_solution (G := G)).mp hpg
