import OMAReductions.R_Erdos95_erdos_95_variants_guth_katz_R1_H1_R1

/-! # Two-rich points on real polynomial surfaces

A mixed intersection of lines on two factors is a root of the first factor
on a line assigned to the second. This gives induction on irreducible factors
without increasing either the exceptional-line constant or the incidence constant.

Every plane and quadric is treated without hypotheses. Straighten one generator
and write the surface equation as `t(ay+bz)+ey+fz+Q(y,z)`. A singular pencil
concentrates the other generators in at most two planes away from one point.
A nonsingular pencil becomes `Xr+s+g s²=0`. Three explicit skew test lines give
at most `2N+2` two-rich points per generator, including up to two generator contacts
whose opposite-ruling intersections lie at projective infinity.
The product estimate supplies an unconditional bound with no exceptional lines
for any product of planes and quadrics.

The two remaining steps concern irreducible components of degree at least three.
They are modeled on the Cayley–Salmon threshold and the generator estimate in
Sharir and Solomon, *Incidences between points and lines on a two-dimensional
variety*, Proposition 13 and Lemma 12. The threshold states its complexification
explicitly. The basic incidence and line-restriction lemmas adapt the merged
parent reduction in PR 30622. -/

open scoped Classical

namespace OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H1_R1_H2_R1

/-- Cayley–Salmon threshold for real lines on an irreducible surface of degree
at least three. Above the threshold, its complexification is irreducible and
its complex lines are Zariski dense, expressed by the vanishing ideal. -/
def H1 : Prop :=
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let ComplexRuled := fun (P : Poly) =>
    let F := MvPolynomial.map (algebraMap ℝ ℂ) P
    Irreducible F ∧ ∀ Q : MvPolynomial (Fin 3) ℂ,
      (∀ p d : Fin 3 → ℂ, d ≠ 0 → (∀ t : ℂ, MvPolynomial.eval (p+t • d) F = 0) →
        ∀ t : ℂ, MvPolynomial.eval (p+t • d) Q = 0) → F ∣ Q
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A : Lines), Irreducible P → 3 ≤ P.totalDegree →
    (∀ L ∈ A, IsLine L) → Supports P A → 11*P.totalDegree^2 < A.card → ComplexRuled P

/-- The generator estimate on a complex singly ruled component, restricted
to real input lines. The two possible exceptional lines and a possible cone
vertex are omitted before counting the points along a generator. -/
def H2 : Prop :=
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let ComplexRuled := fun (P : Poly) =>
    let F := MvPolynomial.map (algebraMap ℝ ℂ) P
    Irreducible F ∧ ∀ Q : MvPolynomial (Fin 3) ℂ,
      (∀ p d : Fin 3 → ℂ, d ≠ 0 → (∀ t : ℂ, MvPolynomial.eval (p+t • d) F = 0) →
        ∀ t : ℂ, MvPolynomial.eval (p+t • d) Q = 0) → F ∣ Q
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A : Lines), Irreducible P → 3 ≤ P.totalDegree → ComplexRuled P →
    (∀ L ∈ A, IsLine L) → Supports P A → 11*P.totalDegree^2 < A.card →
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ 2 ∧ ∃ o : V, ∀ L ∈ A, L ∉ E →
      {x : V | x ∈ L ∧ x ≠ o ∧ ∃ M ∈ A, M ∉ E ∧ M ≠ L ∧ x ∈ M}.ncard ≤ P.totalDegree

section

lemma line_eq_through_two_points {L : Set (Fin 3 → ℝ)} {p d x y : Fin 3 → ℝ}
    (hL : L = { z | ∃ t : ℝ, z = p + t • d })
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    L = { z | ∃ s : ℝ, z = x + s • (y - x) } := by
  rw [hL] at hx hy ⊢
  obtain ⟨t₁, rfl⟩ := hx
  obtain ⟨t₂, rfl⟩ := hy
  have htne : t₁ ≠ t₂ := fun h => hxy (by rw [h])
  have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm htne)
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) / (t₂ - t₁), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsub_ne]
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma line_inter_subsingleton {L₁ L₂ : Set (Fin 3 → ℝ)}
    (hL₁ : ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L₁ = { x | ∃ t : ℝ, x = p + t • d })
    (hL₂ : ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L₂ = { x | ∃ t : ℝ, x = p + t • d })
    (hne : L₁ ≠ L₂) :
    Set.Subsingleton (L₁ ∩ L₂) := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨p₁, d₁, _, heq₁⟩ := hL₁
  obtain ⟨p₂, d₂, _, heq₂⟩ := hL₂
  have h1 := line_eq_through_two_points heq₁ hx.1 hy.1 hxy
  have h2 := line_eq_through_two_points heq₂ hx.2 hy.2 hxy
  exact hne (h1.trans h2.symm)

lemma two_rich_iff_exists_pair (ℒ : Finset (Set (Fin 3 → ℝ))) (x : Fin 3 → ℝ) :
    2 ≤ { L | L ∈ ℒ ∧ x ∈ L }.ncard ↔ ∃ L₁ ∈ ℒ, ∃ L₂ ∈ ℒ, L₁ ≠ L₂ ∧ x ∈ L₁ ∧ x ∈ L₂ := by
  have hset : { L | L ∈ ℒ ∧ x ∈ L } = ((ℒ.filter fun L => x ∈ L) : Set (Set (Fin 3 → ℝ))) := by
    ext L
    simp
  have h2 : 2 ≤ (ℒ.filter fun L => x ∈ L).card ↔ 1 < (ℒ.filter fun L => x ∈ L).card := by omega
  rw [hset, Set.ncard_coe_finset, h2, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨L₁, L₂, h₁, h₂, hne⟩
    exact ⟨L₁, (Finset.mem_filter.mp h₁).1, L₂, (Finset.mem_filter.mp h₂).1, hne,
      (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hx₁, hx₂⟩
    exact ⟨L₁, L₂, Finset.mem_filter.mpr ⟨hL₁, hx₁⟩, Finset.mem_filter.mpr ⟨hL₂, hx₂⟩, hne⟩

lemma finite_two_rich_points (ℒ : Finset (Set (Fin 3 → ℝ)))
    (hlines : ∀ L ∈ ℒ, ∃ p d : Fin 3 → ℝ, d ≠ 0 ∧ L = { x | ∃ t : ℝ, x = p + t • d }) :
    { x : Fin 3 → ℝ | 2 ≤ { L | L ∈ ℒ ∧ x ∈ L }.ncard }.Finite := by
  have hsub : { x : Fin 3 → ℝ | 2 ≤ { L | L ∈ ℒ ∧ x ∈ L }.ncard } ⊆
      ⋃ p ∈ ((ℒ ×ˢ ℒ).filter fun p => p.1 ≠ p.2), (p.1 ∩ p.2) := by
    intro x hx
    obtain ⟨L₁, hL₁, L₂, hL₂, hne, hx₁, hx₂⟩ := (two_rich_iff_exists_pair ℒ x).mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨(L₁, L₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL₁, hL₂⟩, hne⟩, hx₁, hx₂⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) ?_) hsub
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  have hprod := Finset.mem_product.mp hmem.1
  exact (line_inter_subsingleton (hlines p.1 hprod.1) (hlines p.2 hprod.2) hmem.2).finite

lemma eval_Along :
  let Along := fun (P : MvPolynomial (Fin 3) ℝ) (p d : Fin 3 → ℝ) => MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) P
  ∀ (P : MvPolynomial (Fin 3) ℝ) (p d : Fin 3 → ℝ) (t : ℝ),
    (Along P p d).eval t = MvPolynomial.eval (p + t • d) P := by
  intro Along P p d t
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [Along]
  | add f g hf hg =>
    have hadd : Along (f + g) p d = Along f p d + Along g p d :=
      map_add _ f g
    rw [hadd, Polynomial.eval_add, map_add, hf, hg]
  | mul_X f i hf =>
    have hmul : Along (f * MvPolynomial.X i) p d =
        Along f p d * (Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) := by
      simp [Along]
    rw [hmul, Polynomial.eval_mul, hf, map_mul, MvPolynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma natDegree_linear_le_one (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_C]
  refine max_le (Nat.zero_le 1) ?_
  exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)

lemma natDegree_Along_le :
  let Along := fun (P : MvPolynomial (Fin 3) ℝ) (p d : Fin 3 → ℝ) => MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) P
  ∀ (P : MvPolynomial (Fin 3) ℝ) (p d : Fin 3 → ℝ),
    (Along P p d).natDegree ≤ P.totalDegree := by
  intro Along P p d
  let g : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X
  have hdecomp : Along P p d =
      ∑ m ∈ P.support, Polynomial.C (P.coeff m) * ∏ i : Fin 3, (g i) ^ (m i) := by
    dsimp only [Along, g]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hdecomp]
  have hsum_deg : ∀ (s : Finset (Fin 3 →₀ ℕ)), (∀ m ∈ s, m ∈ P.support) →
      (∑ m ∈ s, Polynomial.C (P.coeff m) * ∏ i : Fin 3, (g i) ^ (m i)).natDegree ≤ P.totalDegree := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
      have hmP : m ∈ P.support := hs m (Finset.mem_insert_self m s)
      have h1 : (Polynomial.C (P.coeff m) * ∏ i : Fin 3, (g i) ^ (m i)).natDegree ≤
          (∏ i : Fin 3, (g i) ^ (m i)).natDegree := Polynomial.natDegree_C_mul_le _ _
      have h2 : (∏ i : Fin 3, (g i) ^ (m i)).natDegree ≤
          ∑ i : Fin 3, ((g i) ^ (m i)).natDegree := Polynomial.natDegree_prod_le _ _
      have h3 : ∑ i : Fin 3, ((g i) ^ (m i)).natDegree ≤ ∑ i : Fin 3, m i := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ((g i) ^ (m i)).natDegree ≤ m i * (g i).natDegree := Polynomial.natDegree_pow_le
          _ ≤ m i * 1 := Nat.mul_le_mul_left _ (natDegree_linear_le_one (p i) (d i))
          _ = m i := Nat.mul_one _
      have h4 : ∑ i : Fin 3, m i = m.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have h5 : m.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hmP
      omega
  exact hsum_deg P.support fun _ hm => hm

lemma transverse_line_zeros_le (P : MvPolynomial (Fin 3) ℝ)
    {L : Set (Fin 3 → ℝ)} {p d : Fin 3 → ℝ}
    (hL : L = { x | ∃ t : ℝ, x = p + t • d })
    (htrans : ∃ x ∈ L, MvPolynomial.eval x P ≠ 0)
    (T : Finset (Fin 3 → ℝ))
    (hT : ∀ x ∈ T, x ∈ L ∧ MvPolynomial.eval x P = 0) :
    T.card ≤ P.totalDegree := by
  let Along := fun (P : MvPolynomial (Fin 3) ℝ) (p d : Fin 3 → ℝ) => MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X) P
  let q : Polynomial ℝ := Along P p d
  have hq_ne : q ≠ 0 := by
    obtain ⟨x₀, hx₀L, hx₀ne⟩ := htrans
    rw [hL] at hx₀L
    obtain ⟨t₀, rfl⟩ := hx₀L
    intro h0
    have hev : q.eval t₀ = 0 := by rw [h0]; simp
    rw [eval_Along] at hev
    exact hx₀ne hev
  have hex : ∀ x : T, ∃ t : ℝ, x.1 = p + t • d := by
    rintro ⟨x, hx⟩
    have hxL := (hT x hx).1
    rw [hL] at hxL
    exact hxL
  choose tOf htOf using hex
  have hinj : Function.Injective tOf := by
    intro x y hxy
    apply Subtype.ext
    rw [htOf x, htOf y, hxy]
  have hmem : ∀ x : T, tOf x ∈ q.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    rw [eval_Along, ← htOf x]
    exact (hT x.1 x.2).2
  let g : T → q.roots.toFinset := fun x => ⟨tOf x, hmem x⟩
  have hginj : Function.Injective g := fun x y h => hinj (congrArg Subtype.val h)
  have hcard1 : T.card ≤ q.roots.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
  have hcard2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
  have hcard3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  exact hcard1.trans (hcard2.trans (hcard3.trans (natDegree_Along_le P p d)))

/-- Charge points of a finite set to a finite cover with a uniform capacity. -/
lemma cover_bound :
  ∀ {α ι : Type*} {S : Set α} (F : Finset ι) (T : ι → Set α) (k : ℕ),
    (∀ x ∈ S, ∃ i ∈ F, x ∈ T i) → (∀ i ∈ F, (T i).Finite) →
    (∀ i ∈ F, (T i).ncard ≤ k) → S.ncard ≤ F.card * k := by
  intro α ι S F T k cover fin budget
  have sub : S ⊆ ⋃ i ∈ F, T i := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := cover x hx
    exact Set.mem_iUnion₂.mpr ⟨i,hi,xi⟩
  calc S.ncard ≤ (⋃ i ∈ F, T i).ncard := Set.ncard_le_ncard sub (F.finite_toSet.biUnion fin)
    _ ≤ ∑ i ∈ F, (T i).ncard := F.set_ncard_biUnion_le T
    _ ≤ ∑ _i ∈ F, k := Finset.sum_le_sum budget
    _ = F.card * k := by simp

lemma rich_mono :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  ∀ {A B : Lines}, A ⊆ B → Rich A ⊆ Rich B := by
  intro V Lines Rich A B sub x hx
  obtain ⟨L,hL,M,hM,ne,hxL,hxM⟩ := (two_rich_iff_exists_pair A x).mp hx
  exact (two_rich_iff_exists_pair B x).mpr ⟨L,sub hL,M,sub hM,ne,hxL,hxM⟩

lemma poor_finite :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  ∀ {A : Lines} (E : Lines), (∀ L ∈ A, IsLine L) → (Poor A E).Finite := by
  intro V Lines IsLine Rich Poor A E hA
  exact (finite_two_rich_points A hA).subset fun _ hx => hx.1

lemma sparse_estimate :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  ∀ {K C d N : ℕ} {A : Lines}, A.card ≤ K*d^2 → Estimate K C d N A := by
  intro V Lines Rich Poor Estimate K C d N A h
  refine ⟨A, Finset.Subset.refl _, h, ?_⟩
  simp [Poor]

lemma no_exceptions :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  ∀ {K C d N : ℕ} {A : Lines}, (Rich A).ncard ≤ C*(A.card*d + A.card*N) → Estimate K C d N A := by
  intro V Lines Rich Poor Estimate K C d N A bound
  refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
  have empty : Rich ∅ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨L,hL,_⟩ := (two_rich_iff_exists_pair ∅ x).mp hx
    exact Finset.notMem_empty L hL
  simpa [Poor,empty] using bound

/-- Intersections of a fixed line with a finite family of other lines. -/
lemma intersections_count :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  ∀ {L : Set V} (A : Lines), IsLine L → (∀ M ∈ A, IsLine M) → L ∉ A →
    {x : V | x ∈ L ∧ ∃ M ∈ A, x ∈ M}.ncard ≤ A.card := by
  intro V Lines IsLine L A hL hA hnot
  have sub : ∀ M ∈ A, (L ∩ M).Subsingleton := fun M hM =>
    line_inter_subsingleton hL (hA M hM) (fun heq => hnot (heq ▸ hM))
  simpa using cover_bound (S := {x : V | x ∈ L ∧ ∃ M ∈ A, x ∈ M}) A (fun M => L ∩ M) 1
    (fun x hx => by obtain ⟨hxl,M,hM,hxm⟩ := hx; exact ⟨M,hM,hxl,hxm⟩)
    (fun M hM => (sub M hM).finite) (fun M hM => (Set.ncard_le_one_iff (sub M hM).finite).mpr (fun hx hy => sub M hM hx hy))

lemma high_degree_estimate :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  H1 → H2 → ∀ (P : Poly) (A : Lines) (N : ℕ), Irreducible P → 3 ≤ P.totalDegree →
    (∀ L ∈ A, IsLine L) → Supports P A → Estimate 11 11 P.totalDegree N A := by
  intro V Poly Lines IsLine On Rich Poor Supports Estimate hc h P A N ir hd lines on
  by_cases sparse : A.card ≤ 11 * P.totalDegree^2
  · exact sparse_estimate sparse
  obtain ⟨E,sub,small,o,cut⟩ := h P A ir hd (hc P A ir hd lines on (by omega)) lines on (by omega)
  refine ⟨E, sub, by nlinarith [Nat.one_le_pow 2 P.totalDegree (by omega : 0 < P.totalDegree)], ?_⟩
  let S := Poor A E
  have fin : S.Finite := poor_finite E lines
  have localBound (L : Set V) (hL : L ∈ A \ E) : (S ∩ L).ncard ≤ P.totalDegree + 3 := by
    obtain ⟨la,le⟩ := Finset.mem_sdiff.mp hL
    let X := {x : V | x ∈ L ∧ x ≠ o ∧ ∃ M ∈ A, M ∉ E ∧ M ≠ L ∧ x ∈ M}
    let Y := {x : V | x ∈ L ∧ ∃ M ∈ E, x ∈ M}
    have fx : X.Finite := (finite_two_rich_points A lines).subset (by
      rintro x ⟨xl,_,M,ma,_,ne,xm⟩
      exact (two_rich_iff_exists_pair A x).mpr ⟨M,ma,L,la,ne,xm,xl⟩)
    have fy : Y.Finite := (finite_two_rich_points A lines).subset (by
      rintro x ⟨xl,M,me,xm⟩
      exact (two_rich_iff_exists_pair A x).mpr ⟨L,la,M,sub me,(fun heq => le (heq ▸ me)),xl,xm⟩)
    have c : S ∩ L ⊆ X ∪ Y ∪ {o} := by
      rintro x ⟨xs,xl⟩
      by_cases xo : x = o
      · exact Or.inr xo
      obtain ⟨B,b,F,f,ne,xb,xf⟩ := (two_rich_iff_exists_pair A x).mp xs.1
      have other : ∃ M ∈ A, M ≠ L ∧ x ∈ M := by
        by_cases bl : B = L
        · exact ⟨F,f,fun fl => ne (bl.trans fl.symm),xf⟩
        · exact ⟨B,b,bl,xb⟩
      obtain ⟨M,ma,ml,xm⟩ := other
      by_cases me : M ∈ E
      · exact Or.inl (Or.inr ⟨xl,M,me,xm⟩)
      · exact Or.inl (Or.inl ⟨xl,xo,M,ma,me,ml,xm⟩)
    have bnd := Set.ncard_le_ncard c ((fx.union fy).union (Set.finite_singleton o))
    have a1 := Set.ncard_union_le (X ∪ Y) ({o} : Set V)
    have a2 := Set.ncard_union_le X Y
    have xbound : X.ncard ≤ P.totalDegree := cut L la le
    have ybound : Y.ncard ≤ E.card := intersections_count E (lines L la) (fun M hM => lines M (sub hM)) le
    simp only [Set.ncard_singleton] at a1
    omega
  have cover : ∀ x ∈ S, ∃ L ∈ A \ E, x ∈ S ∩ L := by
    intro x hx
    obtain ⟨L,la,M,ma,ne,xl,xm⟩ := (two_rich_iff_exists_pair A x).mp hx.1
    by_cases le : L ∈ E
    · have me : M ∉ E := fun hm => hx.2 ((two_rich_iff_exists_pair E x).mpr ⟨L,le,M,hm,ne,xl,xm⟩)
      exact ⟨M,Finset.mem_sdiff.mpr ⟨ma,me⟩,hx,xm⟩
    · exact ⟨L,Finset.mem_sdiff.mpr ⟨la,le⟩,hx,xl⟩
  have count := cover_bound (A \ E) (fun L => S ∩ L) (P.totalDegree+3) cover
    (fun _ _ => fin.inter_of_left _) localBound
  have less : (A \ E).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
  calc S.ncard ≤ A.card * (P.totalDegree + 3) := count.trans (Nat.mul_le_mul_right _ less)
    _ ≤ 11*(A.card*P.totalDegree + A.card*N) := by
      have t : P.totalDegree + 3 ≤ 11 * (P.totalDegree + N) := by omega
      nlinarith [Nat.mul_le_mul_left A.card t]

/-- A full real affine line contained in the zero set of a product is contained
in one factor. This uses the polynomial identity along the entire line. -/
lemma product_line :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  ∀ (F G : Poly) {L : Set V}, IsLine L → On (F*G) L → On F L ∨ On G L := by
  intro V Poly IsLine On F G L line on
  obtain ⟨p,d,_,rfl⟩ := line
  let a := MvPolynomial.aeval (R := ℝ) (fun i : Fin 3 => Polynomial.C (p i) + Polynomial.C (d i) * Polynomial.X)
  have hp : a (F*G) = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    exact (eval_Along (F*G) p d t).trans (on _ ⟨t,rfl⟩)
  rw [map_mul, mul_eq_zero] at hp
  have lift (Q : Poly) (q : a Q = 0) : On Q {x | ∃ t : ℝ, x = p+t • d} := by
    rintro x ⟨t,rfl⟩
    rw [← eval_Along Q p d t]
    change (a Q).eval t = 0
    rw [q,Polynomial.eval_zero]
  exact hp.imp (lift F) (lift G)

/-- Count the cross-component points on lines transverse to the first factor.
A shared line may be placed in the first family. -/
lemma crossing_count :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A B E J : Lines), (∀ L ∈ A ∪ B, IsLine L) → Supports P A →
    (∀ L ∈ B, ¬On P L) →
    (Poor (A ∪ B) (E ∪ J)).ncard ≤ (Poor A E).ncard + (Poor B J).ncard + B.card * P.totalDegree := by
  intro V Poly Lines IsLine On Rich Poor Supports P A B E J lines on off
  let S := Poor (A ∪ B) (E ∪ J)
  let X := {x ∈ S | MvPolynomial.eval x P = 0 ∧ ∃ L ∈ B, x ∈ L}
  have fin : S.Finite := poor_finite (E ∪ J) lines
  have fx : X.Finite := fin.subset fun _ hx => hx.1
  have fa := poor_finite E (fun L hL => lines L (Finset.mem_union_left B hL))
  have fb := poor_finite J (fun L hL => lines L (Finset.mem_union_right A hL))
  have incl : S ⊆ Poor A E ∪ Poor B J ∪ X := by
    intro x hx
    by_cases ra : x ∈ Rich A
    · exact Or.inl (Or.inl ⟨ra, fun h => hx.2 (rich_mono Finset.subset_union_left h)⟩)
    by_cases rb : x ∈ Rich B
    · exact Or.inl (Or.inr ⟨rb, fun h => hx.2 (rich_mono Finset.subset_union_right h)⟩)
    obtain ⟨L,l,M,m,ne,xl,xm⟩ := (two_rich_iff_exists_pair (A ∪ B) x).mp hx.1
    rcases Finset.mem_union.mp l with la | lb <;> rcases Finset.mem_union.mp m with ma | mb
    · exact (ra ((two_rich_iff_exists_pair A x).mpr ⟨L,la,M,ma,ne,xl,xm⟩)).elim
    · exact Or.inr ⟨hx, on L la x xl, M,mb,xm⟩
    · exact Or.inr ⟨hx, on M ma x xm, L,lb,xl⟩
    · exact (rb ((two_rich_iff_exists_pair B x).mpr ⟨L,lb,M,mb,ne,xl,xm⟩)).elim
  let T := fun L : Set V => {x ∈ X | x ∈ L}
  have ft (L : Set V) : (T L).Finite := fx.subset fun _ h => h.1
  have cap (L : Set V) (lb : L ∈ B) : (T L).ncard ≤ P.totalDegree := by
    obtain ⟨p,d,_,eq⟩ := lines L (Finset.mem_union_right A lb)
    have transverse := off L lb
    change ¬ ∀ x ∈ L, MvPolynomial.eval x P = 0 at transverse
    push Not at transverse
    rw [Set.ncard_eq_toFinset_card _ (ft L)]
    apply transverse_line_zeros_le P eq transverse
    intro x hx
    have hx' := (ft L).mem_toFinset.mp hx
    exact ⟨hx'.2,hx'.1.2.1⟩
  have cb := cover_bound B T P.totalDegree (S := X) (by
    rintro x hx
    obtain ⟨L,lb,xl⟩ := hx.2.2
    exact ⟨L,lb,hx,xl⟩) (fun L _ => ft L) cap
  have c0 := Set.ncard_le_ncard incl ((fa.union fb).union fx)
  have c1 := Set.ncard_union_le (Poor A E ∪ Poor B J) X
  have c2 := Set.ncard_union_le (Poor A E) (Poor B J)
  change S.ncard ≤ _
  omega

lemma caps_inherit :
  let V := Fin 3 → ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Plane := fun (a b c d : ℝ) => {x : V | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set V,
    (∀ T ∈ ({L,M,K} : Set (Set V)), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  ∀ {N : ℕ} {A B : Lines}, A ⊆ B → PlaneCap B N → RegCap B N → PlaneCap A N ∧ RegCap A N := by
  intro V Lines IsLine Plane PlaneCap RegCap N A B sub pb rb
  have filt (q : Set V → Prop) : {L | L ∈ A ∧ q L}.ncard ≤ {L | L ∈ B ∧ q L}.ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨sub h.1,h.2⟩) (B.finite_toSet.subset fun _ h => h.1)
  exact ⟨fun a b c d hn => (filt _).trans (pb a b c d hn),
    fun l m k lin sk => (filt _).trans (rb l m k lin sk)⟩

/-- Constants are preserved by a product. Each mixed point costs a root on the
second family, bounded by the unused degree allowance of that same family. -/
lemma product_estimate :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  ∀ {F G : Poly} {A B : Lines} {K C N : ℕ}, 1 ≤ C → F ≠ 0 → G ≠ 0 → Disjoint A B →
    (∀ L ∈ A ∪ B, IsLine L) → Supports F A → (∀ L ∈ B, ¬On F L) →
    Estimate K C F.totalDegree N A → Estimate K C G.totalDegree N B → Estimate K C (F*G).totalDegree N (A ∪ B) := by
  intro V Poly Lines IsLine On Rich Poor Supports Estimate F G A B K C N hc fne gne disj lines on off ha hb
  obtain ⟨E,ea,ec,ep⟩ := ha
  obtain ⟨J,jb,jc,jp⟩ := hb
  rw [MvPolynomial.totalDegree_mul_of_isDomain fne gne]
  refine ⟨E ∪ J,Finset.union_subset_union ea jb, ?_, ?_⟩
  · calc (E ∪ J).card ≤ E.card + J.card := Finset.card_union_le _ _
         _ ≤ K*F.totalDegree^2 + K*G.totalDegree^2 := Nat.add_le_add ec jc
         _ ≤ K*(F.totalDegree + G.totalDegree)^2 := by nlinarith only [Nat.zero_le (K*F.totalDegree*G.totalDegree)]
  · have cross := crossing_count F A B E J lines on off
    rw [Finset.card_union_of_disjoint disj]
    calc (Poor (A ∪ B) (E ∪ J)).ncard ≤ (Poor A E).ncard + (Poor B J).ncard + B.card*F.totalDegree := cross
      _ ≤ C*(A.card*F.totalDegree + A.card*N) + C*(B.card*G.totalDegree + B.card*N) + B.card*F.totalDegree := by omega
      _ ≤ C*((A.card+B.card)*(F.totalDegree+G.totalDegree)+(A.card+B.card)*N) := by
        have slack := Nat.mul_le_mul_right (B.card*F.totalDegree) hc
        nlinarith only [slack, Nat.zero_le (C*A.card*G.totalDegree)]

lemma reduce_to_irreducibles :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Plane := fun (a b c d : ℝ) => {x : V | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set V,
    (∀ T ∈ ({L,M,K} : Set (Set V)), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  ∀ {K C N : ℕ}, 1 ≤ C → ∀ P : Poly,
    (∀ (F : Poly) (A : Lines), F ∣ P → Irreducible F → (∀ L ∈ A, IsLine L) → Supports F A →
      PlaneCap A N → RegCap A N → Estimate K C F.totalDegree N A) →
    ∀ (A : Lines), P ≠ 0 → (∀ L ∈ A, IsLine L) → Supports P A →
      PlaneCap A N → RegCap A N → Estimate K C P.totalDegree N A := by
  intro V Poly Lines IsLine On Rich Poor Plane PlaneCap RegCap Supports Estimate K C N hc P
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => intro _ A ne; exact (ne rfl).elim
  | unit u hu =>
    intro _ A _ lines on _ _
    have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro L hL
      obtain ⟨p,d,_,eq⟩ := lines L hL
      have hp : p ∈ L := eq ▸ ⟨0,by simp⟩
      exact (hu.map (MvPolynomial.eval p)).ne_zero (on L hL p hp))
    apply sparse_estimate
    rw [empty,Finset.card_empty]
    exact Nat.zero_le _
  | mul g f gne fi ih =>
    intro ir T _ lines on pc rc
    let A := T.filter (On f)
    let B := T \ A
    have asub : A ⊆ T := Finset.filter_subset _ _
    have bsub : B ⊆ T := Finset.sdiff_subset
    have union : A ∪ B = T := Finset.union_sdiff_of_subset asub
    have disj : Disjoint A B := Finset.disjoint_sdiff
    have onA (L : Set V) (la : L ∈ A) : On f L := (Finset.mem_filter.mp la).2
    have off (L : Set V) (lb : L ∈ B) : ¬On f L :=
      fun z => (Finset.mem_sdiff.mp lb).2 (Finset.mem_filter.mpr ⟨bsub lb,z⟩)
    have onB (L : Set V) (lb : L ∈ B) : On g L :=
      (product_line f g (lines L (bsub lb)) (on L (bsub lb))).resolve_left (off L lb)
    obtain ⟨pa,ra⟩ := caps_inherit asub pc rc
    obtain ⟨pb,rb⟩ := caps_inherit bsub pc rc
    have ha := ir f A (dvd_mul_right f g) fi (fun L la => lines L (asub la)) onA pa ra
    have hb := ih (fun F A fg => ir F A (fg.trans (dvd_mul_left g f))) B gne (fun L lb => lines L (bsub lb)) onB pb rb
    rw [← union]
    exact product_estimate hc fi.ne_zero gne disj (union ▸ lines) onA off ha hb

lemma affine_coordinates :
  ∀ (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (x : (Fin 3 → ℝ)), e x = e 0 + x 0 • e.linear ![1,0,0] + x 1 • e.linear ![0,1,0] + x 2 • e.linear ![0,0,1] := by
  intro e x
  have sum : x = x 0 • ![(1:ℝ),0,0] + x 1 • ![(0:ℝ),1,0] + x 2 • ![(0:ℝ),0,1] := by
    ext i; fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply]
  have translation := e.map_vadd 0 x
  change e (x+0) = e.linear x + e 0 at translation
  rw [add_zero] at translation
  have expanded := congrArg e.linear sum
  rw [translation,expanded,map_add,map_add,map_smul,map_smul,map_smul]; abel

lemma image_line :
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  ∀ (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) {L : Set (Fin 3 → ℝ)}, IsLine L → IsLine (e '' L) := by
  intro IsLine
  rintro e L ⟨p,v,vne,rfl⟩
  refine ⟨e p,e.linear v,fun h => vne (e.linear.map_eq_zero_iff.mp h),?_⟩
  have param (t : ℝ) : e (p+t • v) = e p + t • e.linear v := by
    have eq := e.map_vadd p (t • v)
    change e (t • v + p) = e.linear (t • v) + e p at eq
    rwa [add_comm (t • v) p,map_smul,add_comm _ (e p)] at eq
  ext y
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,param t⟩
  · rintro ⟨t,rfl⟩; exact ⟨p+t • v,⟨t,rfl⟩,param t⟩

/-- The preimage of a genuine affine plane under an affine change of basis
has a nonzero normal in the new coordinates. -/
lemma pull_plane :
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  ∀ (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ∃ i j k h : ℝ, (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) ∧ e ⁻¹' Plane a b c d = Plane i j k h := by
  intro Plane e a b c d normal
  let n := fun x : (Fin 3 → ℝ) => a*x 0+b*x 1+c*x 2
  let i := n (e.linear ![1,0,0]); let j := n (e.linear ![0,1,0]); let k := n (e.linear ![0,0,1])
  have val (x : (Fin 3 → ℝ)) : n (e x) = i*x 0+j*x 1+k*x 2+n (e 0) := by
    conv_lhs => rw [affine_coordinates e x]
    simp only [i,j,k,n,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  have proper : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by
    by_contra! zero
    obtain ⟨zi,zj,zk⟩ := zero
    have const (y : (Fin 3 → ℝ)) : n y = n (e 0) := by
      simpa [zi,zj,zk] using val (e.symm y)
    have os := const 0
    have h0 := const ![1,0,0]; have h1 := const ![0,1,0]; have h2 := const ![0,0,1]
    simp [n] at os h0 h1 h2
    rcases normal with n0 | n1 | n2
    · apply n0; linarith only [os,h0]
    · apply n1; linarith only [os,h1]
    · apply n2; linarith only [os,h2]
  refine ⟨i,j,k,n (e 0)+d,proper,?_⟩
  ext x
  change n (e x) + d = 0 ↔ _ = 0
  rw [val]; constructor <;> intro h <;> linarith only [h]

lemma image_separated :
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let Separated := fun (L M : Set (Fin 3 → ℝ)) => ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d)
  ∀ (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) {L M : Set (Fin 3 → ℝ)}, Separated L M → Separated (e '' L) (e '' M) := by
  intro Plane Separated e L M sep a b c d normal both
  obtain ⟨i,j,k,h,hn,eq⟩ := pull_plane e a b c d normal
  change e ⁻¹' Plane a b c d = Plane i j k h at eq
  apply sep i j k h hn
  rw [← eq]
  exact ⟨fun x hx => both.1 ⟨x,hx,rfl⟩, fun x hx => both.2 ⟨x,hx,rfl⟩⟩

/-- Transport a finite family to affine coordinates. A plane or transversal
cap is unchanged, and rich points pull back exactly. -/
lemma pull_family :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  ∀ (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (A : Lines) (N : ℕ), (∀ L ∈ A, IsLine L) → PlaneCap A N → RegCap A N →
    let F := fun L : Set (Fin 3 → ℝ) => e ⁻¹' L
    let B := A.image F
    (∀ L ∈ B, IsLine L) ∧ PlaneCap B N ∧ RegCap B N ∧ Rich B = e ⁻¹' Rich A := by
  intro Lines IsLine Rich Plane PlaneCap RegCap
  let Separated := fun (L M : Set (Fin 3 → ℝ)) => ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d)
  intro e A N lines pc rc F B
  have finj : Function.Injective F := Set.preimage_injective.mpr e.surjective
  have undo (L : Set (Fin 3 → ℝ)) : e '' F L = L := Set.image_preimage_eq _ e.surjective
  have sym (L : Set (Fin 3 → ℝ)) : F L = e.symm '' L := by
    ext x; constructor
    · intro hx; exact ⟨e x,hx,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩; simpa [F] using hy
  have counts (q : Set (Fin 3 → ℝ) → Prop) : {T | T ∈ B ∧ q T}.ncard = {T | T ∈ A ∧ q (F T)}.ncard := by
    have setEq : {T | T ∈ B ∧ q T} = F '' {T | T ∈ A ∧ q (F T)} := by
      ext T; constructor
      · rintro ⟨mem,hq⟩; obtain ⟨S,sa,rfl⟩ := Finset.mem_image.mp mem; exact ⟨S,⟨sa,hq⟩,rfl⟩
      · rintro ⟨S,⟨sa,hq⟩,rfl⟩; exact ⟨Finset.mem_image_of_mem _ sa,hq⟩
    rw [setEq,Set.ncard_image_of_injective _ finj]
  refine ⟨?_,?_,?_,?_⟩
  · intro L hl
    obtain ⟨M,ma,rfl⟩ := Finset.mem_image.mp hl
    rw [sym]; exact image_line e.symm (lines M ma)
  · intro a b c d normal
    obtain ⟨i,j,k,h,hn,eq⟩ := pull_plane e.symm a b c d normal
    change e.symm ⁻¹' Plane a b c d = Plane i j k h at eq
    rw [counts]
    refine (Set.ncard_le_ncard ?_ (A.finite_toSet.subset fun _ h => h.1)).trans (pc i j k h hn)
    rintro L ⟨la,lp⟩; refine ⟨la,?_⟩; rw [← eq]
    intro x hx; exact lp (show e (e.symm x) ∈ L by simpa)
  · intro L M K valid skew
    have actual : ∀ T ∈ ({e '' L,e '' M,e '' K} : Set (Set (Fin 3 → ℝ))), IsLine T := by
      intro T ht; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> exact image_line e (valid _ (by simp))
    have sepLM : Separated L M := fun a b c d n => (skew a b c d n).1
    have sepLK : Separated L K := fun a b c d n => (skew a b c d n).2.1
    have sepMK : Separated M K := fun a b c d n => (skew a b c d n).2.2
    have global := rc (e '' L) (e '' M) (e '' K) actual (fun a b c d n =>
      ⟨image_separated e sepLM a b c d n,image_separated e sepLK a b c d n,image_separated e sepMK a b c d n⟩)
    rw [counts]
    refine (Set.ncard_le_ncard ?_ (A.finite_toSet.subset fun _ h => h.1)).trans global
    rintro T ⟨ta,tl,tm,tk⟩
    have lift (S : Set (Fin 3 → ℝ)) : (F T ∩ S).Nonempty → (T ∩ e '' S).Nonempty := fun ⟨x,xt,xs⟩ => ⟨e x,xt,x,xs,rfl⟩
    exact ⟨ta,lift _ tl,lift _ tm,lift _ tk⟩
  · ext x; change 2 ≤ _ ↔ 2 ≤ _
    rw [counts (fun L => x ∈ L)]; rfl

lemma line_from_incident_point :
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  ∀ {L : Set (Fin 3 → ℝ)} {x : (Fin 3 → ℝ)}, IsLine L → x ∈ L → ∃ v : (Fin 3 → ℝ), v ≠ 0 ∧ L = {y | ∃ t : ℝ, y = x+t • v} := by
  intro IsLine L x line hx
  obtain ⟨p,v,vne,rfl⟩ := line
  obtain ⟨t,rfl⟩ := hx
  refine ⟨v,vne,?_⟩
  ext y
  constructor
  · rintro ⟨s,rfl⟩; exact ⟨s-t,by module⟩
  · rintro ⟨s,rfl⟩; exact ⟨t+s,by module⟩

/-- Three test generators in the pencil `X*r+s+g*s²=0`. The value zero gives
the coordinate axis, and distinct parameters give skew affine lines. -/
lemma generator_line :
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  ∀ g b : ℝ, IsLine (Generator g b) := by
  intro IsLine Generator g b
  let p : (Fin 3 → ℝ) := ![0,b,0]
  let v : (Fin 3 → ℝ) := ![1,-g*b^2,-b]
  refine ⟨p,v,?_,?_⟩
  · intro z; have h := congrFun z 0; simpa [v] using h
  · ext x
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨x 0,?_⟩
      ext i; fin_cases i <;> simp [p,v,Pi.add_apply,Pi.smul_apply] <;> simp only [h1,h2] <;> ring
    · rintro ⟨t,rfl⟩
      change _ = _ ∧ _ = _
      constructor <;> simp [p,v,Pi.add_apply,Pi.smul_apply] <;> ring

lemma generators_separated :
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let Separated := fun (L M : Set (Fin 3 → ℝ)) => ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d)
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  ∀ (g : ℝ) {b c : ℝ}, b ≠ c → Separated (Generator g b) (Generator g c) := by
  intro Plane Separated Generator g b c bc a u w k normal both
  have vec (b t : ℝ) : ![t, b*(1-g*b*t), -b*t] ∈ Generator g b := by
    change b*(1-g*b*t) = b*(1+g*(-b*t)) ∧ -b*t = -b*t
    exact ⟨by ring,rfl⟩
  have ev (b : ℝ) (sub : Generator g b ⊆ Plane a u w k) (t : ℝ) :
      a*t + u*(b*(1-g*b*t)) + w*(-b*t) + k = 0 := sub (vec b t)
  have b0 := ev b both.1 0
  have c0 := ev c both.2 0
  have prod : u*(b-c) = 0 := by linarith only [b0,c0]
  have uz := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr bc)
  have kz : k = 0 := by simpa [uz] using b0
  have b1 := ev b both.1 1
  have c1 := ev c both.2 1
  rw [uz,kz] at b1 c1
  have wp : w*(b-c) = 0 := by linarith only [b1,c1]
  have wz := (mul_eq_zero.mp wp).resolve_right (sub_ne_zero.mpr bc)
  have az : a = 0 := by simpa [wz] using b1
  exact normal.elim (fun n => n az) (fun h => h.elim (fun n => n uz) (fun n => n wz))

lemma crossing_meets_generator :
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  ∀ (g b : ℝ) {M : Set (Fin 3 → ℝ)} {x : (Fin 3 → ℝ)}, IsLine M → x ∈ M → x ∈ Generator g 0 → M ≠ Generator g 0 →
    (∀ z ∈ M, z 0 * z 1 + z 2 + g*(z 2)^2 = 0) → 1+g*b*x 0 ≠ 0 → (M ∩ Generator g b).Nonempty := by
  intro IsLine Generator g b M x line xm ax different surface denom
  obtain ⟨v,vne,eq⟩ := line_from_incident_point line xm
  have x1 : x 1 = 0 := by simpa using ax.1
  have x2 : x 2 = 0 := by simpa using ax.2
  have mem (s : ℝ) : x+s • v ∈ M := eq ▸ ⟨s,rfl⟩
  have plus := surface _ (mem 1)
  have minus := surface _ (mem (-1))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x1,x2] at plus minus
  have tangent : v 2 = -(x 0*v 1) := by linarith only [plus,minus]
  have quadratic : v 0*v 1+g*(v 2)^2=0 := by linarith only [plus,minus]
  have v1 : v 1 ≠ 0 := by
    intro z
    have z2 : v 2 = 0 := by simp [z] at tangent; exact tangent
    have v0 : v 0 ≠ 0 := by
      intro h; apply vne; ext i; fin_cases i <;> simp [h,z,z2]
    apply different
    rw [eq]
    ext y
    constructor
    · rintro ⟨s,rfl⟩
      change _ = _ ∧ _ = _
      simp [Pi.add_apply,Pi.smul_apply,x1,x2,z,z2]
    · rintro ⟨h1,h2⟩
      refine ⟨(y 0-x 0)/v 0,?_⟩
      have yy1 : y 1 = 0 := by simpa using h1
      have yy2 : y 2 = 0 := by simpa using h2
      ext i; fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,x1,x2,z,z2,yy1,yy2] <;> field_simp <;> ring
  rw [tangent] at quadratic
  have slope : v 0 = -g*(x 0)^2*v 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v 0 - -g*(x 0)^2*v 1)*v 1 = 0 by nlinarith only [quadratic])).resolve_right v1
  let s := b/((1+g*b*x 0)*v 1)
  have scalar : s*((1+g*b*x 0)*v 1) = b := div_mul_cancel₀ b (mul_ne_zero denom v1)
  refine ⟨x+s • v,mem s,?_,?_⟩ <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x1,x2,tangent,slope,zero_add]
  · linear_combination scalar
  · linear_combination -(x 0)*scalar

/-- Only the two points at which the affine transversal goes to infinity can
escape the three-test cap on the fixed generator. -/
lemma normalized_axis_bound :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  ∀ (g : ℝ) (A : Lines) (N : ℕ), (∀ M ∈ A, IsLine M) → RegCap A N →
    (∀ M ∈ A, ∀ x ∈ M, x 0*x 1+x 2+g*(x 2)^2 = 0) →
    (Rich A ∩ Generator g 0).ncard ≤ 2*N+2 := by
  intro Lines IsLine Rich Plane RegCap Generator g A N lines reg on
  let Z := Generator g 0
  let U := Generator g 1
  let W := Generator g 2
  let D := fun b : ℝ => {x ∈ Z | 1+g*b*x 0 = 0}
  have single (b : ℝ) : (D b).Subsingleton := by
    rintro x ⟨xx,hx⟩ y ⟨yy,hy⟩
    have gb : g*b ≠ 0 := by intro zero; simp [zero] at hx
    have prod : (g*b)*(x 0-y 0) = 0 := by linarith only [hx,hy]
    have h0 := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left gb)
    obtain ⟨x1,x2⟩ := xx; obtain ⟨y1,y2⟩ := yy
    simp at x1 x2 y1 y2
    ext i; fin_cases i <;> simp [h0,x1,x2,y1,y2]
  have finiteD (b : ℝ) := (single b).finite
  have dc (b : ℝ) : (D b).ncard ≤ 1 := (Set.ncard_le_one_iff (finiteD b)).mpr (fun hx hy => single b hx hy)
  let T := A.filter fun M => (M ∩ Z).Nonempty ∧ (M ∩ U).Nonempty ∧ (M ∩ W).Nonempty
  have tb : T.card ≤ 2*N := by
    have h := reg Z U W (by
      intro M hm; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl <;> exact generator_line g _) (fun a b c d hn =>
      ⟨generators_separated g (by norm_num : (0:ℝ) ≠ 1) a b c d hn,
       generators_separated g (by norm_num : (0:ℝ) ≠ 2) a b c d hn,
       generators_separated g (by norm_num : (1:ℝ) ≠ 2) a b c d hn⟩)
    have eq : {M | M ∈ A ∧ (M ∩ Z).Nonempty ∧ (M ∩ U).Nonempty ∧ (M ∩ W).Nonempty} = (T : Set (Set (Fin 3 → ℝ))) := by
      ext M; simp [T]
    rwa [eq,Set.ncard_coe_finset] at h
  let Y := {x ∈ Z | ∃ M ∈ T.erase Z, x ∈ M}
  have lf : ∀ M ∈ T.erase Z, IsLine M := fun M hm => lines M (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
  have yc : Y.ncard ≤ (T.erase Z).card := intersections_count _ (generator_line g 0) lf (Finset.notMem_erase _ _)
  have yf : Y.Finite := (finite_two_rich_points (insert Z (T.erase Z)) (by
    intro M hm; rcases Finset.mem_insert.mp hm with rfl | ht; exact generator_line g 0; exact lf _ ht)).subset (by
    rintro x ⟨xz,M,hm,xm⟩
    exact (two_rich_iff_exists_pair _ x).mpr ⟨M,Finset.mem_insert_of_mem hm,Z,Finset.mem_insert_self _ _,(Finset.mem_erase.mp hm).1,xm,xz⟩)
  have cover : Rich A ∩ Z ⊆ Y ∪ D 1 ∪ D 2 := by
    rintro x ⟨hx,xz⟩
    by_cases d1 : 1+g*1*x 0 = 0
    · exact Or.inl (Or.inr ⟨xz,d1⟩)
    by_cases d2 : 1+g*2*x 0 = 0
    · exact Or.inr ⟨xz,d2⟩
    obtain ⟨B,b,F,f,ne,xb,xf⟩ := (two_rich_iff_exists_pair A x).mp hx
    have someLine : ∃ M ∈ A, M ≠ Z ∧ x ∈ M := by
      by_cases bz : B = Z
      · exact ⟨F,f,fun fz => ne (bz.trans fz.symm),xf⟩
      · exact ⟨B,b,bz,xb⟩
    obtain ⟨M,ma,mz,xm⟩ := someLine
    have hit := fun b hb => crossing_meets_generator g b (lines M ma) xm xz mz (on M ma) hb
    exact Or.inl (Or.inl ⟨xz,M,Finset.mem_erase.mpr ⟨mz,Finset.mem_filter.mpr ⟨ma,⟨x,xm,xz⟩,hit 1 d1,hit 2 d2⟩⟩,xm⟩)
  have upper := Set.ncard_le_ncard cover ((yf.union (finiteD 1)).union (finiteD 2))
  have u1 := Set.ncard_union_le (Y ∪ D 1) (D 2)
  have u2 := Set.ncard_union_le Y (D 1)
  have size : (T.erase Z).card ≤ T.card := Finset.card_le_card (Finset.erase_subset _ _)
  have b1 := dc 1; have b2 := dc 2
  change (Rich A ∩ Z).ncard ≤ _
  omega

lemma straight_chart :
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  ∀ {L : Set (Fin 3 → ℝ)}, IsLine L → ∃ e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ), L = e '' {x : (Fin 3 → ℝ) | x 1 = 0 ∧ x 2 = 0} := by
  intro IsLine
  rintro L ⟨p,v,nz,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact nz (funext h)
  let σ := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 3) j)
  let w := σ v
  have w0 : w 0 ≠ 0 := by change v (Equiv.swap 0 j 0) ≠ 0; simpa using hj
  let f : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun := fun x => ![w 0*x 0,x 1+w 1*x 0,x 2+w 2*x 0]
    invFun := fun y => ![y 0/w 0,y 1-w 1*(y 0/w 0),y 2-w 2*(y 0/w 0)]
    left_inv := by intro x; ext i; fin_cases i <;> simp <;> field_simp [w0] <;> ring
    right_inv := by intro x; ext i; fin_cases i <;> simp <;> field_simp [w0] <;> ring
    map_add' := by intro x y; ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
    map_smul' := by intro t x; ext i; fin_cases i <;> simp [Pi.smul_apply] <;> ring }
  let h := f.trans σ.symm
  let e := h.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ p)
  have hw : f ![1,0,0] = w := by ext i; fin_cases i <;> simp [f]
  have hv : h ![1,0,0] = v := by change σ.symm (f _) = v; rw [hw]; exact σ.symm_apply_apply v
  have image (t : ℝ) : e (t • ![(1:ℝ),0,0]) = p+t • v := by
    change h (t • _) + p = _; rw [map_smul,hv,add_comm]
  refine ⟨e,?_⟩
  ext y; constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t • ![(1:ℝ),0,0],by simp [Pi.smul_apply],image t⟩
  · rintro ⟨x,⟨x1,x2⟩,rfl⟩
    have ex : x = x 0 • ![(1:ℝ),0,0] := by ext i; fin_cases i <;> simp [Pi.smul_apply,x1,x2]
    exact ⟨x 0,(congrArg e ex).trans (image _)⟩

lemma low_exponents :
  ∀ {m : Fin 3 →₀ ℕ}, m.sum (fun _ k => k) ≤ 2 → m = 0 ∨
    (∃ i : Fin 3, m = Finsupp.single i 1) ∨ (∃ i j : Fin 3, m = Finsupp.single i 1 + Finsupp.single j 1) := by
  intro m upper
  have sumEq : m 0 + m 1 + m 2 = m.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three,add_assoc]
  by_cases zero : m.sum (fun _ n => n) = 0
  · left; ext i
    have hi := Finset.single_le_sum (f := fun j : Fin 3 => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at hi
    simp only [Finsupp.zero_apply]; omega
  by_cases one : m.sum (fun _ n => n) = 1
  · exact Or.inr (Or.inl ((Finsupp.sum_eq_one_iff m).mp one))
  have two : m.sum (fun _ n => n) = 2 := by omega
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by by_contra! h; have := h 0; have := h 1; have := h 2; omega
  let r := m - Finsupp.single i 1
  have eq : m = r + Finsupp.single i 1 := by
    ext j
    by_cases ij : i = j
    · subst j; simp [r,Finsupp.tsub_apply]; omega
    · simp [r,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (Ne.symm ij)]
  have rsum : r.sum (fun _ n => n) = 1 := by
    conv at two => lhs; arg 1; rw [eq]
    simpa [Finsupp.sum_add_index] using two
  obtain ⟨j,hj⟩ := (Finsupp.sum_eq_one_iff r).mp rsum
  exact Or.inr (Or.inr ⟨j,i,by simpa [hj] using eq⟩)

lemma product_affine_forms :
  let Quad := fun (c : Fin 10 → ℝ) (x : (Fin 3 → ℝ)) => c 0 + c 1*x 0 + c 2*x 1 + c 3*x 2 + c 4*(x 0)^2 + c 5*x 0*x 1 + c 6*x 0*x 2 + c 7*(x 1)^2 + c 8*x 1*x 2 + c 9*(x 2)^2
  let Lin := fun (c : Fin 4 → ℝ) (x : (Fin 3 → ℝ)) => c 0+c 1*x 0+c 2*x 1+c 3*x 2
  ∀ (a b : Fin 4 → ℝ) (s : ℝ), ∃ c : Fin 10 → ℝ, ∀ x : (Fin 3 → ℝ), s*Lin a x*Lin b x = Quad c x := by
  intro Quad Lin a b s
  refine ⟨![s*a 0*b 0, s*(a 0*b 1+a 1*b 0),s*(a 0*b 2+a 2*b 0),s*(a 0*b 3+a 3*b 0),
    s*a 1*b 1,s*(a 1*b 2+a 2*b 1),s*(a 1*b 3+a 3*b 1),s*a 2*b 2,s*(a 2*b 3+a 3*b 2),s*a 3*b 3],?_⟩
  intro x; simp [Lin,Quad]; ring

/-- An arbitrary change of affine coordinates preserves quadraticity. The
support of a polynomial of total degree two has at most two variable factors
per monomial, counting repetitions. -/
lemma quadric_in_chart :
  let Poly := MvPolynomial (Fin 3) ℝ
  let Quad := fun (c : Fin 10 → ℝ) (x : (Fin 3 → ℝ)) => c 0 + c 1*x 0 + c 2*x 1 + c 3*x 2 + c 4*(x 0)^2 + c 5*x 0*x 1 + c 6*x 0*x 2 + c 7*(x 1)^2 + c 8*x 1*x 2 + c 9*(x 2)^2
  ∀ (P : Poly) (e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)), P.totalDegree ≤ 2 →
    ∃ c : Fin 10 → ℝ, ∀ x : (Fin 3 → ℝ), MvPolynomial.eval (e x) P = Quad c x := by
  intro Poly Quad
  let Lin := fun (c : Fin 4 → ℝ) (x : (Fin 3 → ℝ)) => c 0+c 1*x 0+c 2*x 1+c 3*x 2
  intro P e degree
  let co := fun i : Fin 3 => ![e 0 i,e.linear ![1,0,0] i,e.linear ![0,1,0] i,e.linear ![0,0,1] i]
  have coord (i : Fin 3) (x : (Fin 3 → ℝ)) : e x i = Lin (co i) x := by
    have v := congrFun (affine_coordinates e x) i
    simpa [Lin,co,Pi.add_apply,Pi.smul_apply,mul_comm] using v
  let unit : Fin 4 → ℝ := ![1,0,0,0]
  have u (x : (Fin 3 → ℝ)) : Lin unit x = 1 := by simp [Lin,unit]
  have mono (m : Fin 3 →₀ ℕ) (hm : m ∈ P.support) : ∃ c : Fin 10 → ℝ, ∀ x : (Fin 3 → ℝ),
      MvPolynomial.eval (e x) (MvPolynomial.monomial m (P.coeff m)) = Quad c x := by
    rcases low_exponents ((MvPolynomial.le_totalDegree hm).trans degree) with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
    · obtain ⟨c, hc⟩ := product_affine_forms unit unit (P.coeff 0)
      exact ⟨c,fun x => by simpa [← MvPolynomial.C_apply,Lin,Quad,unit] using hc x⟩
    · obtain ⟨c,hc⟩ := product_affine_forms (co i) unit (P.coeff (Finsupp.single i 1))
      refine ⟨c,fun x => ?_⟩
      rw [← MvPolynomial.C_mul_X_eq_monomial,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,coord]
      simpa [Lin,Quad,unit] using hc x
    · obtain ⟨c,hc⟩ := product_affine_forms (co i) (co j) (P.coeff (Finsupp.single i 1+Finsupp.single j 1))
      refine ⟨c,fun x => ?_⟩
      rw [MvPolynomial.monomial_add_single,pow_one,← MvPolynomial.C_mul_X_eq_monomial,map_mul,map_mul,
        MvPolynomial.eval_C,MvPolynomial.eval_X,MvPolynomial.eval_X,coord,coord]
      exact hc x
  have sum (S : Finset (Fin 3 →₀ ℕ)) (sub : S ⊆ P.support) : ∃ c : Fin 10 → ℝ, ∀ x : (Fin 3 → ℝ),
      MvPolynomial.eval (e x) (∑ m ∈ S, MvPolynomial.monomial m (P.coeff m)) = Quad c x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,fun x => by simp [Quad]⟩
    | insert m S missing ih =>
      obtain ⟨a,ha⟩ := mono m (sub (Finset.mem_insert_self _ _))
      obtain ⟨b,hb⟩ := ih (fun t ht => sub (Finset.mem_insert_of_mem ht))
      refine ⟨a+b,fun x => ?_⟩
      rw [Finset.sum_insert missing,map_add,ha,hb]
      simp only [Quad,Pi.add_apply]; ring
  obtain ⟨c,hc⟩ := sum P.support (Finset.Subset.refl _)
  refine ⟨c,fun x => ?_⟩
  conv_lhs => rw [P.as_sum]
  exact hc x

lemma binary_quadratic_directions :
  ∀ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) → ∃ u v w k : ℝ,
    (u ≠ 0 ∨ v ≠ 0) ∧ (w ≠ 0 ∨ k ≠ 0) ∧ ∀ y z : ℝ,
    A*y^2+B*y*z+C*z^2 = 0 → u*y+v*z = 0 ∨ w*y+k*z = 0 := by
  intro A B C nz
  by_cases a : A = 0
  · obtain h | h | h := nz
    · contradiction
    · refine ⟨0,1,B,C,by norm_num,Or.inl h,?_⟩
      intro y z eq; have prod : z*(B*y+C*z) = 0 := by rw [a] at eq; linarith only [eq]
      simpa using mul_eq_zero.mp prod
    · refine ⟨0,1,B,C,by norm_num,Or.inr h,?_⟩
      intro y z eq; have prod : z*(B*y+C*z) = 0 := by rw [a] at eq; linarith only [eq]
      simpa using mul_eq_zero.mp prod
  by_cases root : ∃ t : ℝ, A*t^2+B*t+C=0
  · obtain ⟨t,ht⟩ := root
    refine ⟨1,-t,A,B+A*t,by norm_num,Or.inl a,?_⟩
    intro y z eq
    have prod : (1*y + -t*z)*(A*y+(B+A*t)*z) = 0 := by linear_combination eq-z^2*ht
    exact mul_eq_zero.mp prod
  · refine ⟨0,1,0,1,by norm_num,by norm_num,?_⟩
    intro y z eq; by_cases hz : z = 0
    · simp [hz]
    · exact (root ⟨y/z,by field_simp [hz]; linear_combination eq⟩).elim

/-- Two genuine planes through a line account for at most `2N` rich points
along it. One extra point allows a cone vertex or a singular tangent plane. -/
lemma two_plane_contacts :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  ∀ (A : Lines) (N : ℕ) (L S T : Set (Fin 3 → ℝ)) (o : (Fin 3 → ℝ)), IsLine L → (∀ M ∈ A, IsLine M) →
    {M | M ∈ A ∧ M ⊆ S}.ncard ≤ N → {M | M ∈ A ∧ M ⊆ T}.ncard ≤ N →
    (∀ x ∈ L, x ≠ o → ∀ M ∈ A, x ∈ M → M ⊆ S ∨ M ⊆ T) → (Rich A ∩ L).ncard ≤ 2*N+1 := by
  intro Lines IsLine Rich A N L S T o lin lines one two capture
  let F := A.filter fun M => M ⊆ S
  let G := A.filter fun M => M ⊆ T
  let H := (F ∪ G).erase L
  have cardFilter (X : Set (Fin 3 → ℝ)) : {M | M ∈ A ∧ M ⊆ X}.ncard = (A.filter fun M => M ⊆ X).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [cardFilter] at one two
  have fsize : F.card ≤ N := one; have gsize : G.card ≤ N := two
  have hsize : H.card ≤ 2*N := calc H.card ≤ (F ∪ G).card := Finset.card_le_card (Finset.erase_subset _ _)
                                    _ ≤ F.card+G.card := Finset.card_union_le _ _
                                    _ ≤ _ := by omega
  have sub : H ⊆ A := (Finset.erase_subset _ _).trans (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  let Y := {x ∈ L | ∃ M ∈ H, x ∈ M}
  have bound : Y.ncard ≤ H.card := intersections_count H lin (fun M hm => lines M (sub hm)) (Finset.notMem_erase _ _)
  have finiteY : Y.Finite := (finite_two_rich_points (insert L H) (by
    intro M hm; rcases Finset.mem_insert.mp hm with rfl | ht; exact lin; exact lines M (sub ht))).subset (by
    rintro x ⟨xl,M,hm,xm⟩
    exact (two_rich_iff_exists_pair _ x).mpr ⟨M,Finset.mem_insert_of_mem hm,L,Finset.mem_insert_self _ _,(Finset.mem_erase.mp hm).1,xm,xl⟩)
  have cover : Rich A ∩ L ⊆ Y ∪ {o} := by
    rintro x ⟨hx,xl⟩; by_cases xo : x = o
    · exact Or.inr xo
    obtain ⟨B,b,F',f,ne,xb,xf⟩ := (two_rich_iff_exists_pair A x).mp hx
    have other : ∃ M ∈ A, M ≠ L ∧ x ∈ M := by
      by_cases bl : B = L
      · exact ⟨F',f,fun fl => ne (bl.trans fl.symm),xf⟩
      · exact ⟨B,b,bl,xb⟩
    obtain ⟨M,ma,ml,xm⟩ := other
    refine Or.inl ⟨xl,M,Finset.mem_erase.mpr ⟨ml,?_⟩,xm⟩
    rcases capture x xl xo M ma xm with s | t
    · exact Finset.mem_union_left G (Finset.mem_filter.mpr ⟨ma,s⟩)
    · exact Finset.mem_union_right F (Finset.mem_filter.mpr ⟨ma,t⟩)
  have upper := Set.ncard_le_ncard cover (finiteY.union (Set.finite_singleton o))
  have sum := Set.ncard_union_le Y ({o} : Set (Fin 3 → ℝ))
  simp only [Set.ncard_singleton] at sum
  omega

/-- A proportional pair of normal linear forms gives one fixed tangent plane
away from one vertex. If both normal forms vanish, a binary quadratic gives
at most two directions for the planes. -/
lemma singular_pencil :
  ∀ a b e f A B C : ℝ, a*f-b*e = 0 →
    (a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 ∨ A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) →
    ∃ u v w k t₀ : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ (w ≠ 0 ∨ k ≠ 0) ∧
    ∀ t h y z : ℝ, t ≠ t₀ → (a*t+e)*y+(b*t+f)*z = 0 →
      h*(a*y+b*z)+A*y^2+B*y*z+C*z^2 = 0 → u*y+v*z = 0 ∨ w*y+k*z = 0 := by
  intro a b e f A B C det nz
  by_cases an : a ≠ 0
  · refine ⟨a,b,a,b,-e/a,Or.inl an,Or.inl an,?_⟩
    intro t h y z tn tangent _
    have non : a*t+e ≠ 0 := by intro z; apply tn; field_simp [an]; linarith only [z]
    have prod : (a*t+e)*(a*y+b*z) = 0 := by linear_combination a*tangent-z*det
    exact Or.inl ((mul_eq_zero.mp prod).resolve_left non)
  have az := not_ne_iff.mp an; subst a
  by_cases bn : b ≠ 0
  · have ez : e = 0 := by apply (mul_eq_zero.mp (show b*e=0 by linarith only [det])).resolve_left bn
    subst e
    refine ⟨0,b,0,b,-f/b,Or.inr bn,Or.inr bn,?_⟩
    intro t h y z tn tangent _
    have non : b*t+f ≠ 0 := by intro eq; apply tn; field_simp [bn]; linarith only [eq]
    have zero : z = 0 := (mul_eq_zero.mp (by simpa using tangent : (b*t+f)*z=0)).resolve_left non
    simp [zero]
  have bz := not_ne_iff.mp bn; subst b
  by_cases ef : e ≠ 0 ∨ f ≠ 0
  · refine ⟨e,f,e,f,0,ef,ef,?_⟩; intro t h y z _ tangent _; exact Or.inl (by simpa using tangent)
  push Not at ef; obtain ⟨rfl,rfl⟩ := ef
  obtain ⟨u,v,w,k,h1,h2,h3⟩ := binary_quadratic_directions A B C (by simpa using nz)
  exact ⟨u,v,w,k,0,h1,h2,fun t h y z _ _ second => h3 y z (by simpa using second)⟩

lemma chart_axis_card :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Axis := {x : (Fin 3 → ℝ) | x 1 = 0 ∧ x 2 = 0}
  ∀ {e : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)} {A B : Lines} {L : Set (Fin 3 → ℝ)}, L = e '' Axis → Rich B = e ⁻¹' Rich A →
    (Rich A ∩ L).ncard = (Rich B ∩ Axis).ncard := by
  intro Lines Rich Axis e A B L line points
  have equality : e ⁻¹' (Rich A ∩ L) = Rich B ∩ Axis := by
    rw [Set.preimage_inter,line,Set.preimage_image_eq _ e.injective,← points]
  rw [← equality]
  exact (Set.ncard_preimage_of_injective_subset_range e.injective (by rw [e.surjective.range_eq]; exact Set.subset_univ _)).symm

/-- In transverse normal coordinates `r=a*y+b*z` and `s=e*y+f*z`, a shear
in the generator direction removes the `r²` and `rs` coefficients. -/
lemma regular_pencil_chart :
  let Axis := {x : (Fin 3 → ℝ) | x 1 = 0 ∧ x 2 = 0}
  let Eqn := fun (a b e f u v w : ℝ) (x : (Fin 3 → ℝ)) => x 0*(a*x 1+b*x 2)+e*x 1+f*x 2+u*(x 1)^2+v*x 1*x 2+w*(x 2)^2
  ∀ a b e f u v w : ℝ, a*f-b*e ≠ 0 → ∃ (T : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (g : ℝ),
    T '' Axis = Axis ∧ ∀ x : (Fin 3 → ℝ), Eqn a b e f u v w (T x) = x 0*x 1+x 2+g*(x 2)^2 := by
  intro Axis Eqn a b e f u v w non
  let d := a*f-b*e
  have dn : d ≠ 0 := non
  let U := (u*f^2-v*f*e+w*e^2)/d^2
  let crossCoef := (-2*u*f*b+v*(f*a+b*e)-2*w*e*a)/d^2
  let g := (u*b^2-v*b*a+w*a^2)/d^2
  let T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun := fun x => ![x 0-U*x 1-crossCoef*x 2,(f*x 1-b*x 2)/d,(-e*x 1+a*x 2)/d]
    invFun := fun y => ![y 0+U*(a*y 1+b*y 2)+crossCoef*(e*y 1+f*y 2),a*y 1+b*y 2,e*y 1+f*y 2]
    left_inv := by intro x; ext i; fin_cases i <;> simp <;> field_simp [dn] <;> (try dsimp only [d]) <;> ring
    right_inv := by intro y; ext i; fin_cases i <;> simp <;> field_simp [dn] <;> (try dsimp only [d]) <;> ring
    map_add' := by intro x y; ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
    map_smul' := by intro t x; ext i; fin_cases i <;> simp [Pi.smul_apply] <;> ring }
  refine ⟨T.toAffineEquiv,g,?_,?_⟩
  · have fixes (x : (Fin 3 → ℝ)) (hx : x ∈ Axis) : T x = x := by
      obtain ⟨h1,h2⟩ := hx; ext i; fin_cases i <;> simp [T,h1,h2]
    exact Set.ext fun y => ⟨fun ⟨x,hx,xy⟩ => (show x=y from (fixes x hx).symm.trans xy) ▸ hx,
      fun hy => ⟨y,hy,fixes y hy⟩⟩
  · intro x
    let Y := (f*x 1-b*x 2)/d
    let Z := (-e*x 1+a*x 2)/d
    have rcoord : a*Y+b*Z=x 1 := by dsimp only [Y,Z]; field_simp [dn] <;> (try dsimp only [d]) <;> ring
    have scoord : e*Y+f*Z=x 2 := by dsimp only [Y,Z]; field_simp [dn] <;> (try dsimp only [d]) <;> ring
    have quadratic : u*Y^2+v*Y*Z+w*Z^2=U*(x 1)^2+crossCoef*x 1*x 2+g*(x 2)^2 := by
      dsimp only [Y,Z,U,crossCoef,g]; field_simp [dn]; ring
    change (x 0-U*x 1-crossCoef*x 2)*(a*Y+b*Z)+e*Y+f*Z+u*Y^2+v*Y*Z+w*Z^2 = _
    rw [rcoord]; linear_combination scoord+quadratic

lemma regular_axis_count :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Axis := {x : (Fin 3 → ℝ) | x 1 = 0 ∧ x 2 = 0}
  let Eqn := fun (a b e f u v w : ℝ) (x : (Fin 3 → ℝ)) => x 0*(a*x 1+b*x 2)+e*x 1+f*x 2+u*(x 1)^2+v*x 1*x 2+w*(x 2)^2
  ∀ (A : Lines) (N : ℕ) (a b e f u v w : ℝ), a*f-b*e ≠ 0 → (∀ L ∈ A, IsLine L) →
    PlaneCap A N → RegCap A N → (∀ L ∈ A, ∀ x ∈ L, Eqn a b e f u v w x = 0) →
    (Rich A ∩ Axis).ncard ≤ 2*N+2 := by
  intro Lines IsLine Rich Plane PlaneCap RegCap Axis Eqn
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  intro A N a b e f u v w non lines pc rc on
  obtain ⟨T,g,axis,form⟩ := regular_pencil_chart a b e f u v w non
  let B := A.image (fun L : Set (Fin 3 → ℝ) => T ⁻¹' L)
  obtain ⟨lineB,_,capB,rich⟩ := pull_family T A N lines pc rc
  have bOn (L : Set (Fin 3 → ℝ)) (l : L ∈ B) (x : (Fin 3 → ℝ)) (xl : x ∈ L) : x 0*x 1+x 2+g*(x 2)^2=0 := by
    obtain ⟨M,ma,rfl⟩ := Finset.mem_image.mp l
    exact (form x).symm.trans (on M ma (T x) xl)
  have ax : Generator g 0 = Axis := by ext x; simp [Generator,Axis]
  have count := normalized_axis_bound g B N lineB capB bOn
  change (Rich B ∩ Generator g 0).ncard ≤ _ at count
  rw [ax] at count
  exact (chart_axis_card (e := T) (A := A) (B := B) axis.symm rich).le.trans count

lemma quadratic_count_on_axis :
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Axis := {x : (Fin 3 → ℝ) | x 1 = 0 ∧ x 2 = 0}
  let Eqn := fun (a b e f u v w : ℝ) (x : (Fin 3 → ℝ)) => x 0*(a*x 1+b*x 2)+e*x 1+f*x 2+u*(x 1)^2+v*x 1*x 2+w*(x 2)^2
  ∀ (A : Lines) (N : ℕ) (a b e f u v w : ℝ),
    (a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
    (∀ L ∈ A, IsLine L) → PlaneCap A N → RegCap A N →
    (∀ L ∈ A, ∀ x ∈ L, Eqn a b e f u v w x = 0) → (Rich A ∩ Axis).ncard ≤ 2*N+2 := by
  intro Lines IsLine Rich Plane PlaneCap RegCap Axis Eqn
  let Poly := MvPolynomial (Fin 3) ℝ
  let On := fun (P : Poly) (L : Set (Fin 3 → ℝ)) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Generator := fun (g b : ℝ) => {x : (Fin 3 → ℝ) | x 1 = b*(1+g*x 2) ∧ x 2 = -b*x 0}
  intro A N a b e f u v w nz lines pc rc on
  by_cases det : a*f-b*e = 0
  · obtain ⟨i,j,k,m,t₀,one,two,capture⟩ := singular_pencil a b e f u v w det nz
    let o : (Fin 3 → ℝ) := ![t₀,0,0]
    have ax : Generator 0 0 = Axis := by ext x; simp [Generator,Axis]
    have lin : IsLine Axis := ax ▸ generator_line 0 0
    have localCap := two_plane_contacts A N Axis (Plane 0 i j 0) (Plane 0 k m 0) o lin lines
      (pc 0 i j 0 (Or.inr one)) (pc 0 k m 0 (Or.inr two))
    apply (localCap ?_).trans (by omega)
    rintro x ⟨x1,x2⟩ xo M ma xm
    have xt : x 0 ≠ t₀ := by
      intro eq; apply xo; ext s; fin_cases s <;> simp [o,x1,x2,eq]
    obtain ⟨d,_,shape⟩ := line_from_incident_point (lines M ma) xm
    have through (s : ℝ) : x+s • d ∈ M := shape ▸ ⟨s,rfl⟩
    have hp := on M ma _ (through 1); have hm := on M ma _ (through (-1))
    simp only [Eqn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,x1,x2] at hp hm
    have first : (a*x 0+e)*d 1+(b*x 0+f)*d 2=0 := by linear_combination hp/2-hm/2
    have second : d 0*(a*d 1+b*d 2)+u*(d 1)^2+v*d 1*d 2+w*(d 2)^2=0 := by linear_combination hp/2+hm/2
    have incl (r s : ℝ) (dir : r*d 1+s*d 2=0) : M ⊆ Plane 0 r s 0 := by
      rw [shape]; rintro y ⟨t,rfl⟩; change _+_+_+_ = 0
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x1,x2,zero_add,zero_mul,add_zero]
      linear_combination t*dir
    exact (capture (x 0) (d 0) (d 1) (d 2) xt first second).imp (incl i j) (incl k m)
  · exact regular_axis_count A N a b e f u v w det lines pc rc on

/-- On any nonzero real quadric, a single generator supports at most `2N+2`
two-rich points under the stated caps. This also covers reducible quadrics. -/
lemma quadric_generator_count :
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set (Fin 3 → ℝ)) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A : Lines) (N : ℕ), P ≠ 0 → P.totalDegree ≤ 2 →
    (∀ L ∈ A, IsLine L) → Supports P A → PlaneCap A N → RegCap A N →
    ∀ L ∈ A, (Rich A ∩ L).ncard ≤ 2*N+2 := by
  intro Poly Lines IsLine On Rich Plane PlaneCap RegCap Supports
  let Eqn := fun (a b e f u v w : ℝ) (x : (Fin 3 → ℝ)) => x 0*(a*x 1+b*x 2)+e*x 1+f*x 2+u*(x 1)^2+v*x 1*x 2+w*(x 2)^2
  let Quad := fun (c : Fin 10 → ℝ) (x : (Fin 3 → ℝ)) => c 0 + c 1*x 0 + c 2*x 1 + c 3*x 2 + c 4*(x 0)^2 + c 5*x 0*x 1 + c 6*x 0*x 2 + c 7*(x 1)^2 + c 8*x 1*x 2 + c 9*(x 2)^2
  intro P A N nz degree lines on pc rc L la
  obtain ⟨e,locus⟩ := straight_chart (lines L la)
  let B := A.image (fun M : Set (Fin 3 → ℝ) => e ⁻¹' M)
  obtain ⟨lineB,pb,rb,points⟩ := pull_family e A N lines pc rc
  obtain ⟨c,ec⟩ := quadric_in_chart P e degree
  have ax (t : ℝ) : Quad c ![t,0,0] = 0 := by
    have point : e ![t,0,0] ∈ L := locus ▸ ⟨![t,0,0],by simp,rfl⟩
    exact (ec _).symm.trans (on L la _ point)
  have z0 := ax 0; have z1 := ax 1; have zn := ax (-1)
  simp [Quad] at z0 z1 zn
  have zlin : c 1 = 0 := by linarith only [z0,z1,zn]
  have zsq : c 4 = 0 := by linarith only [z0,z1,zn]
  have form (x : (Fin 3 → ℝ)) : MvPolynomial.eval (e x) P = Eqn (c 5) (c 6) (c 2) (c 3) (c 7) (c 8) (c 9) x := by
    exact (ec x).trans (by simp [Quad,Eqn,z0,zlin,zsq]; ring)
  have non : c 5 ≠ 0 ∨ c 6 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ c 7 ≠ 0 ∨ c 8 ≠ 0 ∨ c 9 ≠ 0 := by
    by_contra! vanish
    obtain ⟨z5,z6,z2,z3,z7,z8,z9⟩ := vanish
    apply nz; apply MvPolynomial.funext
    intro y; obtain ⟨x,rfl⟩ := e.surjective y
    simpa [Eqn,z5,z6,z2,z3,z7,z8,z9] using form x
  have supportB : ∀ M ∈ B, ∀ x ∈ M, Eqn (c 5) (c 6) (c 2) (c 3) (c 7) (c 8) (c 9) x = 0 := by
    intro M mm x hx; obtain ⟨T,ta,rfl⟩ := Finset.mem_image.mp mm
    exact (form x).symm.trans (on T ta (e x) hx)
  rw [chart_axis_card (e := e) (A := A) (B := B) locus points]
  exact quadratic_count_on_axis B N _ _ _ _ _ _ _ non lineB pb rb supportB

lemma low_degree_count :
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set (Fin 3 → ℝ))
  let IsLine := fun L : Set (Fin 3 → ℝ) => ∃ p d : (Fin 3 → ℝ), d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set (Fin 3 → ℝ)) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : (Fin 3 → ℝ) | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : (Fin 3 → ℝ) | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set (Fin 3 → ℝ),
    (∀ T ∈ ({L,M,K} : Set (Set (Fin 3 → ℝ))), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A : Lines) (N : ℕ), P ≠ 0 → P.totalDegree ≤ 2 →
    (∀ L ∈ A, IsLine L) → Supports P A → PlaneCap A N → RegCap A N →
    (Rich A).ncard ≤ A.card*(2*N+2) := by
  intro Poly Lines IsLine On Rich Plane PlaneCap RegCap Supports P A N nz degree lines on pc rc
  have finite := finite_two_rich_points A lines
  apply cover_bound A (fun L => Rich A ∩ L) (2*N+2) (S := Rich A)
  · intro x hx; obtain ⟨L,la,_,_,_,xl,_⟩ := (two_rich_iff_exists_pair A x).mp hx; exact ⟨L,la,hx,xl⟩
  · exact fun L _ => finite.inter_of_left L
  · exact quadric_generator_count P A N nz degree lines on pc rc

lemma irreducible_degree_pos :
  let Poly := MvPolynomial (Fin 3) ℝ
  ∀ {P : Poly}, Irreducible P → 0 < P.totalDegree := by
  intro Poly P ir
  by_contra! zero
  have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp zero)
  have nz : P.coeff 0 ≠ 0 := fun h => ir.ne_zero (eq.trans (by simp [h]))
  exact ir.not_isUnit (eq ▸ (isUnit_iff_ne_zero.mpr nz).map MvPolynomial.C)

/-- A polynomial whose irreducible factors are planes and quadrics needs no
exceptional lines, irrespective of its total degree or repeated factors. -/
lemma products_of_quadrics :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Plane := fun (a b c d : ℝ) => {x : V | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set V,
    (∀ T ∈ ({L,M,K} : Set (Set V)), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  ∀ (P : Poly) (A : Lines) (N : ℕ), P ≠ 0 →
    (∀ F : Poly, F ∣ P → Irreducible F → F.totalDegree ≤ 2) →
    (∀ L ∈ A, IsLine L) → Supports P A → PlaneCap A N → RegCap A N →
    (Rich A).ncard ≤ 2*(A.card*P.totalDegree+A.card*N) := by
  intro V Poly Lines IsLine On Rich Plane PlaneCap RegCap Supports
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  intro P A N ne factors lines on pc rc
  have localEstimate (F : Poly) (B : Lines) (dvd : F ∣ P) (ir : Irreducible F)
      (lb : ∀ M ∈ B, IsLine M) (ob : Supports F B) (pb : PlaneCap B N) (rb : RegCap B N) : Estimate 0 2 F.totalDegree N B := by
    apply no_exceptions
    have pos := irreducible_degree_pos ir
    have basic := low_degree_count F B N ir.ne_zero (factors F dvd ir) lb ob pb rb
    have margin : 2*N+2 ≤ 2*(F.totalDegree+N) := by omega
    calc (Rich B).ncard ≤ B.card*(2*N+2) := basic
      _ ≤ B.card*(2*(F.totalDegree+N)) := Nat.mul_le_mul_left _ margin
      _ = _ := by ring
  obtain ⟨E,_,zero,bound⟩ := reduce_to_irreducibles (by decide : 1 ≤ 2) P localEstimate A ne lines on pc rc
  have empty : E = ∅ := Finset.card_eq_zero.mp (by simpa using zero)
  have richEmpty : Rich ∅ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx; obtain ⟨L,hL,_⟩ := (two_rich_iff_exists_pair ∅ x).mp hx; exact Finset.notMem_empty L hL
  change (Poor A E).ncard ≤ _ at bound
  simpa [Poor,empty,richEmpty] using bound

lemma irreducible_estimate :
  let V := Fin 3 → ℝ
  let Poly := MvPolynomial (Fin 3) ℝ
  let Lines := Finset (Set V)
  let IsLine := fun L : Set V => ∃ p d : V, d ≠ 0 ∧ L = {x | ∃ t : ℝ, x = p + t • d}
  let On := fun (P : Poly) (L : Set V) => ∀ x ∈ L, MvPolynomial.eval x P = 0
  let Rich := fun (A : Lines) => {x : V | 2 ≤ {L | L ∈ A ∧ x ∈ L}.ncard}
  let Poor := fun (A E : Lines) => Rich A \ Rich E
  let Plane := fun (a b c d : ℝ) => {x : V | a*x 0 + b*x 1 + c*x 2 + d = 0}
  let PlaneCap := fun (A : Lines) (N : ℕ) => ∀ a b c d : ℝ,
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → {L | L ∈ A ∧ L ⊆ Plane a b c d}.ncard ≤ N
  let RegCap := fun (A : Lines) (N : ℕ) => ∀ L M K : Set V,
    (∀ T ∈ ({L,M,K} : Set (Set V)), IsLine T) →
    (∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ¬(L ⊆ Plane a b c d ∧ M ⊆ Plane a b c d) ∧
      ¬(L ⊆ Plane a b c d ∧ K ⊆ Plane a b c d) ∧
      ¬(M ⊆ Plane a b c d ∧ K ⊆ Plane a b c d)) →
    {T | T ∈ A ∧ (T ∩ L).Nonempty ∧ (T ∩ M).Nonempty ∧ (T ∩ K).Nonempty}.ncard ≤ 2*N
  let Supports := fun (P : Poly) (A : Lines) => ∀ L ∈ A, On P L
  let Estimate := fun (K C d N : ℕ) (A : Lines) =>
    ∃ E : Lines, E ⊆ A ∧ E.card ≤ K*d^2 ∧ (Poor A E).ncard ≤ C*(A.card*d + A.card*N)
  H1 → H2 → ∀ (N : ℕ) (P : Poly) (A : Lines), Irreducible P → (∀ L ∈ A, IsLine L) →
    Supports P A → PlaneCap A N → RegCap A N → Estimate 11 11 P.totalDegree N A := by
  intro V Poly Lines IsLine On Rich Poor Plane PlaneCap RegCap Supports Estimate h1 h2 N P A ir lines on pc rc
  by_cases low : P.totalDegree ≤ 2
  · apply no_exceptions
    have pos := irreducible_degree_pos ir
    have margin : 2*N+2 ≤ 11*(P.totalDegree+N) := by omega
    calc (Rich A).ncard ≤ A.card*(2*N+2) := low_degree_count P A N ir.ne_zero low lines on pc rc
      _ ≤ A.card*(11*(P.totalDegree+N)) := Nat.mul_le_mul_left _ margin
      _ = _ := by ring
  exact high_degree_estimate h1 h2 P A N ir (by omega) lines on

theorem main : H1 → H2 → OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H1_R1.H2 := by
  intro h1 h2
  refine ⟨11,by norm_num,?_⟩
  intro N D P A _ _ pne deg lines on pc rc
  obtain ⟨E,sub,small,count⟩ := reduce_to_irreducibles (by decide : 1 ≤ 11) P
    (fun F B _ => irreducible_estimate h1 h2 N F B) A pne lines on pc rc
  refine ⟨E,sub,?_,?_⟩
  · have bd := small.trans (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left deg 2))
    exact_mod_cast bd
  · have bd := count.trans (Nat.mul_le_mul_left 11 (Nat.add_le_add_right (Nat.mul_le_mul_left A.card deg) (A.card*N)))
    exact_mod_cast bd

end

end OMA.R_Erdos95_erdos_95_variants_guth_katz_R1_H1_R1_H2_R1
