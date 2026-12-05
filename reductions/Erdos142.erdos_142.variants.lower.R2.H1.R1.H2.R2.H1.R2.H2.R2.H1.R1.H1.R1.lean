import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1

/-!
For a finite set A in [1,N], write a=|A|. For each nonempty U ⊆ A,
write u=|U|, let c use q colors on U and set R=floor(Nu³/a³).
The sieve accepts any prescribed family of triples and avoids only that family.
The lattice deduction takes the family of all positive triples on U.
A counterexample must survive the following test on every nonempty
subset U and for every recoloring. If q²u ≤ R, its number T(c) of monochromatic
three-term progressions must exceed floor(R/q²)²/u. In the uncolored
case U=A this forces T > N²/a, which can exceed any fixed multiple of N.

It must also contain, in every such colored subset, vertex-disjoint
monochromatic triples whose uncovered deficit satisfies
2^210 N (u-3|M|)² < a³q². This matching obstruction follows here by
greedily packing triples, deleting their vertices, and choosing the
largest remaining color class. Packing a second time on the distinct
centers gives a second matching with its own uncovered-deficit bound.
Each edge in this second matching yields nine distinct points of one color,
in three disjoint triples whose centers also form a triple. Since the
matching condition holds on every nonempty subset of A, it can be
reapplied to each successive set of centers. If a³q² ≤ 2^202 N u²,
the second matching has at least u/12 triples, so the resulting
nine-point configurations together cover at least three quarters of U. The lattice certificate on any extracted
independent subset uses its unit coordinate vectors.

For the uncolored relative extraction theorem see Pohoata and Roche-Newton,
Four-term progression free sets with three-term progressions in all large
subsets, Proposition 6.7, https://doi.org/10.1002/rsa.21042, and
the upstream proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H2.
For the family of all induced triples, the colored bound with an
unspecified absolute constant also follows
by choosing a class of size at least u/(2q) with at most 2T(c)/u triples
per vertex. This averaging counts every triple in the class. The
prescribed-family sieve instead charges only the designated triples.
The explicit constant in H1 uses a seed of 2^175 points in
[0,2^224), from Mathlib’s Behrend bound at dimension 32 and side 64.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H1.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H1.R1.H1
-- Credit: @sarrazola

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1_H1_R1


open Finset Erdos142

private theorem maximal_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (edge : α → Finset β) (nonempty : ∀ p ∈ E, (edge p).Nonempty) :
    ∃ M ⊆ E, (M : Set α).PairwiseDisjoint edge ∧
      ∀ p ∈ E, ¬Disjoint (edge p) (M.biUnion edge) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert p E hp ih =>
    obtain ⟨M,hM,hpd,hcov⟩ := ih (fun x hx => nonempty x (mem_insert_of_mem hx))
    by_cases h : Disjoint (edge p) (M.biUnion edge)
    · refine ⟨insert p M, insert_subset_insert _ hM, ?_, ?_⟩
      · rw [coe_insert,Set.pairwiseDisjoint_insert]
        exact ⟨hpd,fun x hx _ => h.mono_right (subset_biUnion_of_mem edge hx)⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · obtain ⟨v,hv⟩ := nonempty q (mem_insert_self ..)
          exact Finset.not_disjoint_iff.mpr ⟨v,hv,mem_biUnion.mpr ⟨q,mem_insert_self ..,hv⟩⟩
        · exact fun he => hcov _ hq (he.mono_right (by
          intro x hx
          obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨v,mem_insert_of_mem hv,hx⟩))
    · refine ⟨M, hM.trans (subset_insert _ _), hpd, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact h
      · exact hcov q hq

private theorem packing (A : Finset ℕ) (N K mass : ℕ) (c : ℕ → ℕ) (hMass : 0 < mass) (ha : A.Nonempty) :
    let q := (A.image c).card
    let T := (A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A
    let E := T.filter fun p => c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)
    (∃ V ⊆ A, V.Nonempty ∧
      ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) = ∅ ∧
      mass^3 ≤ K*N*V.card^2) ∨
    ∃ M ⊆ E, (M : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => {p.1,p.1+p.2,p.1+2*p.2} : ℕ × ℕ → Finset ℕ) ∧ K*N*(A.card-3*M.card)^2 < mass^3*q^2 := by
  classical
  intro q T E
  let edge := fun p : ℕ × ℕ => ({p.1,p.1+p.2,p.1+2*p.2} : Finset ℕ)
  obtain ⟨M,hM,hpd,hcov⟩ := maximal_matching E edge (fun p _ => ⟨p.1,by simp [edge]⟩)
  by_cases h : K*N*(A.card-3*M.card)^2 < mass^3*q^2
  · exact Or.inr ⟨M,hM,hpd,h⟩
  apply Or.inl
  let U := A \ M.biUnion edge
  have hu : U ⊆ A := sdiff_subset
  have hc : (M.biUnion edge).card ≤ 3*M.card := by
    calc
      _ ≤ ∑ p ∈ M, (edge p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ M, 3 := by
        apply sum_le_sum
        intro p _
        unfold edge
        exact (card_insert_le _ _).trans (by
          have h2 := card_insert_le (p.1+p.2) ({p.1+2*p.2} : Finset ℕ)
          simp only [card_singleton] at h2
          omega)
      _ = _ := by simp [Nat.mul_comm]
  have usz : A.card - 3*M.card ≤ U.card := by
    have h := card_le_card_sdiff_add_card (s:=A) (t:=M.biUnion edge)
    dsimp [U]; omega
  have hth : mass^3*q^2 ≤ K*N*U.card^2 :=
    (le_of_not_gt h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left usz 2))
  have qpos : 0 < q := card_pos.mpr (ha.image c)
  have une : U.Nonempty := by
    by_contra! he
    rw [he] at hth
    simp [hMass.ne',qpos.ne'] at hth
  let Q := U.image c
  let B := fun i => U.filter fun x => c x = i
  obtain ⟨i,hi,top⟩ := exists_max_image Q (fun j => (B j).card) (une.image c)
  have sumB : ∑ j ∈ Q, (B j).card = U.card := by
    rw [show (∑ j ∈ Q, (B j).card) = _ from sum_card_fiberwise_eq_card_filter U Q c]
    congr 1
    exact filter_true_of_mem fun x hx => mem_image_of_mem _ hx
  have ub : U.card ≤ q*(B i).card := by
    rw [←sumB]
    calc
      _ ≤ ∑ _j ∈ Q, (B i).card := sum_le_sum fun j hj => top j hj
      _ = Q.card*(B i).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (image_subset_image hu))
  have bne : (B i).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine ⟨B i,(filter_subset _ _).trans hu,bne,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h0,ht⟩ := mem_product.mp h0
    obtain ⟨u0,c0⟩ := mem_filter.mp h0
    obtain ⟨u1,c1⟩ := mem_filter.mp h1
    obtain ⟨u2,c2⟩ := mem_filter.mp h2
    obtain ⟨a0,z0⟩ := mem_sdiff.mp u0
    obtain ⟨a1,z1⟩ := mem_sdiff.mp u1
    obtain ⟨a2,z2⟩ := mem_sdiff.mp u2
    have he : p ∈ E := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨a0,ht⟩,a1,a2⟩,c0.trans c1.symm,c0.trans c2.symm⟩
    apply hcov p he
    rw [Finset.disjoint_left]; intro x hx
    simp only [edge,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · apply Nat.le_of_mul_le_mul_right (c:=q^2) _ (by positivity)
    have hh := Nat.mul_le_mul_left (K*N) (Nat.pow_le_pow_left ub 2)
    rw [mul_pow] at hh
    simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hth.trans hh

private theorem unit_model {A V : Finset ℕ} {N K : ℕ} (sub : A ⊆ Icc 1 N)
    (hV : V ⊆ A) (vne : V.Nonempty)
    (free : ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) = ∅)
    (cost : A.card^3 ≤ K*N*V.card^2) :
    ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)), Set.InjOn φ (V : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ V → a+t ∈ V → a+2*t ∈ V →
        (¬ ∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t) ∈ E) ∧
      A.card^3*((V.image fun x => ∑ i, (φ x i)^2).card)^2*(V.card+E.card) ≤ K*N*V.card^3 := by
  classical
  let φ : ℕ → Fin (N+1) → ℤ := fun x i => if i.val = x then 1 else 0
  have ble : ∀ {x}, x ∈ V → x ≤ N := fun hx => (mem_Icc.mp (sub (hV hx))).2
  refine ⟨N+1,φ,∅,?_,?_,?_⟩
  · intro x hx y _ hxy
    have z := congrFun hxy (⟨x, by have := ble hx; omega⟩ : Fin (N+1))
    by_contra hne
    simp [φ,hne] at z
  · intro a t ht h0 h1 h2 _
    have hbound := ble h2
    have hg : (a,t) ∈ (V ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨h0, mem_Icc.mpr ⟨ht,by omega⟩⟩, h1,h2⟩
    simp [free] at hg
  · have hconst (x) (hx : x ∈ V) : ∑ i, (φ x i)^2 = 1 := by
      let j : Fin (N+1) := ⟨x, by have := ble hx; omega⟩
      rw [sum_eq_single j]
      · simp [φ,j]
      · intro i _ hij
        simp [φ, show i.val ≠ x from fun hh => hij (Fin.ext hh)]
      · simp
    have hi : (V.image (fun x => ∑ i, (φ x i)^2)) = {1} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨?_, ?_⟩
      · obtain ⟨x,hx⟩ := vne
        exact mem_image.mpr ⟨x,hx,hconst x hx⟩
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact hconst _ hx
    simp only [hi,card_singleton,one_pow,mul_one,card_empty,add_zero]
    calc
      _ ≤ (K*N*V.card^2)*V.card := Nat.mul_le_mul_right _ cost
      _ = _ := by ring

private theorem restrict_prescribed {U V : Finset ℕ} (sub : V ⊆ U) (N : ℕ) :
    ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V ∧ p ∈ U ×ˢ Icc 1 N) =
    ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h0,h1,h2,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h0,h1,h2⟩
  · intro hp
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hx,ht⟩ := mem_product.mp h0
    exact mem_filter.mpr ⟨h0,h1,h2,mem_product.mpr ⟨sub hx,ht⟩⟩

private theorem deficit_bound {a u N q d : ℕ}
    (budget : a^3*q^2 ≤ 2^202*N*u^2) (cost : 2^210*N*d^2 < a^3*q^2) : 16*d < u := by
  by_contra! h
  have bound : 2^202*N*u^2 ≤ 2^210*N*d^2 := calc
    _ ≤ 2^202*N*(16*d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring
  omega

/-- An unconditional finite affine sieve for any prescribed family of 3-APs in a colored set. -/
def H1 : Prop :=
  ∀ (A U : Finset ℕ) (N : ℕ) (c : ℕ → ℕ) (F : Finset (ℕ × ℕ)), U ⊆ A → U.Nonempty →
    let q := (U.image c).card
    let budget := N*U.card^3/A.card^3
    let T := (U ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ U ∧ p.1+2*p.2 ∈ U ∧ p ∈ F
    let E := T.filter fun p => c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)
    q^2*U.card ≤ budget → E.card*U.card ≤ (budget/q^2)^2 →
      ∃ V ⊆ U, V.Nonempty ∧
        ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V ∧ p ∈ F) = ∅ ∧
        A.card^3 ≤ (2^210)*N*V.card^2

/-- Lattice certificates in the region resistant to every coloring and matching. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    let T := (A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A
    let S := (A ×ˢ A).image fun p => p.1+p.2
    10*N < T.card → N < A.card^2 → N*A.card < S.card^2 → S.card^2 ≤ A.card^3 →
    (r 3 N)^2 < N*A.card →
    (∀ U ⊆ A, U.Nonempty → ∀ c : ℕ → ℕ,
      let q := (U.image c).card
      let budget := N*U.card^3/A.card^3
      let E := fun S : Finset ℕ => (S ×ˢ Icc 1 N).filter fun p =>
        p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S ∧ c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)
      let edge := fun p : ℕ × ℕ => ({p.1,p.1+p.2,p.1+2*p.2} : Finset ℕ)
      (q^2*U.card ≤ budget → (budget/q^2)^2 < (E U).card*U.card) ∧
      ∃ M ⊆ E U, (M : Set (ℕ × ℕ)).PairwiseDisjoint edge ∧
        (2^210)*N*(U.card-3*M.card)^2 < A.card^3*q^2 ∧
        let Y := M.image fun p => p.1+p.2
        Y.card = M.card ∧ (A.card^3*q^2 ≤ 2^202*N*U.card^2 → Y.Nonempty) ∧
          (Y.Nonempty → ∃ P ⊆ E Y, (P : Set (ℕ × ℕ)).PairwiseDisjoint edge ∧
          (2^210)*N*(Y.card-3*P.card)^2 < A.card^3*(Y.image c).card^2 ∧
          (A.card^3*q^2 ≤ 2^202*N*U.card^2 → U.card ≤ 12*P.card))) →
      ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
        Set.InjOn φ (B : Set ℕ) ∧
        (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
          (¬ ∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t) ∈ E) ∧
        A.card^3*((B.image fun x => ∑ i, (φ x i)^2).card)^2*(B.card+E.card) ≤ K*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1.H1 := by
  classical
  intro sieve hard
  obtain ⟨K,hard⟩ := hard
  refine ⟨max (2^210) K,?_⟩
  intro N A npos sub f4 spread many sz slo shi roth _energy
  have ha : A.Nonempty := by
    by_contra! he
    simp [he] at sz
  let E := fun (U : Finset ℕ) (c : ℕ → ℕ) => (U ×ˢ Icc 1 N).filter fun p =>
    p.1+p.2 ∈ U ∧ p.1+2*p.2 ∈ U ∧ c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)
  have combine (U : Finset ℕ) (c : ℕ → ℕ) :
      (((U ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ U ∧ p.1+2*p.2 ∈ U).filter fun p =>
        c p.1 = c (p.1+p.2) ∧ c p.1 = c (p.1+2*p.2)) = E U c := by
    ext p
    simp [E, and_assoc]
  let edge := fun p : ℕ × ℕ => ({p.1,p.1+p.2,p.1+2*p.2} : Finset ℕ)
  by_cases low : ∃ V ⊆ A, V.Nonempty ∧
      ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) = ∅ ∧
      A.card^3 ≤ (2^210)*N*V.card^2
  · obtain ⟨V,sV,vne,free,cost⟩ := low
    have hcost := cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_left (2^210) K)))
    exact ⟨V,sV,vne,unit_model sub sV vne free hcost⟩
  · have prop := hard N A npos sub f4 spread many sz slo shi roth
    have noSub (U : Finset ℕ) (us : U ⊆ A) : ¬ ∃ V ⊆ U, V.Nonempty ∧
        ((V ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ V ∧ p.1+2*p.2 ∈ V) = ∅ ∧
        A.card^3 ≤ (2^210)*N*V.card^2 := by
      rintro ⟨V,hV,others⟩
      exact low ⟨V,hV.trans us,others⟩
    have pack (U : Finset ℕ) (us : U ⊆ A) (une : U.Nonempty) (c : ℕ → ℕ) :
        ∃ M ⊆ E U c, (M : Set (ℕ × ℕ)).PairwiseDisjoint edge ∧
          (2^210)*N*(U.card-3*M.card)^2 < A.card^3*(U.image c).card^2 := by
      rw [←combine]
      exact (packing U N (2^210) A.card c (card_pos.mpr ha) une).resolve_left (noSub U us)
    apply Exists.elim (prop ?_)
    · rintro B ⟨hB,hne,d,phi,F,hi,he,hcost⟩
      exact ⟨B,hB,hne,d,phi,F,hi,he,hcost.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_right (2^210) K)))⟩
    · intro U us une c
      constructor
      · intro room
        by_contra! small
        apply noSub U us
        obtain ⟨V,hV,ne,free,cost⟩ := sieve A U N c (U ×ˢ Icc 1 N) us une room (by
          rw [restrict_prescribed (U:=U) (V:=U) Subset.rfl N,combine]
          exact small)
        rw [restrict_prescribed hV N] at free
        exact ⟨V,hV,ne,free,cost⟩
      · obtain ⟨M,hM,hpd,hm⟩ := pack U us une c
        let Y := M.image fun p => p.1+p.2
        have ys : Y ⊆ U := by
          intro x hx
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
          exact (mem_filter.mp (hM hp)).2.1
        have inj : (M : Set (ℕ × ℕ)).InjOn (fun p => p.1+p.2) := by
          intro x hx y hy heq
          change x.1+x.2 = y.1+y.2 at heq
          by_contra hne
          have hxy := hpd hx hy hne
          exact Finset.disjoint_left.mp hxy (show x.1+x.2 ∈ edge x by simp [edge])
            (show x.1+x.2 ∈ edge y by rw [heq]; simp [edge])
        have yc : Y.card = M.card := card_image_of_injOn inj
        refine ⟨M,hM,hpd,hm,yc,?_,?_⟩
        · intro budget
          have d1 := deficit_bound budget hm
          have upos := card_pos.mpr une
          have mpos : 0 < M.card := by omega
          exact (card_pos.mp (yc.symm ▸ mpos) : Y.Nonempty)
        intro hy
        obtain ⟨P,hP,pdis,pcost⟩ := pack Y (ys.trans us) hy c
        refine ⟨P,hP,pdis,pcost,?_⟩
        intro budget
        have qle : (Y.image c).card ≤ (U.image c).card := card_le_card (image_subset_image ys)
        have d1 := deficit_bound budget hm
        have d2 := deficit_bound budget (pcost.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qle 2)))
        omega

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1_H1_R1
