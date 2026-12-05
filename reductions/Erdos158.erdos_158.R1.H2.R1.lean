import OMAReductions.R_Erdos158_erdos_158_R1

/-!
# Short monochromatic double sums in a putative counterexample to Erdős 158

The parent reduction (PR #20895) separates the classical Sidon case.
The finite block identities and the annular Cauchy--Schwarz argument used below
adapt the proof of the classical sibling (PR #27798). Erdős, Sárközy and Sós
posed the general question in On sum sets of Sidon sets, I (1994), Problem 9.

Assume that a set of nonnegative integers with at most two unordered
representations per sum has nonzero lower square-root thickness. Fix any number
of colors r and any relative scale q. In every sufficiently large prefix [0,N),
under every r-coloring, at least N/L distinct sums s have two proper
representations a+d=b+c=s, with a<b<c<d all of one color and q(b-a) ≤ N.
The integer L and the threshold depend on the set, r, and q. They are uniform in
the coloring, including colorings chosen after seeing N.

For increasing same-block pairs retain the earliest pair of each difference.
Every excess pair gives two representations of a sum. Its outer and inner pairs
are unique, and one bit recovers the middle order. Equal middle entries cost
at most one sum per mark. A single color class with P prefix marks therefore has
sum of squared block counts at most 2D+4C+5P for block width D and C proper
short colored sums. Splitting into r colors costs a factor of r squared.
The classical multiscale lower bound can exceed any fixed multiple of D,
whereas P ≤ 3D at the chosen scale. This forces C ≥ D for D=floor(N/M).

The two open cases distinguish whether every fixed positive difference has
finitely many occurrences or some such difference occurs infinitely often.
Official notes #502153 and #504468 discuss fixed differences. O'Bryant
(arXiv:2606.28651 and arXiv:2607.23795v2, section 5.4) distinguishes bounded
difference multiplicities from the bounded sum multiplicities here.
The qualitative finite union of Sidon sets obstruction was already recorded
in 1337isnot1337/solved-conjectures issue #1136. Erdős, Some applications of
Ramsey's theorem to additive number theory (1980), discusses specially
constructed sequences with unavoidable monochromatic repeated sums.

GPT-6.2 Sol formalized the excess-pair count, adapted the multiscale estimate,
and formalized partitioning by colors. GPT-6.2 Astra supplied the quantitative
coloring argument and combined it with the exact target.
-/

namespace Erdos158ColorCollisionSupport

namespace E158

open Filter Real
open scoped Classical

lemma ncard_inter_Iio_eq_card_prefixFin (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Iio N).ncard = ((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A N).card := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  change ((A ∩ Set.Iio N).ncard = (prefixFin A N).card)
  rw [← Set.ncard_coe_finset (prefixFin A N)]
  congr 1
  ext x
  simp [prefixFin, Set.mem_Iio, and_comm]

lemma card_sq_eq_two_mul_orderedPairs_add_card (S : Finset ℕ) :
    S.card * S.card = 2 * ((fun (S : Finset ℕ) => S.offDiag.filter (fun p => p.1 < p.2)) S).card + S.card := by
  let orderedPairs := (fun (S : Finset ℕ) => S.offDiag.filter (fun p => p.1 < p.2))
  change (S.card * S.card = 2 * (orderedPairs S).card + S.card)
  let ltSet := S.offDiag.filter (fun p => p.1 < p.2)
  let gtSet := S.offDiag.filter (fun p => p.2 < p.1)
  have hunion : S.offDiag = ltSet ∪ gtSet := by
    ext p
    simp only [ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨h1, h2, hne⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ltSet gtSet :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hswap : ltSet.card = gtSet.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p _ q _ h
      exact Prod.swap_inj.mp h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  have hoff : S.offDiag.card = 2 * (orderedPairs S).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hswap]
    change ltSet.card + ltSet.card = 2 * ltSet.card
    omega
  have hcard : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
  have hle : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
  omega

lemma blockFin_pairwiseDisjoint (A : Set ℕ) (D : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D) := by
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  change (Set.PairwiseDisjoint (Set.univ : Set ℕ) (blockFin A D))
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [blockFin, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m₁ + 1) * D ≤ m₂ * D := Nat.mul_le_mul_right D (by omega)
    omega
  · have hle : (m₂ + 1) * D ≤ m₁ * D := Nat.mul_le_mul_right D (by omega)
    omega

lemma prefixFin_eq_biUnion_blockFin (A : Set ℕ) {D : ℕ} (hD : 0 < D) (M : ℕ) :
    (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A (M * D) = (Finset.range M).biUnion ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D) := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  change (prefixFin A (M * D) = (Finset.range M).biUnion (blockFin A D))
  ext x
  simp only [prefixFin, blockFin, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_Ico]
  constructor
  · rintro ⟨hxM, hxA⟩
    refine ⟨x / D, ?_, ?_, hxA⟩
    · have hlt : x < D * M := by linarith
      exact Nat.div_lt_of_lt_mul hlt
    · refine ⟨Nat.div_mul_le_self x D, ?_⟩
      have hdiv := Nat.div_add_mod x D
      have hmod := Nat.mod_lt x hD
      have h1 : (x / D + 1) * D = D * (x / D) + D := by ring
      omega
  · rintro ⟨m, hm, ⟨_, hxu⟩, hxA⟩
    have hle : (m + 1) * D ≤ M * D := Nat.mul_le_mul_right D (by omega)
    exact ⟨lt_of_lt_of_le hxu hle, hxA⟩

lemma card_prefixFin_eq_sum_blockFin (A : Set ℕ) {D : ℕ} (hD : 0 < D) (M : ℕ) :
    ((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A (M * D)).card = ∑ m ∈ Finset.range M, ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D m).card := by
  rw [prefixFin_eq_biUnion_blockFin A hD M]
  exact Finset.card_biUnion (fun m₁ _ m₂ _ hne =>
    blockFin_pairwiseDisjoint A D (Set.mem_univ m₁) (Set.mem_univ m₂) hne)

lemma sum_blockFin_Ico {A : Set ℕ} {D : ℕ} (hD : 0 < D) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    (∑ m ∈ Finset.Ico M₁ M₂, (((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D m).card : ℝ)) =
      (((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A (M₂ * D)).card : ℝ) - (((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A (M₁ * D)).card : ℝ) := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  change ((∑ m ∈ Finset.Ico M₁ M₂, ((blockFin A D m).card : ℝ)) =
      ((prefixFin A (M₂ * D)).card : ℝ) - ((prefixFin A (M₁ * D)).card : ℝ))
  have hnat :
      ∑ m ∈ Finset.range M₁, (blockFin A D m).card +
        ∑ m ∈ Finset.Ico M₁ M₂, (blockFin A D m).card =
      ∑ m ∈ Finset.range M₂, (blockFin A D m).card :=
    Finset.sum_range_add_sum_Ico (fun m => (blockFin A D m).card) hM
  rw [← card_prefixFin_eq_sum_blockFin A hD M₁, ← card_prefixFin_eq_sum_blockFin A hD M₂] at hnat
  have hreal :
      ((prefixFin A (M₁ * D)).card : ℝ) +
        ∑ m ∈ Finset.Ico M₁ M₂, ((blockFin A D m).card : ℝ) =
      ((prefixFin A (M₂ * D)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

end E158

namespace E158

open Finset
open scoped Classical

theorem prefix_card_le_three_sqrt {A : Set ℕ} (hB : Erdos158.B2 2 A)
    (N : ℕ) (_hN : 1 ≤ N) : (((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A N).card : ℝ) ≤ 3 * Real.sqrt N := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  change (((prefixFin A N).card : ℝ) ≤ 3 * Real.sqrt N)
  classical
  let S := prefixFin A N
  let T := (S ×ˢ S).filter (fun p => p.1 ≤ p.2)
  let tag (p : ℕ × ℕ) : (ℕ × ℕ) × Bool :=
    if p.1 ≤ p.2 then (p, false) else (p.swap, true)
  let untag (t : (ℕ × ℕ) × Bool) := if t.2 then t.1.swap else t.1
  have recover : Function.LeftInverse untag tag := by
    intro p
    by_cases h : p.1 ≤ p.2 <;> simp [untag, tag, h]
  have maps : Set.MapsTo tag (↑(S ×ˢ S) : Set (ℕ × ℕ))
      (↑(T ×ˢ (univ : Finset Bool)) : Set ((ℕ × ℕ) × Bool)) := by
    intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change tag p ∈ T ×ˢ (univ : Finset Bool)
    by_cases h : p.1 ≤ p.2
    · exact mem_product.mpr ⟨by simpa [tag, h, T] using And.intro (And.intro ha hb) h,
        mem_univ _⟩
    · have hle := le_of_lt (lt_of_not_ge h)
      exact mem_product.mpr ⟨by simpa [tag, h, T] using And.intro (And.intro hb ha) hle,
        mem_univ _⟩
  have hprod : S.card * S.card ≤ T.card * 2 := by
    simpa using card_le_card_of_injOn tag maps recover.injective.injOn
  have hT : T.card ≤ 2 * N * 2 := by
    let add (p : ℕ × ℕ) := p.1 + p.2
    have hadd : Set.MapsTo add (↑T : Set (ℕ × ℕ)) (↑(range (2 * N)) : Set ℕ) := by
      intro p hp
      obtain ⟨hp, _⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      have haN := mem_range.mp (mem_filter.mp ha).1
      have hbN := mem_range.mp (mem_filter.mp hb).1
      exact mem_range.mpr (by dsimp [add]; omega)
    calc T.card = ∑ s ∈ range (2 * N), (T.filter (fun p => add p = s)).card :=
           card_eq_sum_card_fiberwise hadd
      _ ≤ ∑ _s ∈ range (2 * N), (2 : ℕ) := by
        apply sum_le_sum
        intro s _
        have hsub : (↑(T.filter (fun p => add p = s)) : Set (ℕ × ℕ)) ⊆
            {p | p.1+p.2=s ∧ p.1≤p.2 ∧ p.1∈A ∧ p.2∈A} := by
          intro p hp
          obtain ⟨hp, hs⟩ := mem_filter.mp hp
          obtain ⟨hp, hle⟩ := mem_filter.mp hp
          obtain ⟨ha, hb⟩ := mem_product.mp hp
          exact ⟨hs, hle, (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        have hle := (Set.encard_mono hsub).trans (hB s)
        rw [Set.encard_coe_eq_coe_finsetCard] at hle
        exact_mod_cast hle
      _ = 2 * N * 2 := by simp
  have hnat : S.card ^ 2 ≤ 8*N := by rw [sq]; omega
  have hreal : (S.card : ℝ) ^ 2 ≤ 8*(N : ℝ) := by exact_mod_cast hnat
  change (S.card : ℝ) ≤ 3 * Real.sqrt N
  by_contra! h
  have hsq := mul_self_lt_mul_self (show 0 ≤ 3 * Real.sqrt (N : ℝ) by positivity) h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]

end E158

namespace E158

open Finset

/-- A sum has no three normalized representations with different first marks. -/
lemma no_three_firsts {A : Set ℕ} (hB : Erdos158.B2 2 A) (n : ℕ)
    (u v w : ℕ × ℕ)
    (hu : u.1 + u.2 = n ∧ u.1 ≤ u.2 ∧ u.1 ∈ A ∧ u.2 ∈ A)
    (hv : v.1 + v.2 = n ∧ v.1 ≤ v.2 ∧ v.1 ∈ A ∧ v.2 ∈ A)
    (hw : w.1 + w.2 = n ∧ w.1 ≤ w.2 ∧ w.1 ∈ A ∧ w.2 ∈ A)
    (huv : u.1 ≠ v.1) (huw : u.1 ≠ w.1) (hvw : v.1 ≠ w.1) : False := by
  classical
  have nuv : u ≠ v := fun he => huv (congrArg Prod.fst he)
  have nuw : u ≠ w := fun he => huw (congrArg Prod.fst he)
  have nvw : v ≠ w := fun he => hvw (congrArg Prod.fst he)
  let T : Finset (ℕ × ℕ) := {u,v,w}
  have hTcard : T.card = 3 := by
    have hnot : u ∉ ({v,w} : Finset (ℕ × ℕ)) := by simp [nuv,nuw]
    change ((insert u {v,w}) : Finset (ℕ × ℕ)).card = 3
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair nvw]
  have hsub : (↑T : Set (ℕ × ℕ)) ⊆
      {x : ℕ × ℕ | x.1+x.2=n ∧ x.1≤x.2 ∧ x.1∈A ∧ x.2∈A} := by
    intro x hx
    have hx' : x=u ∨ x=v ∨ x=w := by simpa [T] using hx
    rcases hx' with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  have hle := (Set.encard_mono hsub).trans (hB n)
  rw [Set.encard_coe_eq_coe_finsetCard, hTcard] at hle
  norm_num at hle

/-- Representatives spend one budget slot per positive difference, and every
remaining pair spends a normalized sum and one orientation bit. -/
theorem excess_pairs_le {A : Set ℕ} (hB : Erdos158.B2 2 A)
    (U : Finset (ℕ × ℕ)) (C : Finset ℕ) (D : ℕ)
    (hU : ∀ p ∈ U, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 - p.1 < D)
    (hC : ∀ p ∈ U, ∀ q ∈ U, p.1 < q.1 →
      p.2 - p.1 = q.2 - q.1 → p.1 + q.2 ∈ C) :
    U.card ≤ D + 2 * C.card := by
  classical
  let R := U.filter (fun p => ∀ q∈U, p.2-p.1=q.2-q.1 → p.1≤q.1)
  let E := U \ R
  have hRsub : R ⊆ U := Finset.filter_subset _ _
  have hRcard : R.card ≤ D := by
    have h := Finset.card_le_card_of_injOn (s:=R) (t:=Finset.range D)
      (fun p : ℕ × ℕ => p.2-p.1) ?_ ?_
    · simpa using h
    · intro p hp
      have hpU := hRsub hp
      exact Finset.mem_range.mpr (hU p hpU).2.2.2
    · intro p hp q hq eq
      change p.2-p.1=q.2-q.1 at eq
      have hpR := Finset.mem_filter.mp hp
      have hqR := Finset.mem_filter.mp hq
      have hpq := hpR.2 q hqR.1 eq
      have hqp := hqR.2 p hpR.1 eq.symm
      have hpOrd := (hU p hpR.1).2.2.1
      have hqOrd := (hU q hqR.1).2.2.1
      exact Prod.ext (by omega) (by omega)
  have qmem (q : ↥E) : q.val ∈ U := (Finset.mem_sdiff.mp q.property).1
  have hprev (q : ↥E) : ∃ p ∈ U,
      p.1 < q.val.1 ∧ p.2-p.1=q.val.2-q.val.1 := by
    have hn := (Finset.mem_sdiff.mp q.property).2
    have hf : ¬ ∀ p∈U, q.val.2-q.val.1=p.2-p.1 → q.val.1≤p.1 := by
      intro he
      exact hn (Finset.mem_filter.mpr ⟨qmem q,he⟩)
    push Not at hf
    obtain ⟨p,hp,heq,hlt⟩ := hf
    exact ⟨p,hp,hlt,heq.symm⟩
  choose p hp hpq hgap using hprev
  let σ (q : ↥E) := (p q).1 + q.val.2
  let outer (q : ↥E) : ℕ × ℕ := ((p q).1,q.val.2)
  let inner (q : ↥E) : ℕ × ℕ :=
    if q.val.1 ≤ (p q).2 then (q.val.1,(p q).2) else ((p q).2,q.val.1)
  have hσ (q : ↥E) : σ q ∈ C := hC (p q) (hp q) q.val (qmem q) (hpq q) (hgap q)
  have repO (q : ↥E) : (outer q).1+(outer q).2=σ q ∧
      (outer q).1≤(outer q).2 ∧ (outer q).1∈A ∧ (outer q).2∈A := by
    have hq := hU q.val (qmem q)
    exact ⟨rfl,by dsimp [outer]; have := hpq q; omega,
      (hU (p q) (hp q)).1,hq.2.1⟩
  have repI (q : ↥E) : (inner q).1+(inner q).2=σ q ∧
      (inner q).1≤(inner q).2 ∧ (inner q).1∈A ∧ (inner q).2∈A := by
    have ha := hU (p q) (hp q)
    have hb := hU q.val (qmem q)
    have hg := hgap q
    have hsum : (p q).2 + q.val.1 = σ q := by dsimp [σ]; omega
    by_cases hq : q.val.1 ≤ (p q).2
    · simpa [inner,hq,Nat.add_comm] using
        (show (p q).2 + q.val.1 = σ q ∧ q.val.1≤(p q).2 ∧ q.val.1∈A ∧ (p q).2∈A
          from ⟨hsum,hq,hb.1,ha.2.1⟩)
    · simpa [inner,hq] using
        (show (p q).2 + q.val.1 = σ q ∧ (p q).2≤q.val.1 ∧ (p q).2∈A ∧ q.val.1∈A
          from ⟨hsum,by omega,ha.2.1,hb.1⟩)
  have sep (q : ↥E) : (outer q).1 < (inner q).1 := by
    have hp' := (hU (p q) (hp q)).2.2.1
    have hq' := hpq q
    by_cases hq : q.val.1 ≤ (p q).2 <;> simp [inner,outer,hq] <;> omega
  have same_reps (q r : ↥E) (he : σ q = σ r) :
      outer q = outer r ∧ inner q = inner r := by
    have hoq := repO q
    have hor := repO r
    have hiq := repI q
    have hir := repI r
    rw [← he] at hor hir
    have hsq := sep q
    have hsr := sep r
    have hout : (outer q).1 = (outer r).1 := by
      rcases lt_trichotomy (outer q).1 (outer r).1 with h | h | h
      · exact False.elim (no_three_firsts hB (σ q) (outer q) (outer r) (inner r)
          hoq hor hir (by omega) (by omega) (by omega))
      · exact h
      · exact False.elim (no_three_firsts hB (σ q) (outer r) (outer q) (inner q)
          hor hoq hiq (by omega) (by omega) (by omega))
    have hinn : (inner q).1 = (inner r).1 := by
      by_contra hn
      exact no_three_firsts hB (σ q) (outer q) (inner q) (inner r)
        hoq hiq hir (by omega) (by omega) hn
    refine ⟨Prod.ext hout ?_,Prod.ext hinn ?_⟩
    · have ha := hoq.1
      have hb := hor.1
      omega
    · have ha := hiq.1
      have hb := hir.1
      omega
  let f : ↥E → ↥C × Fin 2 := fun q =>
    (⟨σ q,hσ q⟩, if q.val.1 ≤ (p q).2 then 0 else 1)
  have hf : Function.Injective f := by
    intro q r eq
    have he : σ q = σ r := congrArg (fun z : ↥C × Fin 2 => z.1.val) eq
    have bit : (if q.val.1 ≤ (p q).2 then (0 : Fin 2) else 1) =
        (if r.val.1 ≤ (p r).2 then (0 : Fin 2) else 1) := congrArg Prod.snd eq
    obtain ⟨eo,ei⟩ := same_reps q r he
    have second := congrArg (fun z : ℕ × ℕ => z.2) eo
    change q.val.2=r.val.2 at second
    apply Subtype.ext
    apply Prod.ext
    · by_cases hq : q.val.1 ≤ (p q).2
      · have hr : r.val.1 ≤ (p r).2 := by
          by_contra hn
          simp [hq,hn] at bit
        have hi := congrArg Prod.fst ei
        simpa [inner,hq,hr] using hi
      · have hr : ¬ r.val.1 ≤ (p r).2 := by
          intro hr
          simp [hq,hr] at bit
        have hi := congrArg Prod.snd ei
        simpa [inner,hq,hr] using hi
    · exact second
  have hecard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hecard
  have hpart : E.card + R.card = U.card := Finset.card_sdiff_add_card_eq_card hRsub
  omega

end E158

namespace E158

open Finset

theorem block_square_bound {B : Set ℕ} (hB : Erdos158.B2 2 B) {D : ℕ}
    (hD : 0 < D) (M : ℕ) (C : Finset ℕ)
    (covers : ∀ a ∈ (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) B (M*D), ∀ b ∈ (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) B (M*D),
      ∀ c ∈ (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) B (M*D), ∀ d ∈ (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) B (M*D),
      a < b → b < c → c < d → a+d=b+c → b-a < D → a+d ∈ C) :
    ∑ m ∈ Finset.range M, ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) B D m).card ^ 2 ≤
      2*D + 4*C.card + 5*((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) B (M*D)).card := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  let orderedPairs := (fun (S : Finset ℕ) => S.offDiag.filter (fun p => p.1 < p.2))
  change (∀ a ∈ prefixFin B (M*D), ∀ b ∈ prefixFin B (M*D),
      ∀ c ∈ prefixFin B (M*D), ∀ d ∈ prefixFin B (M*D),
      a < b → b < c → c < d → a+d=b+c → b-a < D → a+d ∈ C) at covers
  change (∑ m ∈ Finset.range M, (blockFin B D m).card ^ 2 ≤
      2*D + 4*C.card + 5*(prefixFin B (M*D)).card)
  classical
  let P := prefixFin B (M*D)
  let U : Finset (ℕ × ℕ) := (Finset.range M).biUnion (fun m => orderedPairs (blockFin B D m))
  let C' := C ∪ P.image (fun b => b+b)
  have hdisj_pairs :
      (↑(Finset.range M) : Set ℕ).PairwiseDisjoint (fun m => orderedPairs (blockFin B D m)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_offDiag] at hp₁ hp₂
    exact Finset.disjoint_left.mp
      (blockFin_pairwiseDisjoint B D (Set.mem_univ m₁) (Set.mem_univ m₂) hne)
      hp₁.1.1 hp₂.1.1
  have hU_card : U.card = ∑ m ∈ Finset.range M, (orderedPairs (blockFin B D m)).card :=
    Finset.card_biUnion hdisj_pairs
  have hblock (m : ℕ) (hm : m ∈ Finset.range M) : blockFin B D m ⊆ P := by
    intro a ha
    obtain ⟨haI, haB⟩ := Finset.mem_filter.mp ha
    have hright : (m+1)*D ≤ M*D :=
      Nat.mul_le_mul_right D (Finset.mem_range.mp hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_Ico.mp haI).2.trans_le hright), haB⟩
  have hP : ∀ p ∈ U, p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 < p.2 ∧ p.2-p.1 < D := by
    intro p hp
    obtain ⟨m,hm,hpm⟩ := Finset.mem_biUnion.mp hp
    simp only [orderedPairs,Finset.mem_filter,Finset.mem_offDiag] at hpm
    have hm1 := hpm.1.1
    have hm2 := hpm.1.2.1
    have lo : m*D ≤ p.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1).1
    have hi : p.2 < (m+1)*D := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).2
    have hmul : (m+1)*D = m*D+D := by ring
    exact ⟨hblock m hm hm1,hblock m hm hm2,hpm.2,by omega⟩
  have hU : ∀ p ∈ U, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 ∧ p.2-p.1 < D := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hP p hp
    exact ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2,h3,h4⟩
  have hc : ∀ p ∈ U, ∀ q ∈ U, p.1 < q.1 →
      p.2-p.1=q.2-q.1 → p.1+q.2 ∈ C' := by
    intro p hp q hq hpq hgap
    obtain ⟨h1,h2,h3,h4⟩ := hP p hp
    obtain ⟨h5,h6,h7,_⟩ := hP q hq
    have hsum : p.1+q.2=p.2+q.1 := by omega
    have hEnds : p.2 < q.2 := by omega
    rcases lt_trichotomy p.2 q.1 with hlo | he | hhi
    · exact Finset.mem_union_left _
        (covers p.1 h1 p.2 h2 q.1 h5 q.2 h6 h3 hlo h7 hsum h4)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p.2,h2,by omega⟩
    · exact Finset.mem_union_left _
        (covers p.1 h1 q.1 h5 p.2 h2 q.2 h6 hpq hhi hEnds (by omega) (by omega))
  have hu := excess_pairs_le hB U C' D hU hc
  have hCcard : C'.card ≤ C.card+P.card := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hsq : ∑ m ∈ Finset.range M, (blockFin B D m).card ^ 2 =
      2*U.card+P.card := by
    calc
      _ = ∑ m ∈ Finset.range M, (2*(orderedPairs (blockFin B D m)).card + (blockFin B D m).card) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [pow_two, card_sq_eq_two_mul_orderedPairs_add_card]
      _ = 2*(∑ m ∈ Finset.range M, (orderedPairs (blockFin B D m)).card) +
          ∑ m ∈ Finset.range M, (blockFin B D m).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2*U.card+P.card := by
        rw [← hU_card, ← card_prefixFin_eq_sum_blockFin B hD M]
  change ∑ m ∈ Finset.range M, (blockFin B D m).card ^ 2 ≤ 2*D+4*C.card+5*P.card
  omega

end E158

namespace E158

open Filter Real
open scoped Classical

/-- Eventual positive square-root density and a finite square-root upper bound
force arbitrarily many pairs of points in blocks of the same large length. -/
theorem many_block_pairs {A : Set ℕ}
    (hupper : ∀ N : ℕ, 1 ≤ N → (((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A N).card : ℝ) ≤ 3 * Real.sqrt N)
    (hne : Filter.liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard *
      (N : ℝ) ^ (-1 / 2 : ℝ)) Filter.atTop ≠ 0) (q weight : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ q ≤ M ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀,
      M ≤ D ∧ 0 < D ∧
      weight * D ≤ ∑ m ∈ Finset.range M, ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D m).card ^ 2 := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  change (∀ N : ℕ, 1 ≤ N → ((prefixFin A N).card : ℝ) ≤ 3 * Real.sqrt N) at hupper
  change (∃ M : ℕ, 1 ≤ M ∧ q ≤ M ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀,
      M ≤ D ∧ 0 < D ∧
      weight * D ≤ ∑ m ∈ Finset.range M, (blockFin A D m).card ^ 2)
  obtain ⟨c, hc_pos, N₀, hN₀⟩ :
      ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
        c ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    suffices
        ∃ a ∈ {a : ℝ | ∃ N₀ : ℕ, ∀ b ≥ N₀, a ≤ ↑(A ∩ Set.Iio b).ncard * (b : ℝ) ^ (-1 / 2 : ℝ)},
          0 < a by
      rcases this with ⟨a, ⟨N₀, hN₀⟩, ha⟩
      exact ⟨a, ha, N₀, hN₀⟩
    by_contra ha
    push Not at ha
    simp only [liminf_eq, eventually_atTop] at hne
    exact hne <| le_antisymm (csSup_le ⟨0, 0, fun n _ => by positivity⟩ ha) <|
      le_csSup ⟨0, ha⟩ ⟨0, fun n _ => by positivity⟩
  have hlower : ∀ N ≥ max N₀ 1, c * Real.sqrt N ≤ ((prefixFin A N).card : ℝ) := by
    intro N hN
    have hN1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN1
    have hbound := hN₀ N (le_trans (le_max_left N₀ 1) hN)
    rw [ncard_inter_Iio_eq_card_prefixFin] at hbound
    have hrpow : (N : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [neg_div, Real.rpow_neg (le_of_lt hN1), Real.sqrt_eq_rpow]
    rw [hrpow] at hbound
    have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hsqrt_pos)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt_pos), mul_one] at hmul
  let K : ℕ := max q (Nat.ceil (36 / c ^ 2) + 2)
  let J : ℕ := Nat.ceil (4 * (weight : ℝ) / c ^ 2) + 1
  have hK2 : 2 ≤ K := by
    have h := le_max_right q (Nat.ceil (36 / c ^ 2) + 2)
    dsimp [K]
    omega
  have hK1 : 1 ≤ K := by omega
  have hJ1 : 1 ≤ J := by omega
  have hqK : q ≤ K := le_max_left _ _
  have hKJ : K ≤ K ^ J := by
    simpa only [pow_one] using Nat.pow_le_pow_right hK1 hJ1
  have hM1 : 1 ≤ K ^ J := Nat.one_le_pow J K hK1
  refine ⟨K ^ J, hM1, hqK.trans hKJ, max (max N₀ 1) (K ^ J), ?_⟩
  intro D hD
  have hD_ge_N0 : max N₀ 1 ≤ D := le_trans (le_max_left _ _) hD
  have hD_ge_KJ : K ^ J ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 ≤ D := le_trans (le_max_right N₀ 1) hD_ge_N0
  have hD_pos : 0 < D := by omega
  refine ⟨hD_ge_KJ, hD_pos, ?_⟩
  have hK_real : 36 / c ^ 2 ≤ (K : ℝ) := by
    have hceil : 36 / c ^ 2 ≤ (Nat.ceil (36 / c ^ 2) : ℝ) := Nat.le_ceil _
    have hnat : Nat.ceil (36 / c ^ 2) ≤ K := by
      have h := le_max_right q (Nat.ceil (36 / c ^ 2) + 2)
      dsimp [K]
      omega
    exact hceil.trans (by exact_mod_cast hnat)
  have hJ_real : 4 * (weight : ℝ) / c ^ 2 < (J : ℝ) := by
    have hceil : 4 * (weight : ℝ) / c ^ 2 ≤
        (Nat.ceil (4 * (weight : ℝ) / c ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (J : ℝ) = (Nat.ceil (4 * (weight : ℝ) / c ^ 2) : ℝ) + 1 := by
      simp [J]
    linarith
  have hcK : (6 : ℝ) ≤ c * Real.sqrt K := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have h36 : 36 ≤ c ^ 2 * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_real (le_of_lt hc2_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hc2_pos)] at this
    have hsq : (c * Real.sqrt (K : ℝ)) ^ 2 = c ^ 2 * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    have hnn : 0 ≤ c * Real.sqrt (K : ℝ) := mul_nonneg (le_of_lt hc_pos) (Real.sqrt_nonneg _)
    nlinarith
  have hscale_lower :
      ∀ j ∈ Finset.range J,
        (c ^ 2 / 4) * (D : ℝ) ≤
          ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 := by
    intro j hj
    have hj_lt : j < J := Finset.mem_range.mp hj
    have hpow_le : K ^ j ≤ K ^ (j + 1) := Nat.pow_le_pow_right hK1 (Nat.le_succ j)
    have hKj_ge1 : 1 ≤ K ^ j := Nat.one_le_pow j K hK1
    have hKj1_ge1 : 1 ≤ K ^ (j + 1) := Nat.one_le_pow (j + 1) K hK1
    have hN_hi_ge : max N₀ 1 ≤ K ^ (j + 1) * D :=
      le_trans hD_ge_N0 (Nat.le_mul_of_pos_left D (by omega))
    have hlo_count := hlower (K ^ (j + 1) * D) hN_hi_ge
    have hhi_count := hupper (K ^ j * D)
      (Nat.one_le_iff_ne_zero.mpr (by positivity : K ^ j * D ≠ 0))
    have hsqrt_rel :
        Real.sqrt (K ^ (j + 1) * D : ℕ) = Real.sqrt (K : ℝ) * Real.sqrt (K ^ j * D : ℕ) := by
      have hcast : ((K ^ (j + 1) * D : ℕ) : ℝ) = (K : ℝ) * ((K ^ j * D : ℕ) : ℝ) := by
        push_cast [pow_succ']
        ring
      rw [hcast, Real.sqrt_mul (Nat.cast_nonneg K)]
    have hdiff_ge :
        (c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ) ≤
          ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) := by
      rw [sum_blockFin_Ico hD_pos hpow_le]
      have h2_le : 3 * Real.sqrt (K ^ j * D : ℕ) ≤ (c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ) := by
        rw [hsqrt_rel]
        have hnn : 0 ≤ Real.sqrt (K ^ j * D : ℕ) := Real.sqrt_nonneg _
        nlinarith
      linarith
    have hcs :=
      sq_sum_le_card_mul_sum_sq (s := Finset.Ico (K ^ j) (K ^ (j + 1)))
        (f := fun m => ((blockFin A D m).card : ℝ))
    have hcard_le : ((Finset.Ico (K ^ j) (K ^ (j + 1))).card : ℝ) ≤ (K ^ (j + 1) : ℝ) := by
      have hnat : (Finset.Ico (K ^ j) (K ^ (j + 1))).card ≤ K ^ (j + 1) := by
        simp only [Nat.card_Ico]
        omega
      exact_mod_cast hnat
    have hsum_sq_nonneg :
        0 ≤ ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq_lhs :
        ((c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ)) ^ 2 ≤
          (K ^ (j + 1) : ℝ) *
            ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ (c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ) := by positivity
      have h1 : ((c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ)) ^ 2 ≤
          (∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ)) ^ 2 := by
        nlinarith
      have h2 :
          ((Finset.Ico (K ^ j) (K ^ (j + 1))).card : ℝ) *
              ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 ≤
            (K ^ (j + 1) : ℝ) *
              ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsum_sq_nonneg
      exact le_trans (le_trans h1 hcs) h2
    have hsimp :
        ((c / 2) * Real.sqrt (K ^ (j + 1) * D : ℕ)) ^ 2 =
          (K ^ (j + 1) : ℝ) * ((c ^ 2 / 4) * (D : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    rw [hsimp] at hsq_lhs
    have hKj1_pos : (0 : ℝ) < (K ^ (j + 1) : ℝ) := by
      exact_mod_cast (show 0 < K ^ (j + 1) by omega)
    exact le_of_mul_le_mul_left hsq_lhs hKj1_pos
  have hdisj_scales :
      (↑(Finset.range J) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ico (K ^ j) (K ^ (j + 1))) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [Finset.mem_Ico] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : K ^ (j₁ + 1) ≤ K ^ j₂ := Nat.pow_le_pow_right hK1 (by omega)
      omega
    · have hle : K ^ (j₂ + 1) ≤ K ^ j₁ := Nat.pow_le_pow_right hK1 (by omega)
      omega
  have hsub_range :
      (Finset.range J).biUnion (fun j => Finset.Ico (K ^ j) (K ^ (j + 1))) ⊆
        Finset.range (K ^ J) := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hmj⟩
    have hj_lt : j < J := Finset.mem_range.mp hj
    have hle : K ^ (j + 1) ≤ K ^ J := Nat.pow_le_pow_right hK1 (by omega)
    simp only [Finset.mem_Ico] at hmj
    exact Finset.mem_range.mpr (lt_of_lt_of_le hmj.2 hle)
  have hlower_total :
      (J : ℝ) * ((c ^ 2 / 4) * (D : ℝ)) ≤
        ∑ m ∈ Finset.range (K ^ J), ((blockFin A D m).card : ℝ) ^ 2 := by
    calc (J : ℝ) * ((c ^ 2 / 4) * (D : ℝ))
        = ∑ _j ∈ Finset.range J, (c ^ 2 / 4) * (D : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range J,
            ∑ m ∈ Finset.Ico (K ^ j) (K ^ (j + 1)), ((blockFin A D m).card : ℝ) ^ 2 :=
          Finset.sum_le_sum hscale_lower
      _ = ∑ m ∈ (Finset.range J).biUnion (fun j => Finset.Ico (K ^ j) (K ^ (j + 1))),
            ((blockFin A D m).card : ℝ) ^ 2 :=
          (Finset.sum_biUnion hdisj_scales).symm
      _ ≤ ∑ m ∈ Finset.range (K ^ J), ((blockFin A D m).card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => sq_nonneg _)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hJ_gt : 4 * (weight : ℝ) < (J : ℝ) * c ^ 2 := by
    have := mul_lt_mul_of_pos_right hJ_real hc2_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hc2_pos)] at this
  have hweight : (weight : ℝ) ≤ (J : ℝ) * (c ^ 2 / 4) := by nlinarith
  have hreal : (weight : ℝ) * (D : ℝ) ≤
      ∑ m ∈ Finset.range (K ^ J), ((blockFin A D m).card : ℝ) ^ 2 := by
    calc
      _ ≤ ((J : ℝ) * (c ^ 2 / 4)) * (D : ℝ) :=
        mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg D)
      _ = (J : ℝ) * ((c ^ 2 / 4) * (D : ℝ)) := by ring
      _ ≤ _ := hlower_total
  exact_mod_cast hreal

end E158

namespace E158

open Filter Real
open scoped Classical

/-- If every color class has block-square sum at most `Y`, the entire set
has block-square sum at most `r² * Y`. -/
theorem colored_block_bound {A : Set ℕ} {r M D Y : ℕ} (_hr : 0 < r)
    (χ : ℕ → ℕ) (hχ : ∀ a, χ a < r)
    (hcolor : ∀ i < r,
      (∑ m ∈ Finset.range M, ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) {a | a ∈ A ∧ χ a = i} D m).card ^ 2) ≤ Y) :
    (∑ m ∈ Finset.range M, ((fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A))) A D m).card ^ 2) ≤ r^2 * Y := by
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  change (∀ i < r,
      (∑ m ∈ Finset.range M, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2) ≤ Y) at hcolor
  change ((∑ m ∈ Finset.range M, (blockFin A D m).card ^ 2) ≤ r^2 * Y)
  classical
  have hfiber (m : ℕ) : (blockFin A D m).card =
      ∑ i ∈ Finset.range r, (blockFin {a | a ∈ A ∧ χ a = i} D m).card := by
    have hmaps : Set.MapsTo χ
        (↑(blockFin A D m) : Set ℕ) (↑(Finset.range r) : Set ℕ) := by
      intro a _
      exact Finset.mem_range.mpr (hχ a)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext a
    simp only [blockFin, Finset.mem_filter, Set.mem_ofPred_eq]
    tauto
  have hblock (m : ℕ) : (blockFin A D m).card ^ 2 ≤
      r * ∑ i ∈ Finset.range r, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2 := by
    rw [hfiber m]
    have bound := sq_sum_le_card_mul_sum_sq (s := Finset.range r)
      (f := fun i => ((blockFin {a | a ∈ A ∧ χ a = i} D m).card : ℝ))
    rw [Finset.card_range] at bound
    exact_mod_cast bound
  calc
    _ ≤ ∑ m ∈ Finset.range M, r *
        ∑ i ∈ Finset.range r, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2 :=
      Finset.sum_le_sum (fun m _ => hblock m)
    _ = r * ∑ m ∈ Finset.range M,
        ∑ i ∈ Finset.range r, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2 := by
      rw [Finset.mul_sum]
    _ = r * ∑ i ∈ Finset.range r,
        ∑ m ∈ Finset.range M, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2 := by
      congr 1
      exact Finset.sum_comm
    _ ≤ r * ∑ _i ∈ Finset.range r, Y :=
      Nat.mul_le_mul_left r (Finset.sum_le_sum (fun i hi => hcolor i (Finset.mem_range.mp hi)))
    _ = r^2 * Y := by simp [pow_two, Nat.mul_assoc]

end E158

namespace E158

open Finset Filter Real
open scoped Classical

theorem block_prefix_le {A : Set ℕ} (hB : Erdos158.B2 2 A) {M D : ℕ}
    (hM : 0 < M) (hD : 0 < D) (hMD : M ≤ D) :
    ((fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A))) A (M*D)).card ≤ 3*D := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  change ((prefixFin A (M*D)).card ≤ 3*D)
  have upper := prefix_card_le_three_sqrt hB (M*D) (Nat.mul_pos hM hD)
  have hn : M*D ≤ D^2 := by simpa [sq] using Nat.mul_le_mul_right D hMD
  have hreal : ((M*D : ℕ) : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast hn
  have hroot : Real.sqrt ((M*D : ℕ) : ℝ) ≤ (D : ℝ) :=
    (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (Nat.cast_nonneg D))
  exact_mod_cast (show ((prefixFin A (M*D)).card : ℝ) ≤ 3*(D : ℝ) by linarith)

theorem monochromatic_collisions {A : Set ℕ} (hB : Erdos158.B2 2 A)
    (hne : liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ)^(-1/2 : ℝ)) atTop ≠ 0)
    (r q : ℕ) (hr : 0 < r) :
    ∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ, (∀ x, χ x < r) →
      N ≤ L*((fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N))) A χ q N).card := by
  let prefixFin := (fun (A : Set ℕ) (N : ℕ) => (show Finset ℕ from by classical exact (Finset.range N).filter (· ∈ A)))
  let blockFin := (fun (A : Set ℕ) (D m : ℕ) => (show Finset ℕ from by classical exact (Finset.Ico (m*D) ((m+1)*D)).filter (· ∈ A)))
  let shortSums := (fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N)))
  change (∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ, (∀ x, χ x < r) →
      N ≤ L*(shortSums A χ q N).card)
  obtain ⟨M, hM, hqM, D₀, scales⟩ :=
    many_block_pairs (prefix_card_le_three_sqrt hB) hne q (22*r^2)
  refine ⟨2*M, by omega, M*(max D₀ 1), ?_⟩
  intro N hN χ hχ
  let D := N/M
  have hMp : 0 < M := by omega
  have hDlarge : max D₀ 1 ≤ D := (Nat.le_div_iff_mul_le hMp).mpr (by
    simpa [Nat.mul_comm] using hN)
  obtain ⟨hMD, hDp, lower⟩ := scales D ((le_max_left D₀ 1).trans hDlarge)
  have hfit : M*D ≤ N := by simpa [D, Nat.mul_comm] using Nat.div_mul_le_self N M
  let C := shortSums A χ q N
  have each : ∀ i < r,
      (∑ m ∈ range M, (blockFin {a | a ∈ A ∧ χ a = i} D m).card ^ 2)
        ≤ 17*D + 4*C.card := by
    intro i _
    let B : Set ℕ := {a | a ∈ A ∧ χ a = i}
    have hBr : Erdos158.B2 2 B := by
      intro n
      apply (Set.encard_mono ?_).trans (hB n)
      rintro p ⟨hs, hle, ha, hb⟩
      exact ⟨hs, hle, ha.1, hb.1⟩
    have bounded {a : ℕ} (ha : a ∈ prefixFin B (M*D)) :
        a < M*D ∧ a ∈ A ∧ χ a = i := by simpa [prefixFin, B] using ha
    have bound := block_square_bound hBr hDp M C (by
      intro a ha b hb c hc d hd hab hbc hcd hs hside
      obtain ⟨haN, haA, hac⟩ := bounded ha
      obtain ⟨_, hbA, hbc'⟩ := bounded hb
      obtain ⟨_, hcA, hcc⟩ := bounded hc
      obtain ⟨hdN, hdA, hdc⟩ := bounded hd
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega), a, haA, b, hbA, c, hcA, d, hdA,
        hab, hbc, hcd, lt_of_lt_of_le hdN hfit, rfl, hs.symm,
        hac.trans hbc'.symm, hac.trans hcc.symm, hac.trans hdc.symm, ?_⟩
      exact (Nat.mul_le_mul hqM hside.le).trans hfit)
    have hp := block_prefix_le hBr hMp hDp hMD
    change (prefixFin B (M*D)).card ≤ 3*D at hp
    change (∑ m ∈ range M, (blockFin B D m).card ^ 2) ≤
      2*D + 4*C.card + 5*(prefixFin B (M*D)).card at bound
    change (∑ m ∈ range M, (blockFin B D m).card ^ 2) ≤ 17*D + 4*C.card
    omega
  have total := colored_block_bound hr χ hχ each
  have comp : r^2*(22*D) ≤ r^2*(17*D + 4*C.card) := by
    calc r^2*(22*D) = (22*r^2)*D := by ring
      _ ≤ r^2*(17*D + 4*C.card) := lower.trans total
  have hcut := Nat.le_of_mul_le_mul_left comp (pow_pos hr 2)
  have hDC : D ≤ C.card := by omega
  have hrem := Nat.mod_lt N hMp
  have hsum : M*D + N%M = N := Nat.div_add_mod N M
  calc N ≤ M*(D+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ M*(2*D) := Nat.mul_le_mul_left M (by omega)
    _ = (2*M)*D := by ring
    _ ≤ (2*M)*C.card := Nat.mul_le_mul_left _ hDC

end E158

end Erdos158ColorCollisionSupport

namespace OMA.R_Erdos158_erdos_158_R1_H2_R1

open Filter Real Erdos158ColorCollisionSupport.E158
open scoped Classical

/-- All fixed positive differences occur finitely often. Every sufficiently large
prefix has linearly many proper equal sums in one color for every prescribed
finite coloring, even after restricting the shorter outside gap to N/q. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    (∀ d : ℕ, 0 < d → {a | a ∈ A ∧ a+d ∈ A}.Finite) →
    (∀ r q : ℕ, 0 < r → ∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ,
      (∀ x, χ x < r) → N ≤ L*((fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N))) A χ q N).card) →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ)^(-1/2 : ℝ)) atTop = 0

/-- Some fixed positive difference occurs infinitely often, with the same uniform
monochromatic proper equal-sum obstruction on every sufficiently large prefix. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    (∃ d : ℕ, 0 < d ∧ {a | a ∈ A ∧ a+d ∈ A}.Infinite) →
    (∀ r q : ℕ, 0 < r → ∃ L > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ χ : ℕ → ℕ,
      (∀ x, χ x < r) → N ≤ L*((fun (A : Set ℕ) (χ : ℕ → ℕ) (q N : ℕ) => (show Finset ℕ from by classical exact (Finset.range (2*N)).filter (fun s => ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a < b ∧ b < c ∧ c < d ∧ d < N ∧ a+d = s ∧ b+c = s ∧ χ a = χ b ∧ χ a = χ c ∧ χ a = χ d ∧ q*(b-a) ≤ N))) A χ q N).card) →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ)^(-1/2 : ℝ)) atTop = 0

theorem main : H1 → H2 → OMA.R_Erdos158_erdos_158_R1.H2 := by
  intro hfin hinf A hA hB hS
  by_contra hne
  have hcolor := monochromatic_collisions hB hne
  by_cases h : ∀ d : ℕ, 0 < d → {a | a ∈ A ∧ a+d ∈ A}.Finite
  · exact hne (hfin A hA hB hS h hcolor)
  · push Not at h
    exact hne (hinf A hA hB hS h hcolor)

end OMA.R_Erdos158_erdos_158_R1_H2_R1
