import FormalConjectures.ErdosProblems.«1030»
import Mathlib

-- Reduction Erdos1030.erdos_1030.R2 of Erdős Problem 1030
-- Credit: @Saschadss

/-!
# Erdős 1947 probabilistic lower bound and geometric-mean balance reduction for Erdős Problem 1030

Reduces `Erdos1030.erdos_1030` (existence of `c > 0` and `L > 1 + c` such that
`R(k + 1, k) / R(k, k) → L`) to two purely qualitative asymptotic regularity hypotheses
neither of which assumes any lower bound strictly above `1`:

* `H1` (Geometric-mean balance): `(R(k + 1, k + 1) * R(k, k)) / R(k + 1, k) ^ 2 → 1`.
* `H2` (Diagonal step-ratio convergence): `∃ L₂ : ℝ, R(k + 1, k + 1) / R(k, k) → L₂`.

Inside `main`, we prove completely from scratch in Lean 4:
1. **Erdős's 1947 probabilistic lower bound** (`erdos_1947_lower_bound`): by exact finite
   counting over labeled graphs on `Fin n` (`(edges n).powerset`), for every `k ≥ 3`,
   `2 ^ ((k - 2) / 2) < R(k, k)`.
2. **Telescoping ratio bound** (`limit_ge_sqrt_two`): any convergent diagonal ratio
   `R(k + 1, k + 1) / R(k, k) → L₂` must satisfy `√2 ≤ L₂` (comparing `R(k, k) ≤ C (L₂ + ε)^k`
   against `R(k, k) > 2 ^ ((k - 2) / 2)`).
3. **Square-root extraction**: combining `H1` and `H2` gives
   `R(k + 1, k) / R(k, k) → √L₂ ≥ 2 ^ (1/4) > 1 + 1/10`, closing `Erdos1030.erdos_1030`
   with explicit gap `c = 1/10`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R2

open Filter Finset SimpleGraph
open scoped Topology Classical

/-- Geometric-mean balance between the two off-diagonal half-steps of a diagonal Ramsey jump:
`(R(k + 1, k + 1) * R(k, k)) / R(k + 1, k) ^ 2 → 1`. -/
def H1 : Prop :=
  Tendsto
    (fun k : ℕ =>
      ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ)) /
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 2)
    atTop (𝓝 1)

/-- Convergence of the consecutive diagonal Ramsey ratio `R(k + 1, k + 1) / R(k, k)` to some
real limit (with no lower bound on the limit assumed). -/
def H2 : Prop :=
  ∃ L₂ : ℝ,
    Tendsto
      (fun k : ℕ =>
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) /
          (SimpleGraph.classicalRamsey k k : ℝ))
      atTop (𝓝 L₂)

lemma forcesClique_mono_offdiag {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose_offdiag (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let c (s : Finset (Fin ((l + k).choose l))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_classicalRamsey_of_cliqueFree {n k l : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    n < SimpleGraph.classicalRamsey k l := by
  have heq : SimpleGraph.classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k l ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose_offdiag k l⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact forcesClique_mono_offdiag hle hmem G ⟨hG1, hG2⟩

lemma card_lt_pairs {n : ℕ} (S : Finset (Fin n)) :
    2 * ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 < p.2)).card = S.card * S.card - S.card := by
  let A : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => p.2 < p.1)
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩, rfl⟩
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    exact lt_asymm h1 h2
  have hunion : A ∪ B = S.offDiag := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hgt⟩)
      · exact ⟨h1, h2, ne_of_lt hlt⟩
      · exact ⟨h1, h2, ne_of_gt hgt⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  have hcard : A.card + B.card = S.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hoff : S.offDiag.card = S.card * S.card - S.card := by
    have hdiag_disj : Disjoint S.diag S.offDiag := Finset.disjoint_diag_offDiag S
    have hdiag_un : S.diag ∪ S.offDiag = S ×ˢ S := Finset.diag_union_offDiag S
    have hsum : S.diag.card + S.offDiag.card = S.card * S.card := by
      rw [← Finset.card_union_of_disjoint hdiag_disj, hdiag_un, Finset.card_product]
    have hdc : S.diag.card = S.card := by
      symm
      refine Finset.card_bij (fun x _ => (x, x)) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_diag.mpr ⟨hx, rfl⟩
      · intro x₁ _ x₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        obtain ⟨hp1, hpeq⟩ := Finset.mem_diag.mp hp
        exact ⟨p.1, hp1, Prod.ext rfl hpeq⟩
    omega
  change 2 * A.card = S.card * S.card - S.card
  omega

lemma card_superset_in_powerset {α : Type*} {E F : Finset α} (hFE : F ⊆ E) :
    (E.powerset.filter (fun c : Finset α => F ⊆ c)).card = 2 ^ (E.card - F.card) := by
  have hbij : (E.powerset.filter (fun c : Finset α => F ⊆ c)).card = (E \ F).powerset.card := by
    refine Finset.card_bij (fun c _ => c \ F) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcE, _⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hcE) Subset.rfl)
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : F ⊆ c₁ := (Finset.mem_filter.mp hc₁).2
      have h2 : F ⊆ c₂ := (Finset.mem_filter.mp hc₂).2
      have h1' : (c₁ \ F) ∪ F = c₁ := Finset.sdiff_union_of_subset h1
      have h2' : (c₂ \ F) ∪ F = c₂ := Finset.sdiff_union_of_subset h2
      rw [← h1', ← h2', heq]
    · intro d hd
      have hdE : d ⊆ E \ F := Finset.mem_powerset.mp hd
      have hdF : Disjoint d F := Finset.disjoint_of_subset_left hdE disjoint_sdiff_self_left
      refine ⟨d ∪ F, ?_, Finset.union_sdiff_cancel_right hdF⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (hdE.trans Finset.sdiff_subset) hFE),
          Finset.subset_union_right⟩
  rw [hbij, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hFE]

/-- Erdős's 1947 probabilistic lower bound: for every `k ≥ 3`, `2 ^ ((k - 2) / 2) < R(k, k)`. -/
lemma erdos_1947_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ ((k - 2) / 2) < SimpleGraph.classicalRamsey k k := by
  let n : ℕ := 2 ^ ((k - 2) / 2)
  apply lt_classicalRamsey_of_cliqueFree
  let E : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let mkG (c : Finset (Fin n × Fin n)) (hc : c ⊆ E) : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u, v) ∈ c ∨ (v, u) ∈ c
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun u h => by
        rcases h with hu | hu <;> exact lt_irrefl u (Finset.mem_filter.mp (hc hu)).2⟩ }
  let edgesIn (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hE_sub : ∀ S : Finset (Fin n), edgesIn S ⊆ E := by
    intro S p hp
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
  let bad : Finset (Finset (Fin n × Fin n)) :=
    E.powerset.filter (fun c =>
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        edgesIn S ⊆ c ∨ Disjoint c (edgesIn S))
  have hbad_lt : bad.card < E.powerset.card := by
    by_cases hkn : k ≤ n
    · let e_k : ℕ := (k * k - k) / 2
      have he_k_eq : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (edgesIn S).card = e_k := by
        intro S hS
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have h2 : 2 * (edgesIn S).card = k * k - k := by
          have := card_lt_pairs S
          rw [hSc] at this
          exact this
        dsimp [e_k]
        rw [← h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have hbad_sub : bad ⊆
          ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S =>
            E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
            E.powerset.filter (fun c => Disjoint c (edgesIn S))) := by
        intro c hc
        obtain ⟨hcE, S, hS, hcond⟩ := Finset.mem_filter.mp hc
        refine Finset.mem_biUnion.mpr ⟨S, hS, ?_⟩
        rcases hcond with hsub | hdisj
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE, hsub⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE, hdisj⟩)
      have hle_sum : bad.card ≤
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ (E.card - e_k)) := by
        calc
          bad.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S =>
              E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
              E.powerset.filter (fun c => Disjoint c (edgesIn S)))).card := Finset.card_le_card hbad_sub
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                (E.powerset.filter (fun c => edgesIn S ⊆ c) ∪
                  E.powerset.filter (fun c => Disjoint c (edgesIn S))).card := Finset.card_biUnion_le
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ (E.card - e_k)) := by
                apply Finset.sum_le_sum
                intro S hS
                have hred : (E.powerset.filter (fun c => edgesIn S ⊆ c)).card = 2 ^ (E.card - e_k) := by
                  rw [← he_k_eq S hS]
                  convert card_superset_in_powerset (hE_sub S)
                have hblue_eq : E.powerset.filter (fun c => Disjoint c (edgesIn S)) = (E \ edgesIn S).powerset := by
                  ext c
                  simp only [Finset.mem_filter, Finset.mem_powerset]
                  constructor
                  · rintro ⟨hcE, hdisj⟩
                    exact Finset.subset_sdiff.mpr ⟨hcE, hdisj⟩
                  · intro hsub
                    exact ⟨hsub.trans Finset.sdiff_subset,
                      Finset.disjoint_of_subset_left hsub disjoint_sdiff_self_left⟩
                have hblue : (E.powerset.filter (fun c => Disjoint c (edgesIn S))).card = 2 ^ (E.card - e_k) := by
                  rw [hblue_eq, Finset.card_powerset, Finset.card_sdiff,
                    Finset.inter_eq_left.mpr (hE_sub S), he_k_eq S hS]
                have hun := Finset.card_union_le
                  (E.powerset.filter (fun c => edgesIn S ⊆ c))
                  (E.powerset.filter (fun c => Disjoint c (edgesIn S)))
                omega
      have hcard_choose : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hbad_le : bad.card ≤ n.choose k * 2 * 2 ^ (E.card - e_k) := by
        rw [Finset.sum_const, smul_eq_mul, hcard_choose] at hle_sum
        linarith
      have hek_le_E : e_k ≤ E.card := by
        obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
        have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
          Finset.mem_powersetCard.mpr hS
        rw [← he_k_eq S hSmem]
        exact Finset.card_le_card (hE_sub S)
      have hchoose_lt : n.choose k * 2 < 2 ^ e_k := by
        have hch_le : n.choose k ≤ n ^ k := by
          calc
            n.choose k ≤ n.descFactorial k := by
              have hfac := Nat.descFactorial_eq_factorial_mul_choose n k
              have hpos : 1 ≤ k.factorial := Nat.factorial_pos k
              nlinarith
            _ ≤ n ^ k := Nat.descFactorial_le_pow n k
        have hpow_eq : n ^ k * 2 = 2 ^ (k * ((k - 2) / 2) + 1) := by
          dsimp [n]
          rw [← pow_mul, mul_comm ((k - 2) / 2) k, pow_succ]
        have hexp_lt : k * ((k - 2) / 2) + 1 < e_k := by
          dsimp [e_k]
          have hk4 : 4 ≤ k := by
            by_contra hlt4
            have hk3 : k = 3 := by omega
            subst hk3
            norm_num [n] at hkn
          have h2div : 2 * ((k - 2) / 2) ≤ k - 2 := Nat.mul_div_le (k - 2) 2
          have hkk : 2 * (k * ((k - 2) / 2) + 1) ≤ k * (k - 2) + 2 := by
            have : k * (2 * ((k - 2) / 2)) ≤ k * (k - 2) := Nat.mul_le_mul_left k h2div
            linarith
          have hkk2 : k * (k - 2) + 4 ≤ k * k - k := by
            have h1 : k * (k - 2) = k * k - 2 * k := by rw [Nat.mul_sub_left_distrib, mul_comm k 2]
            have h2 : 2 * k ≤ k * k := by nlinarith
            omega
          have hmul : 2 * (k * ((k - 2) / 2) + 2) ≤ k * k - k := by omega
          have hdiv : k * ((k - 2) / 2) + 2 ≤ (k * k - k) / 2 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
          omega
        calc
          n.choose k * 2 ≤ n ^ k * 2 := Nat.mul_le_mul_right 2 hch_le
          _ = 2 ^ (k * ((k - 2) / 2) + 1) := hpow_eq
          _ < 2 ^ e_k := Nat.pow_lt_pow_right (by decide) hexp_lt
      rw [Finset.card_powerset]
      have hpow_split : 2 ^ E.card = 2 ^ e_k * 2 ^ (E.card - e_k) := by
        rw [← pow_add, Nat.add_sub_cancel' hek_le_E]
      rw [hpow_split]
      exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right hchoose_lt (by positivity))
    · have hbad_empty : bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        obtain ⟨_, S, hS, _⟩ := Finset.mem_filter.mp hc
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hSle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        omega
      rw [hbad_empty, Finset.card_empty, Finset.card_powerset]
      positivity
  have hnonempty : (E.powerset \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : E.powerset ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hnonempty
  obtain ⟨hcE_mem, hc_not_bad⟩ := Finset.mem_sdiff.mp hc
  have hcE : c ⊆ E := Finset.mem_powerset.mp hcE_mem
  refine ⟨mkG c hcE, ?_, ?_⟩
  · intro S hS
    apply hc_not_bad
    refine Finset.mem_filter.mpr ⟨hcE_mem, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, Or.inl ?_⟩
    intro p hp
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    have hadj := hS.1 hp1 hp2 (ne_of_lt hlt)
    rcases hadj with h1 | h2
    · exact h1
    · exfalso
      exact lt_asymm hlt (Finset.mem_filter.mp (hcE h2)).2
  · intro S hS
    apply hc_not_bad
    refine Finset.mem_filter.mpr ⟨hcE_mem, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.2⟩, Or.inr ?_⟩
    refine Finset.disjoint_left.mpr fun p hpc hpS => ?_
    obtain ⟨hpSS, hlt⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpSS
    have hadj : (mkG c hcE)ᶜ.Adj p.1 p.2 := hS.1 hp1 hp2 (ne_of_lt hlt)
    exact ((mkG c hcE).compl_adj p.1 p.2).mp hadj |>.2 (Or.inl hpc)

lemma limit_ge_sqrt_two {L₂ : ℝ}
    (hlim : Tendsto
      (fun k : ℕ =>
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) /
          (SimpleGraph.classicalRamsey k k : ℝ))
      atTop (𝓝 L₂)) :
    Real.sqrt 2 ≤ L₂ := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (Real.sqrt 2 - L₂) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let ρ : ℝ := max (1 / 2) (L₂ + ε)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt : ρ < Real.sqrt 2 := by
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact max_lt hsqrt_gt (by dsimp [ε]; linarith)
  have hev := Metric.tendsto_atTop.mp hlim ε hε
  obtain ⟨K₀, hK₀⟩ := hev
  let K : ℕ := max 3 K₀
  have hK3 : 3 ≤ K := le_max_left 3 K₀
  have hR_pos : ∀ k : ℕ, 3 ≤ k → (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
    intro k hk
    have hgt := erdos_1947_lower_bound hk
    have hpos : 0 < SimpleGraph.classicalRamsey k k := lt_of_le_of_lt (Nat.zero_le _) hgt
    exact_mod_cast hpos
  have hstep : ∀ k : ℕ, K ≤ k →
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ≤
        ρ * (SimpleGraph.classicalRamsey k k : ℝ) := by
    intro k hk
    have hclose := hK₀ k (le_trans (le_max_right 3 K₀) hk)
    rw [Real.dist_eq, abs_lt] at hclose
    have hdiv_le : (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) /
        (SimpleGraph.classicalRamsey k k : ℝ) ≤ ρ :=
      le_trans (by linarith : (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) /
        (SimpleGraph.classicalRamsey k k : ℝ) ≤ L₂ + ε) (le_max_right _ _)
    exact (div_le_iff₀ (hR_pos k (le_trans hK3 hk))).mp hdiv_le
  have hind : ∀ t : ℕ,
      (SimpleGraph.classicalRamsey (K + t) (K + t) : ℝ) ≤
        (SimpleGraph.classicalRamsey K K : ℝ) * ρ ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hstep (K + t) (by omega)
      rw [show K + (t + 1) = (K + t) + 1 by omega]
      calc
        (SimpleGraph.classicalRamsey (K + t + 1) (K + t + 1) : ℝ)
            ≤ ρ * (SimpleGraph.classicalRamsey (K + t) (K + t) : ℝ) := h1
        _ ≤ ρ * ((SimpleGraph.classicalRamsey K K : ℝ) * ρ ^ t) :=
              mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = (SimpleGraph.classicalRamsey K K : ℝ) * ρ ^ (t + 1) := by
              rw [pow_succ]; ring
  have hratio_lt1 : ρ / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hρ_lt
  have hratio_nn : 0 ≤ ρ / Real.sqrt 2 := div_nonneg hρ_pos.le (Real.sqrt_nonneg 2)
  have htend0 : Tendsto (fun t : ℕ => (ρ / Real.sqrt 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1
  let B : ℝ := 1 / (4 * (SimpleGraph.classicalRamsey K K : ℝ))
  have hBpos : 0 < B := by
    dsimp [B]
    have := hR_pos K hK3
    positivity
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp htend0 B hBpos)
  have ht0 := ht t le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn t)] at ht0
  have hlow : (Real.sqrt 2) ^ t / 4 ≤ (SimpleGraph.classicalRamsey (K + t) (K + t) : ℝ) := by
    have h1 := erdos_1947_lower_bound (k := K + t) (by omega)
    have h1R : ((2 ^ ((K + t - 2) / 2) : ℕ) : ℝ) < (SimpleGraph.classicalRamsey (K + t) (K + t) : ℝ) := by
      exact_mod_cast h1
    have h2 : (Real.sqrt 2) ^ t / 4 ≤ (2 : ℝ) ^ ((K + t - 2) / 2) := by
      have hsq : (Real.sqrt 2) ^ (2 * ((K + t - 2) / 2)) = (2 : ℝ) ^ ((K + t - 2) / 2) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
      have h4 : (Real.sqrt 2) ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
        norm_num
      have hexp : t ≤ 2 * ((K + t - 2) / 2) + 4 := by omega
      have hpow : (Real.sqrt 2) ^ t ≤ (Real.sqrt 2) ^ (2 * ((K + t - 2) / 2) + 4) :=
        pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; norm_num) hexp
      rw [pow_add, hsq, h4] at hpow
      linarith
    push_cast at h1R
    linarith
  have hup := hind t
  have hcomb : (Real.sqrt 2) ^ t / 4 ≤ (SimpleGraph.classicalRamsey K K : ℝ) * ρ ^ t :=
    hlow.trans hup
  have hsqrt_t_pos : 0 < (Real.sqrt 2) ^ t := pow_pos (Real.sqrt_pos.mpr (by norm_num)) t
  have hRK_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey K K : ℝ) := hR_pos K hK3
  have hgeB : B ≤ (ρ / Real.sqrt 2) ^ t := by
    dsimp [B]
    rw [div_pow, div_le_div_iff₀ (by positivity) hsqrt_t_pos]
    linarith
  linarith

theorem main : H1 → H2 → type_of% @Erdos1030.erdos_1030 := by
  intro hbal hconv
  obtain ⟨L₂, hL₂⟩ := hconv
  have hL₂_ge : Real.sqrt 2 ≤ L₂ := limit_ge_sqrt_two hL₂
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hL₂_ge
  let r : ℕ → ℝ := fun k =>
    (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ)
  have hsq_lim : Tendsto (fun k : ℕ => (r k) ^ 2) atTop (𝓝 L₂) := by
    have hdiv := hL₂.div hbal one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 3, hbal.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with k hk hbal_pos
    have hRk_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
      have := erdos_1947_lower_bound hk
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) this)
    have hRkk_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) := by
      have := erdos_1947_lower_bound (by omega : 3 ≤ k + 1)
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) this)
    have hRk1k_ne : (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide), div_zero] at hbal_pos
      linarith
    dsimp [r]
    field_simp [hRk_pos.ne', hRkk_pos.ne', hRk1k_ne]
  have hr_lim : Tendsto r atTop (𝓝 (Real.sqrt L₂)) := by
    have hsqrt := (Real.continuous_sqrt.tendsto L₂).comp hsq_lim
    refine hsqrt.congr fun k => ?_
    have hr_nn : 0 ≤ r k := by dsimp [r]; positivity
    exact Real.sqrt_sq hr_nn
  have hgt : 1 + (1 / 10 : ℝ) < Real.sqrt L₂ := by
    have h1 : (1 + (1 / 10 : ℝ)) ^ 2 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by positivity)]
      norm_num
    have h2 : (1 + (1 / 10 : ℝ)) ^ 2 < L₂ := lt_of_lt_of_le h1 hL₂_ge
    exact (Real.lt_sqrt (by positivity)).mpr h2
  exact ⟨1 / 10, by norm_num, Real.sqrt L₂, hr_lim, hgt⟩

end OMA.R_Erdos1030_erdos_1030_R2
