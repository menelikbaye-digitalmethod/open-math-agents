import OMAStatements.S_mo_116884

open OMA.S_mo_116884
open scoped Classical

section MO116884

private def Respects {n : ℕ} (A : Finset (Fin (2 * n))) (G : SimpleGraph (Fin (2 * n))) : Prop :=
  ∀ u v, G.Adj u v → (u ∈ A) ≠ (v ∈ A)

private noncomputable def graphsOf {n : ℕ} (A : Finset (Fin (2 * n))) :
    Finset (SimpleGraph (Fin (2 * n))) :=
  Finset.univ.filter (Respects A)

private def graphOfBip {n : ℕ} (A : Finset (Fin (2 * n))) (M : ↥A → ↥(Aᶜ) → Bool) :
    SimpleGraph (Fin (2 * n)) where
  Adj u v :=
    (∃ hu : u ∈ A, ∃ hv : v ∈ Aᶜ, M ⟨u, hu⟩ ⟨v, hv⟩ = true) ∨
    (∃ hv : v ∈ A, ∃ hu : u ∈ Aᶜ, M ⟨v, hv⟩ ⟨u, hu⟩ = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hu, hu', _⟩ | ⟨hu, hu', _⟩
    · exact (Finset.mem_compl.1 hu') hu
    · exact (Finset.mem_compl.1 hu') hu⟩

private lemma graphOfBip_respects {n : ℕ} (A : Finset (Fin (2 * n))) (M : ↥A → ↥(Aᶜ) → Bool) :
    Respects A (graphOfBip A M) := by
  intro u v h
  rcases h with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩
  · have hv' : v ∉ A := Finset.mem_compl.1 hv
    intro heq
    exact hv' (heq ▸ hu)
  · have hu' : u ∉ A := Finset.mem_compl.1 hu
    intro heq
    exact hu' (heq.symm ▸ hv)

private lemma graphOfBip_adj_iff {n : ℕ} (A : Finset (Fin (2 * n))) (M : ↥A → ↥(Aᶜ) → Bool)
    (a : ↥A) (b : ↥(Aᶜ)) :
    (graphOfBip A M).Adj a.1 b.1 ↔ M a b = true := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hb, _, _⟩)
    · exact h
    · exact ((Finset.mem_compl.1 b.2) hb).elim
  · intro h
    exact Or.inl ⟨a.2, b.2, h⟩

private noncomputable def bipEquiv {n : ℕ} (A : Finset (Fin (2 * n))) :
    (↥A → ↥(Aᶜ) → Bool) ≃ ↥(graphsOf A) where
  toFun M := ⟨graphOfBip A M, Finset.mem_filter.2 ⟨Finset.mem_univ _, graphOfBip_respects A M⟩⟩
  invFun G := fun a b => decide (G.1.Adj a.1 b.1)
  left_inv M := by
    funext a b
    simp [graphOfBip_adj_iff]
  right_inv G := by
    apply Subtype.ext
    ext u v
    have hR : Respects A G.1 := (Finset.mem_filter.1 G.2).2
    constructor
    · rintro (⟨hu, hv, h⟩ | ⟨hv, hu, h⟩)
      · exact of_decide_eq_true h
      · exact G.1.adj_symm (of_decide_eq_true h)
    · intro hadj
      have hne := hR u v hadj
      by_cases hu : u ∈ A
      · have hv : v ∉ A := fun hv => hne (propext ⟨fun _ => hv, fun _ => hu⟩)
        exact Or.inl ⟨hu, Finset.mem_compl.2 hv, decide_eq_true hadj⟩
      · have hv : v ∈ A := by
          by_contra hv
          exact hne (propext ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩)
        exact Or.inr ⟨hv, Finset.mem_compl.2 hu, decide_eq_true (G.1.adj_symm hadj)⟩

private lemma card_graphsOf {n : ℕ} (A : Finset (Fin (2 * n))) :
    (graphsOf A).card = 2 ^ (A.card * Aᶜ.card) := by
  have h1 := Fintype.card_congr (bipEquiv A)
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at h1
  rw [← h1, ← pow_mul, mul_comm]

private lemma respects_compl {n : ℕ} (A : Finset (Fin (2 * n))) (G : SimpleGraph (Fin (2 * n))) :
    Respects Aᶜ G ↔ Respects A G := by
  constructor <;> intro h u v hadj
  · have := h u v hadj
    simp only [Finset.mem_compl] at this
    intro heq
    exact this (congrArg Not heq)
  · have := h u v hadj
    simp only [Finset.mem_compl]
    intro heq
    exact this (propext ⟨fun hu => not_not.1 (heq ▸ not_not.2 hu),
      fun hv => not_not.1 (heq.symm ▸ not_not.2 hv)⟩)

private lemma card_balanced_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
      HasBalancedBipartition G)).card ≤
      Nat.choose (2 * n) n * 2 ^ (n * n) := by
  let balSet := Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
    HasBalancedBipartition G)
  let sets := (Finset.univ : Finset (Fin (2 * n))).powersetCard n
  have hlow : 2 * balSet.card ≤
      ∑ G ∈ balSet, ∑ A ∈ sets, (if Respects A G then 1 else 0) := by
    have hconst : 2 * balSet.card = ∑ _G ∈ balSet, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun G hG => ?_
    rcases (Finset.mem_filter.1 hG).2 with ⟨A, hAcard, hAResp⟩
    have hAc_card : Aᶜ.card = n := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
      omega
    have hAne : A ≠ Aᶜ := by
      have hpos : 0 < A.card := by omega
      rcases Finset.card_pos.1 hpos with ⟨x, hx⟩
      intro heq
      have hx' : x ∈ Aᶜ := heq ▸ hx
      exact (Finset.mem_compl.1 hx') hx
    have hAmem : A ∈ sets := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hAcard⟩
    have hAcmem : Aᶜ ∈ sets := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hAc_card⟩
    have hpair : ({A, Aᶜ} : Finset (Finset (Fin (2 * n)))) ⊆ sets := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have hAResp' : Respects A G := hAResp
    calc
      2 = ∑ X ∈ ({A, Aᶜ} : Finset _), (if Respects X G then 1 else 0) := by
        rw [Finset.sum_pair hAne, if_pos hAResp', if_pos ((respects_compl A G).2 hAResp')]
      _ ≤ ∑ X ∈ sets, (if Respects X G then 1 else 0) := Finset.sum_le_sum_of_subset hpair
  have hhigh : (∑ G ∈ balSet, ∑ A ∈ sets, (if Respects A G then 1 else 0)) ≤
      Nat.choose (2 * n) n * 2 ^ (n * n) := by
    rw [Finset.sum_comm]
    have hsets_card : sets.card = Nat.choose (2 * n) n := by
      simp [sets]
    calc
      (∑ A ∈ sets, ∑ G ∈ balSet, (if Respects A G then 1 else 0))
          ≤ ∑ _A ∈ sets, 2 ^ (n * n) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAcard : A.card = n := (Finset.mem_powersetCard.1 hA).2
            have hAc_card : Aᶜ.card = n := by
              rw [Finset.card_compl, Fintype.card_fin, hAcard]
              omega
            have hle : (∑ G ∈ balSet, (if Respects A G then 1 else 0)) ≤ (graphsOf A).card := by
              rw [Finset.sum_boole, Nat.cast_id]
              exact Finset.card_le_card (fun G hG =>
                Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hG).2⟩)
            rw [card_graphsOf, hAcard, hAc_card] at hle
            exact hle
      _ = Nat.choose (2 * n) n * 2 ^ (n * n) := by
        rw [Finset.sum_const, smul_eq_mul, hsets_card]
  exact hlow.trans hhigh

private lemma walk_parity {n : ℕ} {G : SimpleGraph (Fin (2 * n))}
    {A C : Finset (Fin (2 * n))} (hA : Respects A G) (hC : Respects C G)
    {u w : Fin (2 * n)} (p : G.Walk u w) :
    ((w ∈ C) ↔ (w ∈ A)) ↔ ((u ∈ C) ↔ (u ∈ A)) := by
  induction p with
  | nil => exact Iff.rfl
  | @cons u v w hadj _ ih =>
    have h1 := hA u v hadj
    have h2 := hC u v hadj
    have hstep : ((v ∈ C) ↔ (v ∈ A)) ↔ ((u ∈ C) ↔ (u ∈ A)) := by
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
        by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C <;> simp_all
    exact ih.trans hstep

private lemma unique_bipartition {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (2 * n))}
    (hconn : G.Connected) {A C : Finset (Fin (2 * n))}
    (hA : Respects A G) (hC : Respects C G) :
    C = A ∨ C = Aᶜ := by
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  by_cases h0 : (v₀ ∈ C) ↔ (v₀ ∈ A)
  · left
    ext w
    rcases hconn v₀ w with ⟨p⟩
    exact (walk_parity hA hC p).2 h0
  · right
    ext w
    rcases hconn v₀ w with ⟨p⟩
    have hw : ¬ ((w ∈ C) ↔ (w ∈ A)) := fun hw => h0 ((walk_parity hA hC p).1 hw)
    rw [Finset.mem_compl]
    by_cases hwA : w ∈ A <;> by_cases hwC : w ∈ C <;> simp_all

private def GoodMat {n : ℕ} (A : Finset (Fin (2 * n))) (M : ↥A → ↥(Aᶜ) → Bool) : Prop :=
  (∀ a : ↥A, ∃ b : ↥(Aᶜ), M a b = true) ∧
  (∀ b₁ b₂ : ↥(Aᶜ), b₁ ≠ b₂ → ∃ a : ↥A, M a b₁ = true ∧ M a b₂ = true)

private lemma connected_of_good {n : ℕ} (hn : 2 ≤ n) {A : Finset (Fin (2 * n))}
    (hA : A.card = n + 1) {M : ↥A → ↥(Aᶜ) → Bool} (hM : GoodMat A M) :
    (graphOfBip A M).Connected := by
  have hAc_card : Aᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  have hAc_pos : 0 < Aᶜ.card := by omega
  rcases Finset.card_pos.1 hAc_pos with ⟨v₀, hv₀⟩
  let b₀ : ↥(Aᶜ) := ⟨v₀, hv₀⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨b₀.1, fun w => ?_⟩
  have hreachB : ∀ b : ↥(Aᶜ), (graphOfBip A M).Reachable b₀.1 b.1 := by
    intro b
    by_cases hbb : b₀ = b
    · subst hbb; exact SimpleGraph.Reachable.refl _
    · rcases hM.2 b₀ b hbb with ⟨a, ha0, hab⟩
      have h1 : (graphOfBip A M).Adj b₀.1 a.1 := Or.inr ⟨a.2, b₀.2, ha0⟩
      have h2 : (graphOfBip A M).Adj a.1 b.1 := Or.inl ⟨a.2, b.2, hab⟩
      exact h1.reachable.trans h2.reachable
  by_cases hw : w ∈ Aᶜ
  · exact hreachB ⟨w, hw⟩
  · have hwA : w ∈ A := by
      by_contra h
      exact hw (Finset.mem_compl.2 h)
    rcases hM.1 ⟨w, hwA⟩ with ⟨b, hwb⟩
    have hadj : (graphOfBip A M).Adj b.1 w := Or.inr ⟨hwA, b.2, hwb⟩
    exact (hreachB b).trans hadj.reachable

private lemma bound_pow_a {n : ℕ} (hn : 30 ≤ n) : 100 * (n + 1) ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

private lemma bound_pow_b {n : ℕ} (hn : 30 ≤ n) :
    50 * (n - 1) * (n - 2) * 3 ^ (n + 1) ≤ 9 * 2 ^ (2 * n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 1 - 2 = k - 1 := by omega
    have h3 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [h1, h2, h3, pow_succ 3 (k + 1), pow_add 2 (2 * k + 2) 2]
    have hrat : 50 * k * (k - 1) * 3 ≤ 50 * (k - 1) * (k - 2) * 4 := by
      have hk2 : 2 ≤ k := by omega
      zify [hk2, show 1 ≤ k by omega]
      nlinarith
    calc
      50 * k * (k - 1) * (3 ^ (k + 1) * 3)
          = (50 * k * (k - 1) * 3) * 3 ^ (k + 1) := by ring
      _ ≤ (50 * (k - 1) * (k - 2) * 4) * 3 ^ (k + 1) := Nat.mul_le_mul_right _ hrat
      _ = 4 * (50 * (k - 1) * (k - 2) * 3 ^ (k + 1)) := by ring
      _ ≤ 4 * (9 * 2 ^ (2 * k + 2)) := Nat.mul_le_mul_left 4 ih
      _ = 9 * (2 ^ (2 * k + 2) * 2 ^ 2) := by ring

private lemma card_bad1_single {n : ℕ} {A : Finset (Fin (2 * n))} (hA : A.card = n + 1)
    (a : ↥A) :
    (Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∀ b, M a b = false)).card ≤
      2 ^ (n * (n - 1)) := by
  have hAc : Aᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  let S := Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∀ b, M a b = false)
  let f : ↥S → ({a' : ↥A // a' ≠ a} → ↥(Aᶜ) → Bool) := fun M a' b => M.1 a'.1 b
  have hfinj : Function.Injective f := by
    intro M₁ M₂ h
    apply Subtype.ext
    funext a' b
    by_cases ha' : a' = a
    · subst ha'
      rw [(Finset.mem_filter.1 M₁.2).2 b, (Finset.mem_filter.1 M₂.2).2 b]
    · exact congrFun (congrFun h ⟨a', ha'⟩) b
  have hle := Fintype.card_le_of_injective f hfinj
  have hcardA' : Fintype.card {a' : ↥A // a' ≠ a} = n := by
    have : Fintype.card {a' : ↥A // a' ≠ a} = (Finset.univ.erase a).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_erase.1 x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_coe, hA]
    omega
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, hcardA', hAc] at hle
  rw [← pow_mul, mul_comm (n - 1) n] at hle
  exact hle

private lemma card_bad2_single {n : ℕ} (hn : 3 ≤ n) {A : Finset (Fin (2 * n))}
    (hA : A.card = n + 1) {b₁ b₂ : ↥(Aᶜ)} (hb : b₁ ≠ b₂) :
    (Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
      ∀ a, ¬ (M a b₁ = true ∧ M a b₂ = true))).card ≤
      3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3)) := by
  have hAc : Aᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  let S := Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
    ∀ a, ¬ (M a b₁ = true ∧ M a b₂ = true))
  let T3 := {p : Bool × Bool // p ≠ (true, true)}
  let B' := {b : ↥(Aᶜ) // b ≠ b₁ ∧ b ≠ b₂}
  let f : ↥S → (↥A → T3) × (↥A → B' → Bool) := fun M =>
    (fun a => ⟨(M.1 a b₁, M.1 a b₂), fun heq =>
      (Finset.mem_filter.1 M.2).2 a ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩⟩,
     fun a b => M.1 a b.1)
  have hfinj : Function.Injective f := by
    intro M₁ M₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Subtype.ext
    funext a b
    by_cases hb1 : b = b₁
    · subst hb1
      exact congrArg (fun x => x.1.1) (congrFun h1 a)
    · by_cases hb2 : b = b₂
      · subst hb2
        exact congrArg (fun x => x.1.2) (congrFun h1 a)
      · exact congrFun (congrFun h2 a) ⟨b, hb1, hb2⟩
  have hle := Fintype.card_le_of_injective f hfinj
  have hT3 : Fintype.card T3 = 3 := by decide
  have hB' : Fintype.card B' = n - 3 := by
    have : Fintype.card B' = ((Finset.univ.erase b₁).erase b₂).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_erase.2 ⟨x.2.2,
            Finset.mem_erase.2 ⟨x.2.1, Finset.mem_univ _⟩⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_erase.1 (Finset.mem_erase.1 x.2).2).1,
            (Finset.mem_erase.1 x.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [this, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ, Fintype.card_coe, hAc]
    omega
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    hT3, hB', hA] at hle
  rw [← pow_mul, mul_comm (n - 3) (n + 1)] at hle
  exact hle

private lemma card_lt_pairs {n : ℕ} {A : Finset (Fin (2 * n))} (hA : A.card = n + 1) :
    2 * (Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.1.1 < p.2.1)).card =
      (n - 1) * (n - 2) := by
  have hAc : Aᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  let P_lt := Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.1.1 < p.2.1)
  let P_gt := Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.2.1 < p.1.1)
  let P_ne := Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.1 ≠ p.2)
  let P_eq := Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.1 = p.2)
  have hswap : P_lt.card = P_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.1 hp1).2 (Finset.mem_filter.1 hp2).2
  have hunion : P_lt ∪ P_gt = P_ne := by
    ext ⟨b₁, b₂⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P_lt, P_gt, P_ne]
    constructor
    · rintro (h | h) heq
      · subst heq; exact lt_irrefl _ h
      · subst heq; exact lt_irrefl _ h
    · intro hne
      have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
      exact lt_or_gt_of_ne hne'
  have hcard_eq : P_eq.card = n - 1 := by
    have : P_eq.card = (Finset.univ : Finset ↥(Aᶜ)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp1 p₂ hp2 h
        exact Prod.ext h ((Finset.mem_filter.1 hp1).2.symm.trans (h.trans (Finset.mem_filter.1 hp2).2))
      · intro b _
        exact ⟨(b, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [this, Finset.card_univ, Fintype.card_coe, hAc]
  have htot : P_ne.card + P_eq.card = (n - 1) * (n - 1) := by
    have hpart : P_ne.card + P_eq.card = (Finset.univ : Finset (↥(Aᶜ) × ↥(Aᶜ))).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P_ne, P_eq]
        tauto
      · rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    rw [hpart, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, hAc]
  have hsum : 2 * P_lt.card = P_ne.card := by
    rw [two_mul, ← hunion, Finset.card_union_of_disjoint hdisj, hswap]
  rw [hsum]
  have : P_ne.card = (n - 1) * (n - 1) - (n - 1) := by omega
  rw [this]
  cases hk : n - 1 with
  | zero => simp
  | succ m =>
    have hm : n - 2 = m := by omega
    rw [hm, Nat.mul_succ, Nat.add_sub_cancel]

private lemma card_connGraphs_lower {n : ℕ} (hn : 30 ≤ n) {A : Finset (Fin (2 * n))}
    (hA : A.card = n + 1) :
    9 * 2 ^ ((n + 1) * (n - 1)) ≤
      10 * ((graphsOf A).filter SimpleGraph.Connected).card := by
  have hAc : Aᶜ.card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  let goodMat := Finset.univ.filter (GoodMat A)
  let bad1 := Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∃ a, ∀ b, M a b = false)
  let bad2 := Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
    ∃ b₁ b₂ : ↥(Aᶜ), b₁ ≠ b₂ ∧ ∀ a, ¬ (M a b₁ = true ∧ M a b₂ = true))
  have hgood_le_conn : goodMat.card ≤ ((graphsOf A).filter SimpleGraph.Connected).card := by
    refine Finset.card_le_card_of_injOn (fun M => graphOfBip A M) ?_ ?_
    · intro M hM
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, graphOfBip_respects A M⟩,
        connected_of_good (by omega) hA (Finset.mem_filter.1 hM).2⟩
    · intro M₁ _ M₂ _ heq
      funext a b
      have := congrArg (fun G : SimpleGraph _ => G.Adj a.1 b.1) heq
      simp only [graphOfBip_adj_iff] at this
      cases h1 : M₁ a b <;> cases h2 : M₂ a b <;> simp_all
  have htot : 2 ^ ((n + 1) * (n - 1)) ≤ goodMat.card + bad1.card + bad2.card := by
    have hcard_univ : (Finset.univ : Finset (↥A → ↥(Aᶜ) → Bool)).card = 2 ^ ((n + 1) * (n - 1)) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Fintype.card_coe, hA, hAc, ← pow_mul, mul_comm]
    rw [← hcard_univ]
    have hcov : (Finset.univ : Finset (↥A → ↥(Aᶜ) → Bool)) ⊆ goodMat ∪ bad1 ∪ bad2 := by
      intro M _
      by_cases hG : GoodMat A M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩))
      · unfold GoodMat at hG
        push Not at hG
        by_cases h1 : ∀ a : ↥A, ∃ b : ↥(Aᶜ), M a b = true
        · rcases hG h1 with ⟨b₁, b₂, hne, hall⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b₁, b₂, hne,
            fun a ⟨ha1, ha2⟩ => hall a ha1 ha2⟩)
        · push Not at h1
          rcases h1 with ⟨a, ha⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, fun b => ?_⟩))
          cases hMb : M a b
          · rfl
          · exact (ha b hMb).elim
    calc
      (Finset.univ : Finset _).card ≤ (goodMat ∪ bad1 ∪ bad2).card := Finset.card_le_card hcov
      _ ≤ (goodMat ∪ bad1).card + bad2.card := Finset.card_union_le _ _
      _ ≤ goodMat.card + bad1.card + bad2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hbad1 : bad1.card ≤ (n + 1) * 2 ^ (n * (n - 1)) := by
    have hsub : bad1 ⊆ Finset.univ.biUnion (fun a : ↥A =>
        Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∀ b, M a b = false)) := by
      intro M hM
      rcases (Finset.mem_filter.1 hM).2 with ⟨a, ha⟩
      exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    calc
      bad1.card ≤ (Finset.univ.biUnion fun a : ↥A =>
          Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∀ b, M a b = false)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ a : ↥A, (Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool => ∀ b, M a b = false)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a : ↥A, 2 ^ (n * (n - 1)) := Finset.sum_le_sum fun a _ => card_bad1_single hA a
      _ = (n + 1) * 2 ^ (n * (n - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hA, smul_eq_mul]
  have hbad2 : 2 * bad2.card ≤ (n - 1) * (n - 2) * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by
    let P_lt := Finset.univ.filter (fun p : ↥(Aᶜ) × ↥(Aᶜ) => p.1.1 < p.2.1)
    have hsub : bad2 ⊆ P_lt.biUnion (fun p =>
        Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
          ∀ a, ¬ (M a p.1 = true ∧ M a p.2 = true))) := by
      intro M hM
      rcases (Finset.mem_filter.1 hM).2 with ⟨b₁, b₂, hne, hall⟩
      have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Finset.mem_biUnion.2 ⟨(b₁, b₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩⟩
      · refine Finset.mem_biUnion.2 ⟨(b₂, b₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ⟨h2, h1⟩ => hall a ⟨h1, h2⟩⟩⟩
    have hstep : bad2.card ≤ P_lt.card * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by
      calc
        bad2.card ≤ (P_lt.biUnion fun p =>
            Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
              ∀ a, ¬ (M a p.1 = true ∧ M a p.2 = true))).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P_lt, (Finset.univ.filter (fun M : ↥A → ↥(Aᶜ) → Bool =>
              ∀ a, ¬ (M a p.1 = true ∧ M a p.2 = true))).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P_lt, (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by
          refine Finset.sum_le_sum fun p hp => card_bad2_single (by omega) hA ?_
          intro heq
          exact lt_irrefl _ (heq ▸ (Finset.mem_filter.1 hp).2)
        _ = P_lt.card * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by
          rw [Finset.sum_const, smul_eq_mul]
    calc
      2 * bad2.card ≤ 2 * (P_lt.card * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3)))) :=
        Nat.mul_le_mul_left 2 hstep
      _ = (2 * P_lt.card) * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by ring
      _ = (n - 1) * (n - 2) * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3))) := by
        rw [card_lt_pairs hA]
  have h100_1 : 100 * bad1.card ≤ 2 ^ ((n + 1) * (n - 1)) := by
    have hexp : (n - 1) + n * (n - 1) = (n + 1) * (n - 1) := by
      have : 1 ≤ n := by omega
      zify [this]
      ring
    calc
      100 * bad1.card ≤ 100 * ((n + 1) * 2 ^ (n * (n - 1))) := Nat.mul_le_mul_left 100 hbad1
      _ = (100 * (n + 1)) * 2 ^ (n * (n - 1)) := by ring
      _ ≤ 2 ^ (n - 1) * 2 ^ (n * (n - 1)) := Nat.mul_le_mul_right _ (bound_pow_a hn)
      _ = 2 ^ ((n - 1) + n * (n - 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ ((n + 1) * (n - 1)) := by rw [hexp]
  have h100_2 : 100 * bad2.card ≤ 9 * 2 ^ ((n + 1) * (n - 1)) := by
    have hexp : (2 * n + 2) + (n + 1) * (n - 3) = (n + 1) * (n - 1) := by
      have h3 : 3 ≤ n := by omega
      zify [h3, show 1 ≤ n by omega]
      ring
    calc
      100 * bad2.card = 50 * (2 * bad2.card) := by ring
      _ ≤ 50 * ((n - 1) * (n - 2) * (3 ^ (n + 1) * 2 ^ ((n + 1) * (n - 3)))) :=
        Nat.mul_le_mul_left 50 hbad2
      _ = (50 * (n - 1) * (n - 2) * 3 ^ (n + 1)) * 2 ^ ((n + 1) * (n - 3)) := by ring
      _ ≤ (9 * 2 ^ (2 * n + 2)) * 2 ^ ((n + 1) * (n - 3)) :=
        Nat.mul_le_mul_right _ (bound_pow_b hn)
      _ = 9 * (2 ^ (2 * n + 2) * 2 ^ ((n + 1) * (n - 3))) := by ring
      _ = 9 * 2 ^ ((2 * n + 2) + (n + 1) * (n - 3)) := by rw [← pow_add]
      _ = 9 * 2 ^ ((n + 1) * (n - 1)) := by rw [hexp]
  have hgood : 9 * 2 ^ ((n + 1) * (n - 1)) ≤ 10 * goodMat.card := by omega
  exact hgood.trans (Nat.mul_le_mul_left 10 hgood_le_conn)

end MO116884

theorem OMA.solution : type_of% @OMA.S_mo_116884.main := by
  intro n hn
  let balSet := Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
    HasBalancedBipartition G)
  let bipSet := Finset.univ.filter (fun G : SimpleGraph (Fin (2 * n)) =>
    IsBipartite G)
  let sets1 := (Finset.univ : Finset (Fin (2 * n))).powersetCard (n + 1)
  let connOf (A : Finset (Fin (2 * n))) := (graphsOf A).filter SimpleGraph.Connected
  let unbalSet := sets1.biUnion connOf
  have hdisj_conn : Set.PairwiseDisjoint (sets1 : Set (Finset (Fin (2 * n)))) connOf := by
    intro A₁ hA₁ A₂ hA₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro G hG1 hG2
    have hR1 : Respects A₁ G := (Finset.mem_filter.1 (Finset.mem_filter.1 hG1).1).2
    have hC1 : G.Connected := (Finset.mem_filter.1 hG1).2
    have hR2 : Respects A₂ G := (Finset.mem_filter.1 (Finset.mem_filter.1 hG2).1).2
    rcases unique_bipartition (by omega) hC1 hR1 hR2 with rfl | hcompl
    · exact hne rfl
    · have h1 : A₁.card = n + 1 := (Finset.mem_powersetCard.1 hA₁).2
      have h2 : A₂.card = n + 1 := (Finset.mem_powersetCard.1 hA₂).2
      have hc : A₁ᶜ.card = n - 1 := by
        rw [Finset.card_compl, Fintype.card_fin, h1]; omega
      rw [hcompl, hc] at h2
      omega
  have hunbal_low : 9 * Nat.choose (2 * n) (n + 1) * 2 ^ ((n + 1) * (n - 1)) ≤
      10 * unbalSet.card := by
    rw [Finset.card_biUnion hdisj_conn, Finset.mul_sum]
    have hcard_sets1 : sets1.card = Nat.choose (2 * n) (n + 1) := by simp [sets1]
    calc
      9 * Nat.choose (2 * n) (n + 1) * 2 ^ ((n + 1) * (n - 1))
          = sets1.card * (9 * 2 ^ ((n + 1) * (n - 1))) := by rw [hcard_sets1]; ring
      _ = ∑ _A ∈ sets1, (9 * 2 ^ ((n + 1) * (n - 1))) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ sets1, 10 * (connOf A).card :=
        Finset.sum_le_sum fun A hA => card_connGraphs_lower hn (Finset.mem_powersetCard.1 hA).2
  have hdisj_bu : Disjoint balSet unbalSet := by
    rw [Finset.disjoint_left]
    intro G hGbal hGunbal
    rcases Finset.mem_biUnion.1 hGunbal with ⟨A, hA, hGA⟩
    rcases (Finset.mem_filter.1 hGbal).2 with ⟨C, hCcard, hCR⟩
    have hAR : Respects A G := (Finset.mem_filter.1 (Finset.mem_filter.1 hGA).1).2
    have hconn : G.Connected := (Finset.mem_filter.1 hGA).2
    have hAcard : A.card = n + 1 := (Finset.mem_powersetCard.1 hA).2
    have hAc_card : Aᶜ.card = n - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega
    rcases unique_bipartition (by omega) hconn hAR hCR with rfl | hcompl
    · omega
    · rw [hcompl, hAc_card] at hCcard; omega
  have hsub_bip : balSet ∪ unbalSet ⊆ bipSet := by
    intro G hG
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hG with hGb | hGu
    · rcases (Finset.mem_filter.1 hGb).2 with ⟨A, _, hAR⟩
      exact ⟨A, hAR⟩
    · rcases Finset.mem_biUnion.1 hGu with ⟨A, _, hGA⟩
      exact ⟨A, (Finset.mem_filter.1 (Finset.mem_filter.1 hGA).1).2⟩
  have hcard_bip : balSet.card + unbalSet.card ≤ bipSet.card := by
    rw [← Finset.card_union_of_disjoint hdisj_bu]
    exact Finset.card_le_card hsub_bip
  have hbal_up : 2 * balSet.card ≤ Nat.choose (2 * n) n * 2 ^ (n * n) :=
    card_balanced_bound (by omega)
  have hchoose : (n + 1) * Nat.choose (2 * n) (n + 1) = n * Nat.choose (2 * n) n := by
    have hc := Nat.choose_succ_right_eq (2 * n) n
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at hc
    linarith
  have hpow : 2 * 2 ^ ((n + 1) * (n - 1)) = 2 ^ (n * n) := by
    have hexp : (n + 1) * (n - 1) + 1 = n * n := by
      have : 1 ≤ n := by omega
      zify [this]
      ring
    rw [← hexp, pow_succ, mul_comm]
  have hcomp : 16 * (n + 1) * balSet.card ≤ 20 * (n + 1) * unbalSet.card := by
    calc
      16 * (n + 1) * balSet.card ≤ 18 * n * balSet.card := by
        have : 16 * (n + 1) ≤ 18 * n := by omega
        exact Nat.mul_le_mul_right _ this
      _ = 9 * n * (2 * balSet.card) := by ring
      _ ≤ 9 * n * (Nat.choose (2 * n) n * 2 ^ (n * n)) := Nat.mul_le_mul_left _ hbal_up
      _ = 9 * (n * Nat.choose (2 * n) n) * (2 * 2 ^ ((n + 1) * (n - 1))) := by rw [← hpow]; ring
      _ = 9 * ((n + 1) * Nat.choose (2 * n) (n + 1)) * (2 * 2 ^ ((n + 1) * (n - 1))) := by
        rw [← hchoose]
      _ = 2 * (n + 1) * (9 * Nat.choose (2 * n) (n + 1) * 2 ^ ((n + 1) * (n - 1))) := by ring
      _ ≤ 2 * (n + 1) * (10 * unbalSet.card) := Nat.mul_le_mul_left _ hunbal_low
      _ = 20 * (n + 1) * unbalSet.card := by ring
  have hratio : 4 * balSet.card ≤ 5 * unbalSet.card := by
    have hpos : 0 < 4 * (n + 1) := by omega
    have hmul : (4 * (n + 1)) * (4 * balSet.card) ≤ (4 * (n + 1)) * (5 * unbalSet.card) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hpos
  change 9 * balSet.card ≤ 5 * bipSet.card
  omega
