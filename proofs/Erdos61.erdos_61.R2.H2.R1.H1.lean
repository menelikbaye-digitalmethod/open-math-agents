import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1

-- Step Erdos61.erdos_61.R2.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Erdos61.erdos_61.R2.H2.R1.H1`

Proves the three components of the small-graph and complement-density reduction for Erdős–Hajnal:
1. **Complement symmetry & edge-density dichotomy**: `(Gᶜ).comap g = (G.comap g)ᶜ`, together with
   `Gᶜ.indepNum = G.cliqueNum` and `Gᶜ.cliqueNum = G.indepNum`, yields exact complement invariance;
   partitioning the `m * (m - 1)` off-diagonal pairs of `Fin m × Fin m` into `H`-edges and
   `Hᶜ`-edges gives the half-density dichotomy.
2. **Greedy closed-neighborhood independent set bound**: if every closed neighborhood
   `insert v (univ.filter (G.Adj v))` has cardinality at most `B`, strong induction on subsets
   yields an independent set `I` with `n ≤ I.card * B ≤ G.indepNum * B`.
3. **All `m ≤ 3` cases**:
   - `m = 0, 1`: every graph on `n ≥ 1` contains `H` as an induced subgraph.
   - `m = 2`: `K_2`-free graphs have `α(G) = n`, and `E_2`-free graphs follow by complementation.
   - `m = 3`: `K_3`-free graphs (`n ≥ 4`) have `2 ≤ α(G)` and `B = α(G) + 1`, giving
     `n ≤ α(G) * (α(G) + 1) ≤ α(G) ^ 3`; `P_3`-free graphs have clique closed neighborhoods
     (`B = ω(G)`), giving `n ≤ α(G) * ω(G) ≤ max(α, ω) ^ 2 ≤ max(α, ω) ^ 3`; the remaining 4
     graphs (`E_3` and the 3 copies of `K_2 + K_1`) follow immediately by complement symmetry.
-/

namespace OMA.ErdosHajnalSmallComplH1

open Filter SimpleGraph
open scoped Classical

private lemma comap_compl_eq {m n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin m ↪ Fin n) :
    Gᶜ.comap g = (G.comap g)ᶜ := by
  ext x y
  simp only [SimpleGraph.comap_adj, SimpleGraph.compl_adj, g.injective.ne_iff]

private lemma compl_symmetry (m : ℕ) (H : SimpleGraph (Fin m))
    (h : ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, Hᶜ = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  obtain ⟨k, hk, hev⟩ := h
  refine ⟨k, hk, ?_⟩
  filter_upwards [hev] with n hn G hG
  have hGc : ¬∃ g : Fin m ↪ Fin n, Hᶜ = Gᶜ.comap g := by
    rintro ⟨g, hg⟩
    apply hG
    refine ⟨g, ?_⟩
    rw [comap_compl_eq] at hg
    have hcc := congrArg compl hg
    simpa only [compl_compl] using hcc
  rcases hn Gᶜ hGc with h1 | h2
  · rw [SimpleGraph.indepNum_compl] at h1
    exact Or.inr h1
  · rw [SimpleGraph.cliqueNum_compl] at h2
    exact Or.inl h2

private lemma greedy_indep_subset {n B : ℕ} (G : SimpleGraph (Fin n))
    (hB : ∀ v : Fin n, (insert v (Finset.univ.filter fun u => G.Adj v u)).card ≤ B) :
    ∀ S : Finset (Fin n), ∃ I : Finset (Fin n),
      I ⊆ S ∧ G.IsIndepSet (I : Set (Fin n)) ∧ S.card ≤ I.card * B := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ c ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hvS⟩
    · exact ⟨∅, Finset.empty_subset _, fun _ h => absurd h (by simp), by simp [← hcard]⟩
    · let S' := S.filter fun u => u ≠ v ∧ ¬ G.Adj v u
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hv_not : v ∉ S' := by
        simp only [S', Finset.mem_filter, not_and]
        intro _ hne
        exact absurd rfl hne
      have hS'_lt : S'.card < c := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq =>
          hv_not (heq ▸ hvS)⟩)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S'.card hS'_lt S' rfl
      have hv_notI' : v ∉ I' := fun h => hv_not (hI'sub h)
      refine ⟨insert v I', Finset.insert_subset hvS (hI'sub.trans hS'_sub), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hI'sub hy')).2.2
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
          · exact fun hadj => (Finset.mem_filter.mp (hI'sub hx')).2.2 hadj.symm
          · exact hI'ind (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') hxy
      · have hdiff_sub : S \ S' ⊆ insert v (Finset.univ.filter fun u => G.Adj v u) := by
          intro u hu
          obtain ⟨huS, huNot⟩ := Finset.mem_sdiff.mp hu
          simp only [S', Finset.mem_filter, not_and, not_not] at huNot
          by_cases huv : u = v
          · exact Finset.mem_insert.mpr (Or.inl huv)
          · exact Finset.mem_insert.mpr
              (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huNot huS huv⟩))
        have hdiff_le : (S \ S').card ≤ B := (Finset.card_le_card hdiff_sub).trans (hB v)
        have hpart : S.card = S'.card + (S \ S').card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hS'_sub]
        rw [Finset.card_insert_of_notMem hv_notI', Nat.add_mul, one_mul]
        omega

private lemma greedy_indep_bound {n B : ℕ} (G : SimpleGraph (Fin n))
    (hB : ∀ v : Fin n, (insert v (Finset.univ.filter fun u => G.Adj v u)).card ≤ B) :
    n ≤ G.indepNum * B := by
  obtain ⟨I, _, hIind, hIcard⟩ := greedy_indep_subset G hB Finset.univ
  have hI_le : I.card ≤ G.indepNum := hIind.card_le_indepNum
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcard_univ] at hIcard
  exact hIcard.trans (Nat.mul_le_mul_right B hI_le)

private lemma triangle_free_bound {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (htf : ∀ a b c : Fin n, G.Adj a b → G.Adj a c → ¬ G.Adj b c) :
    n ≤ G.indepNum ^ 3 := by
  have h2 : 2 ≤ G.indepNum := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have h01 : v0 ≠ v1 := by intro h; have h' := congrArg Fin.val h; dsimp only [v0, v1] at h'; omega
    have h02 : v0 ≠ v2 := by intro h; have h' := congrArg Fin.val h; dsimp only [v0, v2] at h'; omega
    have h12 : v1 ≠ v2 := by intro h; have h' := congrArg Fin.val h; dsimp only [v1, v2] at h'; omega
    have pair_ind : ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y → 2 ≤ G.indepNum := by
      intro x y hxy hna
      have hind : G.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
          · exact absurd rfl hab
          · rw [Finset.mem_singleton.mp hb']; exact hna
        · have hay := Finset.mem_singleton.mp ha'; subst hay
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
          · exact fun h => hna h.symm
          · have hby := Finset.mem_singleton.mp hb'; subst hby; exact absurd rfl hab
      have hcard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
      exact hcard ▸ hind.card_le_indepNum
    by_cases ha01 : G.Adj v0 v1
    · by_cases ha02 : G.Adj v0 v2
      · exact pair_ind v1 v2 h12 (htf v0 v1 v2 ha01 ha02)
      · exact pair_ind v0 v2 h02 ha02
    · exact pair_ind v0 v1 h01 ha01
  have hB : ∀ v : Fin n, (insert v (Finset.univ.filter fun u => G.Adj v u)).card ≤ G.indepNum + 1 := by
    intro v
    have hNind : G.IsIndepSet ((Finset.univ.filter fun u => G.Adj v u : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy _
      exact htf v x y (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hNle : (Finset.univ.filter fun u => G.Adj v u).card ≤ G.indepNum := hNind.card_le_indepNum
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hNle 1)
  have hlin : n ≤ G.indepNum * (G.indepNum + 1) := greedy_indep_bound G hB
  have hsq : G.indepNum + 1 ≤ G.indepNum ^ 2 := by
    rw [sq]
    have : 2 * G.indepNum ≤ G.indepNum * G.indepNum := Nat.mul_le_mul_right G.indepNum h2
    omega
  calc n ≤ G.indepNum * (G.indepNum + 1) := hlin
    _ ≤ G.indepNum * G.indepNum ^ 2 := Nat.mul_le_mul_left G.indepNum hsq
    _ = G.indepNum ^ 3 := by ring

private lemma p3_free_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hp3 : ∀ a b c : Fin n, a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c) :
    n ≤ G.indepNum ^ 3 ∨ n ≤ G.cliqueNum ^ 3 := by
  have hB : ∀ v : Fin n, (insert v (Finset.univ.filter fun u => G.Adj v u)).card ≤ G.cliqueNum := by
    intro v
    have hcl : G.IsClique ((insert v (Finset.univ.filter fun u => G.Adj v u) : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp hy').2
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact (Finset.mem_filter.mp hx').2.symm
        · exact hp3 x v y hxy (Finset.mem_filter.mp hx').2.symm (Finset.mem_filter.mp hy').2
    exact hcl.card_le_cliqueNum
  have hprod : n ≤ G.indepNum * G.cliqueNum := greedy_indep_bound G hB
  have sq_le_cube : ∀ x : ℕ, x ^ 2 ≤ x ^ 3 := by
    intro x
    rcases x with _ | x
    · simp
    · have : (x + 1) ^ 3 = (x + 1) ^ 2 * (x + 1) := by ring
      have hpos : 0 < (x + 1) ^ 2 := pow_pos (Nat.succ_pos x) 2
      have hmul : (x + 1) ^ 2 * 1 ≤ (x + 1) ^ 2 * (x + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le x))
      omega
  rcases le_total G.indepNum G.cliqueNum with hle | hle
  · right
    calc n ≤ G.indepNum * G.cliqueNum := hprod
      _ ≤ G.cliqueNum * G.cliqueNum := Nat.mul_le_mul_right _ hle
      _ = G.cliqueNum ^ 2 := (sq _).symm
      _ ≤ G.cliqueNum ^ 3 := sq_le_cube _
  · left
    calc n ≤ G.indepNum * G.cliqueNum := hprod
      _ ≤ G.indepNum * G.indepNum := Nat.mul_le_mul_left _ hle
      _ = G.indepNum ^ 2 := (sq _).symm
      _ ≤ G.indepNum ^ 3 := sq_le_cube _

private def mk_fin3_emb {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc⟩

private lemma mk_fin3_emb_0 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk_fin3_emb hab hac hbc 0 = a := rfl

private lemma mk_fin3_emb_1 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk_fin3_emb hab hac hbc 1 = b := rfl

private lemma mk_fin3_emb_2 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk_fin3_emb hab hac hbc 2 = c := rfl

private lemma fin3_k3_or_p3 (H : SimpleGraph (Fin 3))
    (hge2 : (H.Adj 0 1 ∧ H.Adj 0 2 ∧ H.Adj 1 2) ∨
      (H.Adj 0 1 ∧ H.Adj 0 2 ∧ ¬ H.Adj 1 2) ∨
      (H.Adj 0 1 ∧ ¬ H.Adj 0 2 ∧ H.Adj 1 2) ∨
      (¬ H.Adj 0 1 ∧ H.Adj 0 2 ∧ H.Adj 1 2)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin 3 ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  refine ⟨3, by decide, Filter.eventually_atTop.mpr ⟨4, fun n hn G hG => ?_⟩⟩
  rcases hge2 with ⟨h01, h02, h12⟩ | ⟨h01, h02, h12⟩ | ⟨h01, h02, h12⟩ | ⟨h01, h02, h12⟩
  · left
    apply triangle_free_bound hn G
    intro a b c hab hac hbc
    apply hG
    refine ⟨mk_fin3_emb (G.ne_of_adj hab) (G.ne_of_adj hac) (G.ne_of_adj hbc), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.comap_adj, mk_fin3_emb_0, mk_fin3_emb_1, mk_fin3_emb_2, h01, h02, h12,
        h01.symm, h02.symm, h12.symm, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · apply p3_free_bound G
    intro a b c hac hab hbc
    by_contra hnac
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hn21 : ¬ H.Adj 2 1 := fun h => h12 h.symm
    apply hG
    refine ⟨mk_fin3_emb (G.ne_of_adj hab).symm (G.ne_of_adj hbc) hac, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.comap_adj, mk_fin3_emb_0, mk_fin3_emb_1, mk_fin3_emb_2, h01, h02, h12,
        h01.symm, h02.symm, hab, hbc, hab.symm, hbc.symm, hnac, hnca, hn21]
  · apply p3_free_bound G
    intro a b c hac hab hbc
    by_contra hnac
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hn20 : ¬ H.Adj 2 0 := fun h => h02 h.symm
    apply hG
    refine ⟨mk_fin3_emb (G.ne_of_adj hab) hac (G.ne_of_adj hbc), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.comap_adj, mk_fin3_emb_0, mk_fin3_emb_1, mk_fin3_emb_2, h01, h02, h12,
        h01.symm, h12.symm, hab, hbc, hab.symm, hbc.symm, hnac, hnca, hn20]
  · apply p3_free_bound G
    intro a b c hac hab hbc
    by_contra hnac
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hn10 : ¬ H.Adj 1 0 := fun h => h01 h.symm
    apply hG
    refine ⟨mk_fin3_emb hac (G.ne_of_adj hab) (G.ne_of_adj hbc).symm, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.comap_adj, mk_fin3_emb_0, mk_fin3_emb_1, mk_fin3_emb_2, h01, h02, h12,
        h02.symm, h12.symm, hab, hbc, hab.symm, hbc.symm, hnac, hnca, hn10]

private lemma small_m_eh (m : ℕ) (hm : m ≤ 3) (H : SimpleGraph (Fin m)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  match m with
  | 0 =>
    refine ⟨1, by decide, Filter.eventually_atTop.mpr ⟨0, fun n _ G hG => ?_⟩⟩
    exfalso
    apply hG
    refine ⟨⟨Fin.elim0, fun x => x.elim0⟩, ?_⟩
    ext x
    exact x.elim0
  | 1 =>
    refine ⟨1, by decide, Filter.eventually_atTop.mpr ⟨1, fun n hn G hG => ?_⟩⟩
    exfalso
    apply hG
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun x y _ => Subsingleton.elim x y⟩, ?_⟩
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  | 2 =>
    have hK2 : ∀ H' : SimpleGraph (Fin 2), H'.Adj 0 1 →
        ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (¬∃ g : Fin 2 ↪ Fin n, H' = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
      intro H' h01
      refine ⟨1, by decide, Filter.eventually_atTop.mpr ⟨0, fun n _ G hG => ?_⟩⟩
      left
      rw [pow_one]
      have hno : ∀ u v : Fin n, ¬ G.Adj u v := by
        intro u v huv
        apply hG
        let g : Fin 2 ↪ Fin n := ⟨fun i => if i = 0 then u else v, by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          · exact absurd hij (G.ne_of_adj huv)
          · exact absurd hij.symm (G.ne_of_adj huv)⟩
        have hg0 : g 0 = u := rfl
        have hg1 : g 1 = v := rfl
        refine ⟨g, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SimpleGraph.comap_adj, hg0, hg1, h01, h01.symm, huv, huv.symm]
      have hind : G.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
        fun u _ v _ _ => hno u v
      simpa only [Finset.card_univ, Fintype.card_fin] using hind.card_le_indepNum
    by_cases h01 : H.Adj 0 1
    · exact hK2 H h01
    · apply compl_symmetry 2 H
      exact hK2 Hᶜ ⟨by decide, h01⟩
  | 3 =>
    by_cases h01 : H.Adj 0 1 <;> by_cases h02 : H.Adj 0 2 <;> by_cases h12 : H.Adj 1 2
    · exact fin3_k3_or_p3 H (Or.inl ⟨h01, h02, h12⟩)
    · exact fin3_k3_or_p3 H (Or.inr (Or.inl ⟨h01, h02, h12⟩))
    · exact fin3_k3_or_p3 H (Or.inr (Or.inr (Or.inl ⟨h01, h02, h12⟩)))
    · apply compl_symmetry 3 H
      exact fin3_k3_or_p3 Hᶜ (Or.inr (Or.inr (Or.inr ⟨fun h => h.2 h01, ⟨by decide, h02⟩, ⟨by decide, h12⟩⟩)))
    · exact fin3_k3_or_p3 H (Or.inr (Or.inr (Or.inr ⟨h01, h02, h12⟩)))
    · apply compl_symmetry 3 H
      exact fin3_k3_or_p3 Hᶜ (Or.inr (Or.inr (Or.inl ⟨⟨by decide, h01⟩, fun h => h.2 h02, ⟨by decide, h12⟩⟩)))
    · apply compl_symmetry 3 H
      exact fin3_k3_or_p3 Hᶜ (Or.inr (Or.inl ⟨⟨by decide, h01⟩, ⟨by decide, h02⟩, fun h => h.2 h12⟩))
    · apply compl_symmetry 3 H
      exact fin3_k3_or_p3 Hᶜ (Or.inl ⟨⟨by decide, h01⟩, ⟨by decide, h02⟩, ⟨by decide, h12⟩⟩)
  | _ + 4 => omega

private lemma edge_density_dichotomy (m : ℕ) (H : SimpleGraph (Fin m)) :
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) ∨
    2 * (Finset.univ.filter fun p : Fin m × Fin m => Hᶜ.Adj p.1 p.2).card ≤ m * (m - 1) := by
  let A := Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2
  let B := Finset.univ.filter fun p : Fin m × Fin m => Hᶜ.Adj p.1 p.2
  let D := (Finset.univ : Finset (Fin m)).offDiag
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact (Finset.mem_filter.mp hpB).2.2 (Finset.mem_filter.mp hpA).2
  have hunion : A ∪ B = D := by
    ext ⟨i, j⟩
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, SimpleGraph.compl_adj]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact H.ne_of_adj h
      · exact hne
    · intro hne
      by_cases h : H.Adj i j
      · exact Or.inl h
      · exact Or.inr ⟨hne, h⟩
  have hsum : A.card + B.card = m * (m - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin]
    cases m with
    | zero => rfl
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        have h1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
      simpa only [Nat.add_sub_cancel] using this
  change 2 * A.card ≤ m * (m - 1) ∨ 2 * B.card ≤ m * (m - 1)
  omega

end OMA.ErdosHajnalSmallComplH1

open OMA.ErdosHajnalSmallComplH1 in
theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2_H2_R1.H1 :=
  ⟨small_m_eh, compl_symmetry, edge_density_dichotomy⟩
