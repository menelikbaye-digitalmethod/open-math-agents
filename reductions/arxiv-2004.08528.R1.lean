import OMAStatements.S_arxiv_2004_08528

/-!
# Diwan's conjecture on subdivisions of planar maximal 3-degenerate graphs: low-degree base cases

For `d ≤ 3`, every vertex of the complete graph `K_{d+1}` has degree `d ≤ 3`, so `K_{d+1}` is
itself `3`-degenerate; by maximality, the only maximal `3`-degenerate graph on `Fin (d + 1)` is
`K_{d+1} = ⊤`.

* `d = 1` (`H = K_2`): any nonempty finite graph with minimum degree at least `1` has an edge.
* `d = 2` (`H = K_3`): a maximum-length simple chain `L` in a graph of minimum degree at least `2`
  has all neighbors of its head inside `L`, producing a cycle of length at least `3` and hence a
  subdivision of `K_3`.
* `d = 3` (`H = K_4`): reduced to `H1`, Dirac's 1952 theorem that every finite nonempty graph with
  minimum degree at least `3` contains a subdivision of `K_4`.
* `d ≥ 4`: the remaining core `H2` of Diwan's conjecture.
-/

namespace OMA.R_arxiv_2004_08528_R1

open SimpleGraph
open OMA.S_arxiv_2004_08528

private lemma top_isThreeDegenerate {d : ℕ} (hd : d ≤ 3) :
    IsThreeDegenerate (⊤ : SimpleGraph (Fin (d + 1))) := by
  intro S hS
  obtain ⟨v, hv⟩ := hS
  refine ⟨v, hv, ?_⟩
  have hsub : {u : Fin (d + 1) | u ∈ S ∧ (⊤ : SimpleGraph (Fin (d + 1))).Adj v u} ⊆
      ((Finset.univ.erase v : Finset (Fin (d + 1))) : Set (Fin (d + 1))) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact hu.2.symm
  have hle : {u : Fin (d + 1) | u ∈ S ∧ (⊤ : SimpleGraph (Fin (d + 1))).Adj v u}.ncard ≤
      ((Finset.univ.erase v : Finset (Fin (d + 1))) : Set (Fin (d + 1))).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma eq_top_of_max_threeDeg {d : ℕ} (hd : d ≤ 3) (H : SimpleGraph (Fin (d + 1)))
    (hmax : ∀ H' : SimpleGraph (Fin (d + 1)), H ≤ H' → IsThreeDegenerate H' → H' = H) :
    H = ⊤ :=
  (hmax ⊤ le_top (top_isThreeDegenerate hd)).symm

private lemma containsSubdivision_K2 {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, 1 ≤ (G.neighborSet v).ncard) :
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 2)) := by
  let u : V := Classical.arbitrary V
  have hne : (G.neighborSet u).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have := hdeg u
    omega
  obtain ⟨v, hv⟩ := hne
  have huv : G.Adj u v := hv
  have hne_uv : u ≠ v := huv.ne
  let branch : Fin 2 ↪ V :=
    ⟨fun i => if i.val = 0 then u else v, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let p01 : G.Walk (branch 0) (branch 1) :=
    Walk.cons (show G.Adj (branch 0) (branch 1) by simpa [branch] using huv) Walk.nil
  let path : ∀ a b : Fin 2, a < b → (⊤ : SimpleGraph (Fin 2)).Adj a b →
      G.Walk (branch a) (branch b) :=
    fun a b hlt _ =>
      match a, b with
      | ⟨0, _⟩, ⟨1, _⟩ => p01
      | ⟨0, _⟩, ⟨0, _⟩ => absurd hlt (by simp)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hlt (by simp)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hlt (by simp)
  refine ⟨branch, path, ?_, ?_, ?_⟩
  · intro a b hlt hadj
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hlt (by decide) | skip
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [branch, hne_uv])
  · intro a b hlt hadj i hi
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hlt (by decide) | skip
    fin_cases i <;> simp
  · intro a b c e hab hce hadj hcedge hne_pair x hx hxa hxb
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hab (by decide) | skip
    change x ∈ p01.support at hx
    simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> contradiction

private lemma chain_walk_rev {V : Type} {G : SimpleGraph V} (L : List V)
    (hchain : L.IsChain G.Adj) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      ∃ p : G.Walk L[j] L[i],
        ∀ x ∈ p.support, ∃ t : ℕ, ∃ ht : t < L.length, i ≤ t ∧ t ≤ j ∧ x = L[t] := by
  intro i j hi hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero =>
    refine ⟨Walk.nil, ?_⟩
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨i, hi, le_rfl, le_rfl, hx⟩
  | succ k ih =>
    have hjk : i + k < L.length := by omega
    obtain ⟨p, hp⟩ := ih hjk (by omega)
    have hadj : G.Adj L[i + k] L[i + k + 1] :=
      List.isChain_iff_getElem.mp hchain (i + k) (by omega)
    refine ⟨Walk.cons hadj.symm p, ?_⟩
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨i + k + 1, hj, by omega, le_rfl, rfl⟩
    · obtain ⟨t, ht, h1, h2, rfl⟩ := hp x hx
      exact ⟨t, ht, h1, by omega, rfl⟩

private lemma chain_path_rev {V : Type} {G : SimpleGraph V} (L : List V)
    (hchain : L.IsChain G.Adj)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    ∃ p : G.Walk L[j] L[i], p.IsPath ∧
      ∀ x ∈ p.support, ∃ t : ℕ, ∃ ht : t < L.length, i ≤ t ∧ t ≤ j ∧ x = L[t] := by
  obtain ⟨p, hp⟩ := chain_walk_rev L hchain hi hj hij
  classical
  refine ⟨p.toPath, p.toPath.2, ?_⟩
  intro x hx
  exact hp x (Walk.support_toPath_subset_support p hx)

private lemma exists_cycle_three_chain {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ∃ (L : List V) (k : ℕ) (h0 : 0 < L.length) (hk : k < L.length),
      L.Nodup ∧ L.IsChain G.Adj ∧ 2 ≤ k ∧ G.Adj L[0] L[k] := by
  classical
  let P : ℕ → Prop := fun m => ∃ L : List V, L.length = m ∧ L.Nodup ∧ L.IsChain G.Adj
  have h1 : P 1 := ⟨[Classical.arbitrary V], rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  let m := Nat.findGreatest P (Fintype.card V)
  have hm_ge : 1 ≤ m := Nat.le_findGreatest (by exact Fintype.card_pos) h1
  have hm_P : P m := Nat.findGreatest_spec (show 1 ≤ Fintype.card V from Fintype.card_pos) h1
  obtain ⟨L, hlen, hnodup, hchain⟩ := hm_P
  have h0 : 0 < L.length := by omega
  let u : V := L[0]
  have hmem_of_adj : ∀ w : V, G.Adj u w → w ∈ L := by
    intro w haw
    by_contra hnot
    have hnodup' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hnot, hnodup⟩
    have hchain' : (w :: L).IsChain G.Adj := by
      cases hL : L with
      | nil => simp [hL] at h0
      | cons a tl =>
        have hua : u = a := by simp [u, hL]
        rw [List.isChain_cons_cons]
        exact ⟨hua ▸ haw.symm, hL ▸ hchain⟩
    have hle_card : (w :: L).length ≤ Fintype.card V := List.Nodup.length_le_card hnodup'
    have hm1 : m + 1 ≤ m :=
      Nat.le_findGreatest (by simp [hlen] at hle_card; omega)
        ⟨w :: L, by simp [hlen], hnodup', hchain'⟩
    omega
  have hcard : 2 ≤ (G.neighborSet u).ncard := hdeg u
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ : ∃ w₁ ∈ G.neighborSet u, ∃ w₂ ∈ G.neighborSet u, w₁ ≠ w₂ := by
    have hne1 : (G.neighborSet u).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨w₁, hw₁⟩ := hne1
    have hne2 : (G.neighborSet u \ {w₁}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hdiff : (G.neighborSet u \ {w₁}).ncard = (G.neighborSet u).ncard - 1 := by
        have := Set.ncard_insert_of_notMem (a := w₁) (s := G.neighborSet u \ {w₁}) (by simp)
          (Set.toFinite _)
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hw₁] at this
        omega
      omega
    obtain ⟨w₂, hw₂⟩ := hne2
    exact ⟨w₁, hw₁, w₂, hw₂.1, Ne.symm hw₂.2⟩
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp (hmem_of_adj w₁ hw₁)
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp (hmem_of_adj w₂ hw₂)
  have hi₁0 : i₁ ≠ 0 := by
    intro h0'; subst h0'
    have : G.Adj u u := by rw [← hget₁] at hw₁; exact hw₁
    exact G.loopless.irrefl u this
  have hi₂0 : i₂ ≠ 0 := by
    intro h0'; subst h0'
    have : G.Adj u u := by rw [← hget₂] at hw₂; exact hw₂
    exact G.loopless.irrefl u this
  have hi₁₂ : i₁ ≠ i₂ := by
    intro heq; subst heq; exact hne (hget₁.symm.trans hget₂)
  by_cases hcmp : i₁ ≤ i₂
  · refine ⟨L, i₂, h0, hi₂, hnodup, hchain, by omega, ?_⟩
    simpa [u, hget₂] using hw₂
  · refine ⟨L, i₁, h0, hi₁, hnodup, hchain, by omega, ?_⟩
    simpa [u, hget₁] using hw₁

private lemma containsSubdivision_K3 {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 3)) := by
  obtain ⟨L, k, h0, hklen, hnodup, hchain, hk2, hadj0k⟩ := exists_cycle_three_chain G hdeg
  have h1 : 1 < L.length := by omega
  have h2 : 2 < L.length := by omega
  have hadj01 : G.Adj L[0] L[1] := List.isChain_iff_getElem.mp hchain 0 (by omega)
  have hadj12 : G.Adj L[1] L[2] := List.isChain_iff_getElem.mp hchain 1 (by omega)
  obtain ⟨q, hq_path, hq_mem⟩ := chain_path_rev L hchain h2 hklen hk2
  let branch : Fin 3 ↪ V :=
    ⟨fun i => L[i.val]'(by omega), by
      intro a b hab
      have heq := (List.Nodup.getElem_inj_iff hnodup).mp hab
      exact Fin.ext heq⟩
  have h0_notin_q : L[0] ∉ q.support := by
    intro hmem
    obtain ⟨t, ht, ht2, _, heq⟩ := hq_mem _ hmem
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  have h1_notin_q : L[1] ∉ q.support := by
    intro hmem
    obtain ⟨t, ht, ht2, _, heq⟩ := hq_mem _ hmem
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  let p02 : G.Walk (branch 0) (branch 2) := Walk.cons hadj0k q
  have hp02_path : p02.IsPath := Walk.IsPath.cons hq_path h0_notin_q
  let p01 : G.Walk (branch 0) (branch 1) := Walk.cons hadj01 Walk.nil
  let p12 : G.Walk (branch 1) (branch 2) := Walk.cons hadj12 Walk.nil
  have hp01_path : p01.IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by
      simp only [Walk.support_nil, List.mem_singleton]
      exact hadj01.ne)
  have hp12_path : p12.IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by
      simp only [Walk.support_nil, List.mem_singleton]
      exact hadj12.ne)
  let path : ∀ a b : Fin 3, a < b → (⊤ : SimpleGraph (Fin 3)).Adj a b →
      G.Walk (branch a) (branch b) :=
    fun a b hlt _ =>
      match a, b with
      | ⟨0, _⟩, ⟨1, _⟩ => p01
      | ⟨0, _⟩, ⟨2, _⟩ => p02
      | ⟨1, _⟩, ⟨2, _⟩ => p12
      | ⟨0, _⟩, ⟨0, _⟩ => absurd hlt (by simp)
      | ⟨1, _⟩, ⟨0, _⟩ => absurd hlt (by simp)
      | ⟨1, _⟩, ⟨1, _⟩ => absurd hlt (by simp)
      | ⟨2, _⟩, ⟨0, _⟩ => absurd hlt (by simp)
      | ⟨2, _⟩, ⟨1, _⟩ => absurd hlt (by simp)
      | ⟨2, _⟩, ⟨2, _⟩ => absurd hlt (by simp)
  refine ⟨branch, path, ?_, ?_, ?_⟩
  · intro a b hlt hadj
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hlt (by decide) | skip
    · exact hp01_path
    · exact hp02_path
    · exact hp12_path
  · intro a b hlt hadj i hi
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hlt (by decide) | skip
    · change branch i ∈ p01.support at hi
      simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with h | h
      · exact Or.inl (branch.injective h)
      · exact Or.inr (branch.injective h)
    · change branch i ∈ p02.support at hi
      simp only [p02, Walk.support_cons, List.mem_cons] at hi
      rcases hi with h | h
      · exact Or.inl (branch.injective h)
      · fin_cases i
        · exact Or.inl rfl
        · exact absurd h h1_notin_q
        · exact Or.inr rfl
    · change branch i ∈ p12.support at hi
      simp only [p12, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with h | h
      · exact Or.inl (branch.injective h)
      · exact Or.inr (branch.injective h)
  · intro a b c e hab hce hadj hcedge hne_pair v hv hva hvb
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd hab (by decide) | skip
    · change v ∈ p01.support at hv
      simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    · change v ∈ p02.support at hv
      simp only [p02, Walk.support_cons, List.mem_cons] at hv
      have hvq : v ∈ q.support := hv.resolve_left hva
      obtain ⟨t, ht, ht2, _, rfl⟩ := hq_mem v hvq
      have ht3 : 3 ≤ t := by
        have hne2 : t ≠ 2 := by
          intro h2'; subst h2'; exact hvb rfl
        omega
      fin_cases c <;> fin_cases e
      all_goals first | exact absurd hce (by decide) | skip
      · change L[t] ∉ p01.support
        simp only [p01, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro (heq | heq)
        · have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
        · have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
      · exfalso
        simp at hne_pair
      · change L[t] ∉ p12.support
        simp only [p12, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false]
        rintro (heq | heq)
        · have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
        · have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
    · change v ∈ p12.support at hv
      simp only [p12, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction

/-- Dirac's 1952 theorem (`d = 3`): every finite nonempty graph with minimum degree at least `3`
contains a subdivision of `K_4`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, 3 ≤ (G.neighborSet v).ncard) →
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 4))

/-- Diwan's conjecture for `d ≥ 4`: the remaining core after settling `d = 1, 2` and isolating
Dirac's `K_4`-subdivision theorem at `d = 3`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ H : SimpleGraph (Fin (d + 1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ H' : SimpleGraph (Fin (d + 1)), H ≤ H' → IsThreeDegenerate H' → H' = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (∀ v : V, d ≤ (G.neighborSet v).ncard) → ContainsSubdivision G H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_08528.main := by
  intro h1 h2 d hd H hplan hdeg3 hmax V _ _ G hmindeg
  by_cases hd4 : 4 ≤ d
  · exact h2 d hd4 H hplan hdeg3 hmax V G hmindeg
  · have hd3 : d ≤ 3 := by omega
    have hH : H = ⊤ := eq_top_of_max_threeDeg hd3 H hmax
    subst hH
    interval_cases d
    · exact containsSubdivision_K2 G hmindeg
    · exact containsSubdivision_K3 G hmindeg
    · exact h1 V G hmindeg

end OMA.R_arxiv_2004_08528_R1
