import OMAReductions.R_arxiv_1807_06436_R1

-- Credit: @devallibus

/-!
# Spectral-to-Combinatorial Reduction of `arxiv-1807.06436.R1.H2` (`n ≥ 8`)

We reduce the `n ≥ 8` regime (`OMA.R_arxiv_1807_06436_R1.H2`) of the Levene–Oblak–Šmigoc
Nordhaus–Gaddum conjecture (`arXiv:1807.06436`, Conjecture 1.2) into four clean, self-contained
components — three spectral theorems (`H1`, `H2`, `H3`) and one pure `SimpleGraph` extremal
combinatorics lemma (`H4`):

1. `H1` (Dense-Block Strong Spectral Property, `arXiv:2411.12917`): Every graph `G` on `m ≥ 3`
   vertices with at most `m - 3` non-edges admits an SSP matrix `A ∈ S(G)` with at most `2`
   distinct eigenvalues (saving `m - 2` eigenvalues).
2. `H2` (SMP Block-Packing & Cycle Supergraph Bridge, `arXiv:1511.06705` Theorems 34, 36, 48):
   Disjoint SSP blocks and cycles `C_{k+3}` (saving `⌊(k+3)/2⌋` eigenvalues via the flipped-cycle
   SMP matrix) superadditively bound `q(G)` on any `n`-vertex supergraph: `q G + ∑ w_i ≤ n`.
3. `H3` (High-`q` Nordhaus–Gaddum Theorem, `arXiv:1807.06436` Theorem 6.3): Every graph `G` on
   `n ≥ 8` vertices with `q(G) ≥ n - 1` satisfies `q(G) + q(Gᶜ) ≤ n + 2`.
4. `H4` (Pure Extremal Graph Theory — Theorem `(*)`): Every graph `G` on `n ≥ 8` vertices whose
   block-saving invariant satisfies `σ(G) ≥ 2` and `σ(Gᶜ) ≥ 2` satisfies `σ(G) + σ(Gᶜ) ≥ n - 2`.

In this reduction file we prove the induced-subgraph SSP transport from `H1` + `H2` AND prove
unconditionally in Lean the **Universal Low-Saving Combinatorial Theorem**: for every graph `G` on
`n ≥ 8` vertices with `σ(G) ≤ 1`, there exist two distinct vertices `u ≠ v` whose deletion leaves
at most `n - 5` edges of `G`, yielding a single dense block of `Gᶜ` of size `n - 2` and saving
`n - 4` eigenvalues (`q(Gᶜ) ≤ 4`), which combines with `H3` to resolve the entire
`min(σ(G), σ(Gᶜ)) ≤ 1` regime and reduce `R1.H2` to `H1`–`H4`.
-/

namespace OMA.R_arxiv_1807_06436_R1_H2_R1

open OMA.S_arxiv_1807_06436 SimpleGraph Polynomial Matrix

def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), 3 ≤ m →
    (∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ m ∧
      ∀ u v : Fin m, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) →
    ∃ A ∈ S G, A.charpoly.roots.toFinset.card ≤ 2 ∧
      ∀ X : Matrix (Fin m) (Fin m) ℝ, X.IsSymm → (∀ i, X i i = 0) →
        (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n →
    ∀ L : List (Finset (Fin n) × ℕ),
      L.Pairwise (fun a b => Disjoint a.1 b.1) →
      (∀ p ∈ L,
        (∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ),
          3 ≤ m ∧ Finset.univ.map f = p.1 ∧ p.2 + A.charpoly.roots.toFinset.card ≤ m ∧
          (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧
          (∀ X : Matrix (Fin m) (Fin m) ℝ, X.IsSymm → (∀ i, X i i = 0) →
            (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0)) ∨
        (∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) →
      q G + (L.map Prod.snd).sum ≤ n

def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n →
    n ≤ q G + 1 → q G + q Gᶜ ≤ n + 2

def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 8 ≤ n →
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
    HasSaving G 2 → HasSaving Gᶜ 2 →
    ∃ s t : ℕ, HasSaving G s ∧ HasSaving Gᶜ t ∧ n ≤ s + t + 2

/- ============================================================================
   SECTION 1: Induced Dense-Block Transport & `q G + s ≤ n` Bridge
   ============================================================================ -/

lemma dense_elem_to_ssp (h1 : H1) {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (w : ℕ) (hB : 3 ≤ B.card) (hw : w + 2 = B.card)
    (hF : ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) :
    ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Matrix (Fin m) (Fin m) ℝ),
      3 ≤ m ∧ Finset.univ.map f = B ∧ w + A.charpoly.roots.toFinset.card ≤ m ∧
      (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧
      (∀ X : Matrix (Fin m) (Fin m) ℝ, X.IsSymm → (∀ i, X i i = 0) →
        (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0) := by
  classical
  obtain ⟨F, hFcard, hFcov⟩ := hF
  set m := B.card
  set e : Fin m ≃ {x : Fin n // x ∈ B} := B.equivFin.symm
  let f : Fin m ↪ Fin n := ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij)⟩
  have hf_map : Finset.univ.map f = B := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      change (e (e.symm ⟨x, hx⟩)).1 = x
      rw [Equiv.apply_symm_apply]
  let K : SimpleGraph (Fin m) := G.comap f
  let F' : Finset (Sym2 (Fin m)) := Finset.univ.filter (fun z => z.map f ∈ F)
  have hF'_le : F'.card ≤ F.card := by
    have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
    calc F'.card = (F'.image (Sym2.map f)).card := (Finset.card_image_of_injective F' hinj).symm
      _ ≤ F.card := Finset.card_le_card (by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2)
  have hK_dense : ∃ F₀ : Finset (Sym2 (Fin m)), F₀.card + 3 ≤ m ∧
      ∀ u v : Fin m, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F₀ := by
    refine ⟨F', by omega, fun u v huv hn => ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hn' : ¬ G.Adj (f u) (f v) := hn
    simpa using hFcov (f u) (e u).2 (f v) (e v).2 (f.injective.ne huv) hn'
  obtain ⟨A, hAK, hAcard, hAssp⟩ := h1 m K hB hK_dense
  exact ⟨m, f, K, A, hB, hf_map, by omega, fun _ _ h => h, hAK, hAssp⟩

lemma q_add_saving_le_card (h1 : H1) (h2 : H2) {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    (s : ℕ)
    (hs : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) :
    q G + s ≤ n := by
  obtain ⟨L, hdisj, hall, hsum⟩ := hs
  have h2' := h2 n G hn L hdisj fun p hp => by
    rcases hall p hp with ⟨hB, hw, hF⟩ | hcyc
    · exact Or.inl (dense_elem_to_ssp h1 G p.1 p.2 hB hw hF)
    · exact Or.inr hcyc
  omega

/- ============================================================================
   SECTION 2: Finset Edge Counting & Cycle-Free Forest Lemmas
   ============================================================================ -/

lemma edge_erase_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ S) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card =
      (((S.erase v) ×ˢ (S.erase v)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card +
      (S.filter (G.Adj v)).card := by
  set E := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  set E' := ((S.erase v) ×ˢ (S.erase v)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  set N := S.filter (G.Adj v)
  let Ev := E.filter (fun p => p.1 = v ∨ p.2 = v)
  have hpart : E = E' ∪ Ev := by
    ext ⟨a, b⟩
    simp only [E, E', Ev, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, hadj⟩
      by_cases hav : a = v
      · exact Or.inr ⟨⟨⟨ha, hb⟩, hab, hadj⟩, Or.inl hav⟩
      · by_cases hbv : b = v
        · exact Or.inr ⟨⟨⟨ha, hb⟩, hab, hadj⟩, Or.inr hbv⟩
        · exact Or.inl ⟨⟨⟨hav, ha⟩, ⟨hbv, hb⟩⟩, hab, hadj⟩
    · rintro (⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab, hadj⟩ | ⟨hE, _⟩)
      · exact ⟨⟨ha, hb⟩, hab, hadj⟩
      · exact hE
  have hdisj : Disjoint E' Ev := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [E', Ev, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1 h2
    rcases h2.2 with rfl | rfl
    · exact h1.1.1.1 rfl
    · exact h1.1.2.1 rfl
  have hbij : Ev.card = N.card := by
    symm
    refine Finset.card_bij (fun w _ => if v < w then (v, w) else (w, v))
      (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun ⟨a, b⟩ hp => ?_)
    · simp only [N, Finset.mem_filter] at hw
      have hvw : v ≠ w := G.ne_of_adj hw.2
      rcases lt_trichotomy v w with hlt | rfl | hgt
      · simp [Ev, E, hlt, hv, hw.1, hw.2]
      · exact absurd rfl hvw
      · have hn : ¬ v < w := not_lt.mpr (le_of_lt hgt)
        simp [Ev, E, hn, hgt, hv, hw.1, hw.2.symm]
    · simp only [N, Finset.mem_filter] at hw₁ hw₂
      split_ifs at heq with h1 h2 h2
      · exact (Prod.mk.inj heq).2
      · exfalso; exact G.ne_of_adj hw₂.2 (Prod.mk.inj heq).1
      · exfalso; exact G.ne_of_adj hw₁.2 (Prod.mk.inj heq).1.symm
      · exact (Prod.mk.inj heq).1
    · simp only [Ev, E, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp.2 with rfl | rfl
      · refine ⟨b, Finset.mem_filter.mpr ⟨hp.1.1.2, hp.1.2.2⟩, ?_⟩
        simp [hp.1.2.1]
      · refine ⟨a, Finset.mem_filter.mpr ⟨hp.1.1.1, hp.1.2.2.symm⟩, ?_⟩
        have hn : ¬ b < a := not_lt.mpr (le_of_lt hp.1.2.1)
        simp [hn]
  rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]

lemma sum_deg_eq_two_mul_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card =
      2 * ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    have herase : (insert v T).erase v = T := Finset.erase_insert hv
    have hmem : v ∈ insert v T := Finset.mem_insert_self v T
    have he := edge_erase_eq G (insert v T) hmem
    rw [herase] at he
    rw [Finset.sum_insert hv]
    have hv_deg : ((insert v T).filter (G.Adj v)).card = (T.filter (G.Adj v)).card := by
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hadj⟩
        · exact absurd rfl (G.ne_of_adj hadj)
        · exact ⟨hx, hadj⟩
      · rintro ⟨hx, hadj⟩
        exact ⟨Or.inr hx, hadj⟩
    have hT_sum : ∑ u ∈ T, ((insert v T).filter (G.Adj u)).card =
        ∑ u ∈ T, (T.filter (G.Adj u)).card + (T.filter (G.Adj v)).card := by
      have hpoint : ∀ u ∈ T, ((insert v T).filter (G.Adj u)).card =
          (T.filter (G.Adj u)).card + if G.Adj v u then 1 else 0 := by
        intro u _
        rw [Finset.filter_insert]
        by_cases huv : G.Adj u v
        · have hvu : G.Adj v u := huv.symm
          simp [huv, hvu, Finset.card_insert_of_notMem (show v ∉ T.filter (G.Adj u) by simp [hv])]
        · have hvu : ¬ G.Adj v u := fun h => huv h.symm
          simp [huv, hvu]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_boole]
      rfl
    rw [hv_deg] at he
    rw [hv_deg, hT_sum, ih, he]
    ring

lemma exists_deg_le_one_of_no_cycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hne : S.Nonempty)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1 := by
  by_contra hall
  push Not at hall
  have hex_path : ∀ ℓ : ℕ, ∃ p : Fin (ℓ + 1) ↪ Fin n,
      (∀ i, p i ∈ S) ∧ ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      obtain ⟨v₀, hv₀⟩ := hne
      exact ⟨⟨fun _ => v₀, fun i j _ => Fin.ext (by omega)⟩, fun _ => hv₀, fun i => Fin.elim0 i⟩
    | succ ℓ ih =>
      obtain ⟨p, hpS, hpAdj⟩ := ih
      let z := p (Fin.last ℓ)
      have hzS : z ∈ S := hpS (Fin.last ℓ)
      have hdeg : 2 ≤ (S.filter (G.Adj z)).card := hall z hzS
      rcases ℓ with _ | ℓ'
      · obtain ⟨w, hw_mem⟩ : (S.filter (G.Adj z)).Nonempty := Finset.card_pos.mp (by omega)
        rw [Finset.mem_filter] at hw_mem
        have hzw : z ≠ w := G.ne_of_adj hw_mem.2
        let q : Fin 2 ↪ Fin n :=
          ⟨fun i => if i.1 = 0 then z else w, by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all⟩
        refine ⟨q, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [q, hzS, hw_mem.1]
        · intro i; fin_cases i; simpa [q] using hw_mem.2
      · let prev := p ⟨ℓ', Nat.lt_succ_of_lt (Nat.lt_succ_self ℓ')⟩
        have hcard_er : 1 ≤ ((S.filter (G.Adj z)).erase prev).card := by
          by_cases hp : prev ∈ S.filter (G.Adj z)
          · rw [Finset.card_erase_of_mem hp]; omega
          · rw [Finset.erase_eq_of_notMem hp]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
        rw [Finset.mem_erase, Finset.mem_filter] at hw
        obtain ⟨hw_ne_prev, hwS, hzw_adj⟩ := hw
        by_cases hmem_p : ∃ j : Fin (ℓ' + 2), p j = w
        · exfalso
          obtain ⟨j, rfl⟩ := hmem_p
          have hj_ne_last : j ≠ Fin.last (ℓ' + 1) := by
            intro hj
            rw [hj] at hzw_adj
            exact G.ne_of_adj hzw_adj rfl
          have hj_ne_prev : j.1 ≠ ℓ' := by
            intro hj
            apply hw_ne_prev
            congr 1
            exact Fin.ext hj
          have hj_lt : j.1 + 2 ≤ ℓ' + 1 := by
            have := j.2
            have : j.1 ≠ ℓ' + 1 := fun h => hj_ne_last (Fin.ext h)
            omega
          set k := (ℓ' + 1) - j.1 - 2
          have hk_eq : k + 3 = ℓ' + 2 - j.1 := by omega
          let cyc : Fin (k + 3) ↪ Fin n :=
            ⟨fun i => p ⟨j.1 + i.1, by have := i.2; omega⟩, by
              intro i₁ i₂ heq
              have hidx := Fin.mk.inj (p.injective heq)
              exact Fin.ext (by omega)⟩
          refine hacyc k cyc (fun _ => hpS _) (fun i => ?_)
          by_cases hi_end : i.1 + 1 < k + 3
          · have hmod : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt hi_end
            let idx : Fin (ℓ' + 1) := ⟨j.1 + i.1, by omega⟩
            have hadj := hpAdj idx
            have h1 : cyc i = p idx.castSucc := rfl
            have h2 : cyc ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p idx.succ :=
              congrArg p (Fin.ext (by change j.1 + ((i.1 + 1) % (k + 3)) = (j.1 + i.1) + 1; omega))
            rw [h1, h2]
            exact hadj
          · have hi_eq : i.1 + 1 = k + 3 := by have := i.2; omega
            have hmod : (i.1 + 1) % (k + 3) = 0 := by rw [hi_eq, Nat.mod_self]
            have hlast : cyc i = z :=
              congrArg p (Fin.ext (by change j.1 + i.1 = ℓ' + 1; omega))
            have hnext : cyc ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p j :=
              congrArg p (Fin.ext (by change j.1 + ((i.1 + 1) % (k + 3)) = j.1; omega))
            rw [hlast, hnext]
            exact hzw_adj
        · push Not at hmem_p
          let q : Fin (ℓ' + 3) ↪ Fin n :=
            ⟨fun i => if hi : i.1 < ℓ' + 2 then p ⟨i.1, hi⟩ else w, by
              intro i₁ i₂ heq
              dsimp at heq
              split_ifs at heq with h1 h2 h2
              · have := Fin.mk.inj (p.injective heq)
                exact Fin.ext this
              · exact absurd heq (hmem_p _)
              · exact absurd heq.symm (hmem_p _)
              · have hi₁ := i₁.2; have hi₂ := i₂.2
                exact Fin.ext (by omega)⟩
          refine ⟨q, ?_, ?_⟩
          · intro i
            change (if hi : i.1 < ℓ' + 2 then p ⟨i.1, hi⟩ else w) ∈ S
            split_ifs with hi
            · exact hpS _
            · exact hwS
          · intro i
            by_cases hi : i.1 < ℓ' + 1
            · have hi1 : i.1 < ℓ' + 2 := by omega
              have hi2 : i.1 + 1 < ℓ' + 2 := by omega
              have hq1 : q i.castSucc = p ⟨i.1, hi1⟩ := dif_pos hi1
              have hq2 : q i.succ = p ⟨i.1 + 1, hi2⟩ := dif_pos hi2
              rw [hq1, hq2]
              exact hpAdj ⟨i.1, hi⟩
            · have hieq : i.1 = ℓ' + 1 := by have := i.2; omega
              have hi1 : i.1 < ℓ' + 2 := by omega
              have hi2 : ¬ (i.1 + 1 < ℓ' + 2) := by omega
              have hq1 : q i.castSucc = z :=
                (dif_pos hi1).trans (congrArg p (Fin.ext hieq))
              have hq2 : q i.succ = w := dif_neg hi2
              rw [hq1, hq2]
              exact hzw_adj
  obtain ⟨p, _, _⟩ := hex_path n
  have hcard := Fintype.card_le_of_injective p p.injective
  simp at hcard

lemma edges_le_pred_of_no_cycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hne : S.Nonempty)
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ S.card - 1 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    obtain ⟨v, hvS, hdeg⟩ := exists_deg_le_one_of_no_cycle G S hne hacyc
    have hm_pos : 1 ≤ m := hcard ▸ Finset.Nonempty.card_pos hne
    by_cases hm1 : m = 1
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard.trans hm1)
      subst hx
      simp [hm1]
    · have hcard' : (S.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hvS, hcard]
      have hne' : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
      have hacyc' : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
          (∀ i, f i ∈ S.erase v) →
          ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :=
        fun k f hf => hacyc k f (fun i => Finset.mem_of_mem_erase (hf i))
      have hih := ih (m - 1) (by omega) (S.erase v) hne' hacyc' hcard'
      have he := edge_erase_eq G S hvS
      omega

lemma exists_path_of_edges_eq_pred {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n))
    (hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ S) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)))
    (hedges : ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card = S.card - 1)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ (ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin n),
      1 ≤ ℓ ∧ (∀ i, p i ∈ S) ∧ p ⟨0, Nat.succ_pos _⟩ = x ∧ p (Fin.last ℓ) = y ∧
      ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  let Reach (z : Fin n) : Prop :=
    ∃ (ℓ : ℕ) (p : Fin (ℓ + 1) ↪ Fin n),
      (∀ i, p i ∈ S) ∧ p ⟨0, Nat.succ_pos _⟩ = x ∧ p (Fin.last ℓ) = z ∧
      ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ)
  set R := S.filter Reach
  have hxR : x ∈ R := by
    rw [Finset.mem_filter]
    refine ⟨hx, 0, ⟨fun _ => x, fun i j _ => Fin.ext (by omega)⟩, fun _ => hx, rfl, rfl,
      fun i => Fin.elim0 i⟩
  by_cases hyR : y ∈ R
  · obtain ⟨_, ℓ, p, hpS, hp0, hplast, hpAdj⟩ := Finset.mem_filter.mp hyR
    have hℓ : 1 ≤ ℓ := by
      by_contra h0
      have h0' : ℓ = 0 := by omega
      subst h0'
      exact hxy (hp0.symm.trans hplast)
    exact ⟨ℓ, p, hℓ, hpS, hp0, hplast, hpAdj⟩
  · exfalso
    set U := S \ R
    have hUne : U.Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyR⟩⟩
    have hRne : R.Nonempty := ⟨x, hxR⟩
    have hcross : ∀ u ∈ R, ∀ w ∈ U, ¬ G.Adj u w := by
      intro u huR w hwU huw
      obtain ⟨hwS, hwnR⟩ := Finset.mem_sdiff.mp hwU
      obtain ⟨_, ℓ, p, hpS, hp0, hplast, hpAdj⟩ := Finset.mem_filter.mp huR
      have hw_not_on_p : ∀ j : Fin (ℓ + 1), p j ≠ w := by
        intro j hj
        apply hwnR
        rw [Finset.mem_filter]
        let p_pre : Fin (j.1 + 1) ↪ Fin n :=
          ⟨fun i => p ⟨i.1, by have := i.2; have := j.2; omega⟩, fun i₁ i₂ heq =>
            Fin.ext (Fin.mk.inj (p.injective heq))⟩
        refine ⟨hwS, j.1, p_pre, fun _ => hpS _, ?_, ?_, ?_⟩
        · exact hp0
        · exact hj
        · intro i
          exact hpAdj ⟨i.1, by have := i.2; have := j.2; omega⟩
      let q : Fin (ℓ + 2) ↪ Fin n :=
        ⟨fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w, by
          intro i₁ i₂ heq
          dsimp at heq
          split_ifs at heq with h1 h2 h2
          · exact Fin.ext (Fin.mk.inj (p.injective heq))
          · exact absurd heq (hw_not_on_p _)
          · exact absurd heq.symm (hw_not_on_p _)
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
      apply hwnR
      rw [Finset.mem_filter]
      refine ⟨hwS, ℓ + 1, q, ?_, ?_, ?_, ?_⟩
      · intro i
        change (if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w) ∈ S
        split_ifs with hi
        · exact hpS _
        · exact hwS
      · exact hp0
      · exact dif_neg (Nat.lt_irrefl (ℓ + 1))
      · intro i
        by_cases hi : i.1 < ℓ
        · have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : i.1 + 1 < ℓ + 1 := by omega
          have hq1 : q i.castSucc = p ⟨i.1, hi1⟩ := dif_pos hi1
          have hq2 : q i.succ = p ⟨i.1 + 1, hi2⟩ := dif_pos hi2
          rw [hq1, hq2]
          exact hpAdj ⟨i.1, hi⟩
        · have hieq : i.1 = ℓ := by have := i.2; omega
          have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : ¬ (i.1 + 1 < ℓ + 1) := by omega
          have hq1 : q i.castSucc = u :=
            (dif_pos hi1).trans ((congrArg p (Fin.ext hieq)).trans hplast)
          have hq2 : q i.succ = w := dif_neg hi2
          rw [hq1, hq2]
          exact huw
    have hsub : (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2) ⊆
        (R ×ˢ R).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2) ∪
        (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2) := by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨haS, hbS⟩, hab, hadj⟩ := hp
      by_cases haR : a ∈ R
      · by_cases hbR : b ∈ R
        · exact Or.inl ⟨⟨haR, hbR⟩, hab, hadj⟩
        · exact absurd hadj (hcross a haR b (Finset.mem_sdiff.mpr ⟨hbS, hbR⟩))
      · by_cases hbR : b ∈ R
        · exact absurd hadj.symm (hcross b hbR a (Finset.mem_sdiff.mpr ⟨haS, haR⟩))
        · exact Or.inr ⟨⟨Finset.mem_sdiff.mpr ⟨haS, haR⟩, Finset.mem_sdiff.mpr ⟨hbS, hbR⟩⟩, hab, hadj⟩
    have hR_ub := edges_le_pred_of_no_cycle G R hRne
      (fun k f hf => hacyc k f (fun i => (Finset.mem_filter.mp (hf i)).1))
    have hU_ub := edges_le_pred_of_no_cycle G U hUne
      (fun k f hf => hacyc k f (fun i => (Finset.mem_sdiff.mp (hf i)).1))
    have hcard_le : ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤
        ((R ×ˢ R).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card +
        ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hRU_card : U.card + R.card = S.card := by
      have hRsub : R ⊆ S := Finset.filter_subset _ _
      have h1 := Finset.card_sdiff_add_card_inter S R
      rw [Finset.inter_eq_right.mpr hRsub] at h1
      exact h1
    have hRpos : 1 ≤ R.card := Finset.Nonempty.card_pos hRne
    have hUpos : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
    omega

/- ============================================================================
   SECTION 3: Universal Low-Saving Combinatorial Theorem (`σ(G) ≤ 1 → σ(Gᶜ) ≥ n - 4`)
   ============================================================================ -/

lemma exists_deg_ge_of_sum_gt {α : Type*} (S : Finset α) (d : α → ℕ) (k : ℕ)
    (hgt : k * S.card < ∑ x ∈ S, d x) :
    ∃ x ∈ S, k + 1 ≤ d x := by
  by_contra hall
  push Not at hall
  have hle : ∑ x ∈ S, d x ≤ ∑ _x ∈ S, k :=
    Finset.sum_le_sum fun x hx => Nat.lt_succ_iff.mp (hall x hx)
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
  omega

lemma card_filter_add_card_filter_not_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (S.filter P).card + (S.filter (fun x => ¬ P x)).card = S.card := by
  have hunion : S.filter P ∪ S.filter (fun x => ¬ P x) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : P x <;> simp [hx]
  have hdisj : Disjoint (S.filter P) (S.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma card_filter_eq_two_of_le_two {α : Type*} [DecidableEq α] {c : ℕ} (S : Finset α) (d : α → ℕ)
    (hle : ∀ x ∈ S, d x ≤ 2) (hsum : ∑ x ∈ S, d x = 2 * S.card - c) :
    S.card - c ≤ (S.filter (fun x => d x = 2)).card := by
  have hsplit : ∑ x ∈ S, (2 - d x) + ∑ x ∈ S, d x = 2 * S.card := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ S, 2 - d x + d x = 2 := fun x hx => Nat.sub_add_cancel (hle x hx)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbad_le : (S.filter (fun x => ¬ d x = 2)).card ≤ ∑ x ∈ S, (2 - d x) := by
    calc (S.filter (fun x => ¬ d x = 2)).card
        = ∑ _x ∈ S.filter (fun x => ¬ d x = 2), 1 := by simp
      _ ≤ ∑ x ∈ S.filter (fun x => ¬ d x = 2), (2 - d x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_filter] at hx
          have := hle x hx.1
          omega
      _ ≤ ∑ x ∈ S, (2 - d x) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpart := card_filter_add_card_filter_not_eq S (fun x => d x = 2)
  omega

lemma two_del_of_edges_le_pred {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 8 ≤ n)
    (hedges : (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ n - 1) :
    ∃ u v : Fin n, u ≠ v ∧
      (((((Finset.univ : Finset (Fin n)).erase u).erase v) ×ˢ
        (((Finset.univ : Finset (Fin n)).erase u).erase v)).filter
        (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ n - 5 := by
  set U : Finset (Fin n) := Finset.univ
  have hUcard : U.card = n := Finset.card_fin n
  set E := ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card
  have hdel2 : ∀ {u v : Fin n}, u ≠ v →
      ((((U.erase u).erase v) ×ˢ ((U.erase u).erase v)).filter
        (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card +
        (U.filter (G.Adj u)).card + ((U.erase u).filter (G.Adj v)).card = E := by
    intro u v huv
    have h1 := edge_erase_eq G U (Finset.mem_univ u)
    have h2 := edge_erase_eq G (U.erase u) (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
    omega
  by_cases hE5 : E ≤ n - 5
  · let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    have huv : u ≠ v := fun h => by have := Fin.mk.inj h; omega
    have := hdel2 huv
    exact ⟨u, v, huv, by omega⟩
  · by_cases hE4 : E = n - 4
    · have hsum := sum_deg_eq_two_mul_edges G U
      change ∑ _ ∈ U, _ = 2 * E at hsum
      obtain ⟨u, _, hu⟩ := exists_deg_ge_of_sum_gt U (fun x => (U.filter (G.Adj x)).card) 0
        (by rw [hsum, hUcard]; omega)
      obtain ⟨v, hv⟩ : (U.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u), hUcard]; omega
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      have := hdel2 huv
      exact ⟨u, v, huv, by omega⟩
    · by_cases hE3 : E = n - 3
      · have hsum := sum_deg_eq_two_mul_edges G U
        change ∑ _ ∈ U, _ = 2 * E at hsum
        obtain ⟨u, _, hu⟩ := exists_deg_ge_of_sum_gt U (fun x => (U.filter (G.Adj x)).card) 1
          (by rw [hsum, hUcard]; omega)
        obtain ⟨v, hv⟩ : (U.erase u).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u), hUcard]; omega
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        have := hdel2 huv
        exact ⟨u, v, huv, by omega⟩
      · by_cases hE2 : E = n - 2
        · by_cases hdeg3 : ∃ u ∈ U, 3 ≤ (U.filter (G.Adj u)).card
          · obtain ⟨u, _, hu⟩ := hdeg3
            obtain ⟨v, hv⟩ : (U.erase u).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u), hUcard]; omega
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            have := hdel2 huv
            exact ⟨u, v, huv, by omega⟩
          · push Not at hdeg3
            have hle2 : ∀ x ∈ U, (U.filter (G.Adj x)).card ≤ 2 :=
              fun x hx => Nat.lt_succ_iff.mp (hdeg3 x hx)
            have hsum := sum_deg_eq_two_mul_edges G U
            change ∑ _ ∈ U, _ = 2 * E at hsum
            have hdeg2_cnt := card_filter_eq_two_of_le_two (c := 4) U
              (fun x => (U.filter (G.Adj x)).card) hle2 (by rw [hsum, hUcard, hE2]; omega)
            rw [hUcard] at hdeg2_cnt
            set D2 := U.filter (fun x => (U.filter (G.Adj x)).card = 2)
            obtain ⟨u, huD2⟩ : D2.Nonempty := Finset.card_pos.mp (by omega)
            have hu_deg : (U.filter (G.Adj u)).card = 2 := (Finset.mem_filter.mp huD2).2
            set Nu := insert u (U.filter (G.Adj u))
            have hNu_card : Nu.card ≤ 3 :=
              (Finset.card_insert_le u (U.filter (G.Adj u))).trans (by omega)
            have hdiff_pos : 0 < (D2 \ Nu).card := by
              have := Finset.card_sdiff_add_card_inter D2 Nu
              have : (D2 ∩ Nu).card ≤ Nu.card := Finset.card_le_card Finset.inter_subset_right
              omega
            obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
            obtain ⟨hvD2, hvnNu⟩ := Finset.mem_sdiff.mp hv
            have huv : u ≠ v := fun h => hvnNu (Finset.mem_insert.mpr (Or.inl h.symm))
            have hnuv : ¬ G.Adj u v := fun h =>
              hvnNu (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)))
            have hv_deg : (U.filter (G.Adj v)).card = 2 := (Finset.mem_filter.mp hvD2).2
            have hv_er : ((U.erase u).filter (G.Adj v)) = U.filter (G.Adj v) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hx⟩, hadj⟩; exact ⟨hx, hadj⟩
              · rintro ⟨hx, hadj⟩
                refine ⟨⟨?_, hx⟩, hadj⟩
                rintro rfl; exact hnuv hadj.symm
            have hd := hdel2 huv
            rw [hv_er, hu_deg, hv_deg] at hd
            exact ⟨u, v, huv, by omega⟩
        · have hE1 : E = n - 1 := by omega
          by_cases hdeg4 : ∃ u ∈ U, 4 ≤ (U.filter (G.Adj u)).card
          · obtain ⟨u, _, hu⟩ := hdeg4
            obtain ⟨v, hv⟩ : (U.erase u).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u), hUcard]; omega
            have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
            have := hdel2 huv
            exact ⟨u, v, huv, by omega⟩
          · push Not at hdeg4
            by_cases hdeg3 : ∃ u ∈ U, (U.filter (G.Adj u)).card = 3
            · obtain ⟨u, _, hu3⟩ := hdeg3
              have he1 := edge_erase_eq G U (Finset.mem_univ u)
              change E = _ + _ at he1
              have hsum' := sum_deg_eq_two_mul_edges G (U.erase u)
              obtain ⟨v, hv_mem, hv1⟩ := exists_deg_ge_of_sum_gt (U.erase u)
                (fun x => ((U.erase u).filter (G.Adj x)).card) 0 (by omega)
              have huv : u ≠ v := (Finset.mem_erase.mp hv_mem).1.symm
              have := hdel2 huv
              exact ⟨u, v, huv, by omega⟩
            · push Not at hdeg3
              have hle2 : ∀ x ∈ U, (U.filter (G.Adj x)).card ≤ 2 := by
                intro x hx
                have h1 := hdeg4 x hx
                have h2 := hdeg3 x hx
                omega
              have hsum := sum_deg_eq_two_mul_edges G U
              change ∑ _ ∈ U, _ = 2 * E at hsum
              have hcnt := card_filter_eq_two_of_le_two (c := 2) U
                (fun x => (U.filter (G.Adj x)).card) hle2 (by rw [hsum, hUcard, hE1]; omega)
              rw [hUcard] at hcnt
              set D2 := U.filter (fun x => (U.filter (G.Adj x)).card = 2)
              obtain ⟨u, huD2⟩ : D2.Nonempty := Finset.card_pos.mp (by omega)
              have hu_deg : (U.filter (G.Adj u)).card = 2 := (Finset.mem_filter.mp huD2).2
              set Nu := insert u (U.filter (G.Adj u))
              have hNu_card : Nu.card ≤ 3 :=
                (Finset.card_insert_le u (U.filter (G.Adj u))).trans (by omega)
              have hdiff_pos : 0 < (D2 \ Nu).card := by
                have := Finset.card_sdiff_add_card_inter D2 Nu
                have : (D2 ∩ Nu).card ≤ Nu.card := Finset.card_le_card Finset.inter_subset_right
                omega
              obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
              obtain ⟨hvD2, hvnNu⟩ := Finset.mem_sdiff.mp hv
              have huv : u ≠ v := fun h => hvnNu (Finset.mem_insert.mpr (Or.inl h.symm))
              have hnuv : ¬ G.Adj u v := fun h =>
                hvnNu (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)))
              have hv_deg : (U.filter (G.Adj v)).card = 2 := (Finset.mem_filter.mp hvD2).2
              have hv_er : ((U.erase u).filter (G.Adj v)) = U.filter (G.Adj v) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hx⟩, hadj⟩; exact ⟨hx, hadj⟩
                · rintro ⟨hx, hadj⟩
                  refine ⟨⟨?_, hx⟩, hadj⟩
                  rintro rfl; exact hnuv hadj.symm
              have hd := hdel2 huv
              rw [hv_er, hu_deg, hv_deg] at hd
              exact ⟨u, v, huv, by omega⟩

lemma cycle_saving_single {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin (k + 3) ↪ Fin n)
    (hf : ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k' : ℕ) (f' : Fin (k' + 3) ↪ Fin n), Finset.univ.map f' = p.1 ∧ p.2 = (k' + 3) / 2 ∧
          ∀ i : Fin (k' + 3), G.Adj (f' i) (f' ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      (k + 3) / 2 ≤ (L.map Prod.snd).sum := by
  refine ⟨[(Finset.univ.map f, (k + 3) / 2)], by simp, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact Or.inr ⟨k, f, rfl, rfl, hf⟩

lemma no_c4_of_not_saving_two {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot2 : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      2 ≤ (L.map Prod.snd).sum)
    (k : ℕ) (hk : 1 ≤ k) (f : Fin (k + 3) ↪ Fin n)
    (hf : ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    False := by
  obtain ⟨L, h1, h2, h3⟩ := cycle_saving_single G k f hf
  exact hnot2 ⟨L, h1, h2, by omega⟩

lemma exists_tri_emb {n : ℕ} (G : SimpleGraph (Fin n)) {a b c : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ f : Fin 3 ↪ Fin n, Finset.univ.map f = {a, b, c} ∧ (∀ i, f i ∈ ({a, b, c} : Finset (Fin n))) ∧
      ∀ i : Fin 3, G.Adj (f i) (f ⟨(i.1 + 1) % 3, Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  have h12 := G.ne_of_adj hab
  have h23 := G.ne_of_adj hbc
  have h31 := G.ne_of_adj hca
  let f : Fin 3 ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [h12.symm, h23.symm, h31.symm]⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · ext t
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f, Function.Embedding.coeFn_mk]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [f, Function.Embedding.coeFn_mk]⟩
      · exact ⟨1, by simp [f, Function.Embedding.coeFn_mk]⟩
      · exact ⟨2, by simp [f, Function.Embedding.coeFn_mk]⟩
  · intro i; fin_cases i <;> simp [f, Function.Embedding.coeFn_mk]
  · intro i; fin_cases i <;> simpa [f, Function.Embedding.coeFn_mk]

lemma tri_meet_pair {n : ℕ} (G : SimpleGraph (Fin n))
    {v₀ p₁ p₂ u₀ u₁ u₂ : Fin n}
    (hp01 : G.Adj v₀ p₁) (hp12 : G.Adj p₁ p₂) (hp20 : G.Adj p₂ v₀)
    (hu01 : G.Adj u₀ u₁) (hu12 : G.Adj u₁ u₂) (hu20 : G.Adj u₂ u₀)
    (hu_nv : u₀ ≠ v₀ ∧ u₁ ≠ v₀ ∧ u₂ ≠ v₀)
    (hno_disj : ¬ Disjoint ({v₀, p₁, p₂} : Finset (Fin n)) ({u₀, u₁, u₂} : Finset (Fin n)))
    (hno_c4 : ∀ {x y z w : Fin n},
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → False) :
    (p₁ ∈ ({u₀, u₁, u₂} : Finset (Fin n)) ∧ p₂ ∉ ({u₀, u₁, u₂} : Finset (Fin n))) ∨
    (p₂ ∈ ({u₀, u₁, u₂} : Finset (Fin n)) ∧ p₁ ∉ ({u₀, u₁, u₂} : Finset (Fin n))) := by
  classical
  have hne_01 := G.ne_of_adj hp01
  have hne_12 := G.ne_of_adj hp12
  have hne_20 := G.ne_of_adj hp20
  obtain ⟨hua0, hua1, hua2⟩ := hu_nv
  rw [Finset.not_disjoint_iff] at hno_disj
  obtain ⟨m, hm1, hm2⟩ := hno_disj
  have hnot_both : ¬ (p₁ ∈ ({u₀, u₁, u₂} : Finset (Fin n)) ∧ p₂ ∈ ({u₀, u₁, u₂} : Finset (Fin n))) := by
    rintro ⟨hb_in, hc_in⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in hc_in
    have hex_d : ∃ d : Fin n, d ≠ v₀ ∧ d ≠ p₁ ∧ d ≠ p₂ ∧ G.Adj p₁ d ∧ G.Adj d p₂ := by
      rcases hb_in with hb | hb | hb <;> rcases hc_in with hc | hc | hc
      · exact absurd (hb.trans hc.symm) hne_12
      · subst hb hc
        exact ⟨u₂, hua2, G.ne_of_adj hu20, (G.ne_of_adj hu12).symm, hu20.symm, hu12.symm⟩
      · subst hb hc
        exact ⟨u₁, hua1, (G.ne_of_adj hu01).symm, G.ne_of_adj hu12, hu01, hu12⟩
      · subst hb hc
        exact ⟨u₂, hua2, (G.ne_of_adj hu12).symm, G.ne_of_adj hu20, hu12, hu20⟩
      · exact absurd (hb.trans hc.symm) hne_12
      · subst hb hc
        exact ⟨u₀, hua0, G.ne_of_adj hu01, (G.ne_of_adj hu20).symm, hu01.symm, hu20.symm⟩
      · subst hb hc
        exact ⟨u₁, hua1, G.ne_of_adj hu12, (G.ne_of_adj hu01).symm, hu12.symm, hu01.symm⟩
      · subst hb hc
        exact ⟨u₀, hua0, (G.ne_of_adj hu20).symm, G.ne_of_adj hu01, hu20, hu01⟩
      · exact absurd (hb.trans hc.symm) hne_12
    obtain ⟨d, hdv, hdp1, hdp2, hp1d, hdp2_adj⟩ := hex_d
    exact hno_c4 hne_01 hdv.symm hne_20.symm hdp1.symm hne_12 hdp2 hp01 hp1d hdp2_adj hp20
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
  rcases hm1 with rfl | rfl | rfl
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with rfl | rfl | rfl
    · exact hua0 rfl
    · exact hua1 rfl
    · exact hua2 rfl
  · exact Or.inl ⟨hm2, fun hc => hnot_both ⟨hm2, hc⟩⟩
  · exact Or.inr ⟨hm2, fun hb => hnot_both ⟨hb, hm2⟩⟩

lemma adj_of_both_mem_tri {n : ℕ} (G : SimpleGraph (Fin n)) {u₀ u₁ u₂ x y : Fin n}
    (hu01 : G.Adj u₀ u₁) (hu12 : G.Adj u₁ u₂) (hu20 : G.Adj u₂ u₀)
    (hx : x ∈ ({u₀, u₁, u₂} : Finset (Fin n))) (hy : y ∈ ({u₀, u₁, u₂} : Finset (Fin n)))
    (hxy : x ≠ y) : G.Adj x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hu01
  · exact hu20.symm
  · exact hu01.symm
  · exact absurd rfl hxy
  · exact hu12
  · exact hu20
  · exact hu12.symm
  · exact absurd rfl hxy

lemma extract_other_two_of_mem_tri {n : ℕ} (G : SimpleGraph (Fin n)) {u₀ u₁ u₂ v : Fin n}
    (hu01 : G.Adj u₀ u₁) (hu12 : G.Adj u₁ u₂) (hu20 : G.Adj u₂ u₀)
    (hv : v ∈ ({u₀, u₁, u₂} : Finset (Fin n))) :
    ∃ d e : Fin n, ({u₀, u₁, u₂} : Finset (Fin n)) = {v, d, e} ∧
      G.Adj v d ∧ G.Adj d e ∧ G.Adj e v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨u₁, u₂, rfl, hu01, hu12, hu20⟩
  · refine ⟨u₂, u₀, ?_, hu12, hu20, hu01⟩
    ext t; simp; tauto
  · refine ⟨u₀, u₁, ?_, hu20, hu01, hu12⟩
    ext t; simp; tauto

lemma exists_c4_emb {n : ℕ} (G : SimpleGraph (Fin n)) {x y z w : Fin n}
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w)
    (a1 : G.Adj x y) (a2 : G.Adj y z) (a3 : G.Adj z w) (a4 : G.Adj w x) :
    ∃ f : Fin (1 + 3) ↪ Fin n,
      ∀ i : Fin (1 + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  let f : Fin (1 + 3) ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then x else if i.1 = 1 then y else if i.1 = 2 then z else w, by
      intro i j hij
      dsimp at hij
      have := i.2; have := j.2
      split_ifs at hij <;> exact Fin.ext (by omega)⟩
  refine ⟨f, fun i => ?_⟩
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by have := i.2; omega
  rcases hi with h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a1
  · have : i = 1 := Fin.ext h; subst this; exact a2
  · have : i = 2 := Fin.ext h; subst this; exact a3
  · have : i = 3 := Fin.ext h; subst this; exact a4

lemma exists_c5_emb {n : ℕ} (G : SimpleGraph (Fin n)) {v1 v2 v3 v4 v5 : Fin n}
    (n12 : v1 ≠ v2) (n13 : v1 ≠ v3) (n14 : v1 ≠ v4) (n15 : v1 ≠ v5)
    (n23 : v2 ≠ v3) (n24 : v2 ≠ v4) (n25 : v2 ≠ v5)
    (n34 : v3 ≠ v4) (n35 : v3 ≠ v5) (n45 : v4 ≠ v5)
    (a1 : G.Adj v1 v2) (a2 : G.Adj v2 v3) (a3 : G.Adj v3 v4) (a4 : G.Adj v4 v5) (a5 : G.Adj v5 v1) :
    ∃ f : Fin (2 + 3) ↪ Fin n,
      ∀ i : Fin (2 + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (2 + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  let f : Fin (2 + 3) ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then v1 else if i.1 = 1 then v2 else if i.1 = 2 then v3
        else if i.1 = 3 then v4 else v5, by
      intro i j hij
      dsimp at hij
      have := i.2; have := j.2
      split_ifs at hij <;> exact Fin.ext (by omega)⟩
  refine ⟨f, fun i => ?_⟩
  have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 := by have := i.2; omega
  rcases hi with h | h | h | h | h
  · have : i = 0 := Fin.ext h; subst this; exact a1
  · have : i = 1 := Fin.ext h; subst this; exact a2
  · have : i = 2 := Fin.ext h; subst this; exact a3
  · have : i = 3 := Fin.ext h; subst this; exact a4
  · have : i = 4 := Fin.ext h; subst this; exact a5

lemma exists_hit_vert_of_tri {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot2 : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      2 ≤ (L.map Prod.snd).sum)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ v₀ b₁ b₂ : Fin n, G.Adj v₀ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ v₀ ∧
      ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), (∀ i, f i ∈ (Finset.univ : Finset (Fin n)).erase v₀) →
        ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) := by
  classical
  have hno_disj_tri : ∀ {x y z u v w : Fin n},
      G.Adj x y → G.Adj y z → G.Adj z x → G.Adj u v → G.Adj v w → G.Adj w u →
      Disjoint ({x, y, z} : Finset (Fin n)) ({u, v, w} : Finset (Fin n)) → False := by
    intro x y z u v w hxy hyz hzx huv hvw hwu hdisj
    obtain ⟨f1, hm1, _, hadj1⟩ := exists_tri_emb G hxy hyz hzx
    obtain ⟨f2, hm2, _, hadj2⟩ := exists_tri_emb G huv hvw hwu
    refine hnot2 ⟨[(Finset.univ.map f1, 1), (Finset.univ.map f2, 1)], ?_, ?_, by simp⟩
    · constructor
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        dsimp
        rwa [hm1, hm2]
      · exact List.pairwise_singleton _ _
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨0, f1, rfl, rfl, hadj1⟩
      · exact Or.inr ⟨0, f2, rfl, rfl, hadj2⟩
  have hno_c4 : ∀ {x y z w : Fin n},
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → False := by
    intro x y z w h1 h2 h3 h4 h5 h6 a1 a2 a3 a4
    obtain ⟨f, hf⟩ := exists_c4_emb G h1 h2 h3 h4 h5 h6 a1 a2 a3 a4
    exact no_c4_of_not_saving_two G hnot2 1 (le_refl 1) f hf
  have hno_c5 : ∀ {v1 v2 v3 v4 v5 : Fin n},
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 → v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 →
      v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v5 → G.Adj v5 v1 → False := by
    intro v1 v2 v3 v4 v5 n12 n13 n14 n15 n23 n24 n25 n34 n35 n45 a1 a2 a3 a4 a5
    obtain ⟨f, hf⟩ := exists_c5_emb G n12 n13 n14 n15 n23 n24 n25 n34 n35 n45 a1 a2 a3 a4 a5
    exact no_c4_of_not_saving_two G hnot2 2 (by omega) f hf
  by_cases ha_cyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ (Finset.univ : Finset (Fin n)).erase a) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
  · exact ⟨a, b, c, hab, hbc, hca, ha_cyc⟩
  · push Not at ha_cyc
    obtain ⟨ka, fa, hfa_er, hfa_adj⟩ := ha_cyc
    have hka0 : ka = 0 := by
      by_contra hne0
      exact no_c4_of_not_saving_two G hnot2 ka (by omega) fa hfa_adj
    subst hka0
    let u0 := fa 0; let u1 := fa 1; let u2 := fa 2
    have hu01 : G.Adj u0 u1 := by simpa [u0, u1] using hfa_adj 0
    have hu12 : G.Adj u1 u2 := by simpa [u1, u2] using hfa_adj 1
    have hu20 : G.Adj u2 u0 := by simpa [u2, u0] using hfa_adj 2
    have hu_na : u0 ≠ a ∧ u1 ≠ a ∧ u2 ≠ a :=
      ⟨(Finset.mem_erase.mp (hfa_er 0)).1, (Finset.mem_erase.mp (hfa_er 1)).1,
        (Finset.mem_erase.mp (hfa_er 2)).1⟩
    have hmeet := tri_meet_pair G hab hbc hca hu01 hu12 hu20 hu_na
      (fun hd => hno_disj_tri hab hbc hca hu01 hu12 hu20 hd) hno_c4
    have hex_two_tris : ∃ v₀ b₁ b₂ d e : Fin n,
        G.Adj v₀ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ v₀ ∧
        G.Adj v₀ d ∧ G.Adj d e ∧ G.Adj e v₀ ∧
        d ∉ ({v₀, b₁, b₂} : Finset (Fin n)) ∧ e ∉ ({v₀, b₁, b₂} : Finset (Fin n)) := by
      rcases hmeet with ⟨hb_in, hc_nin⟩ | ⟨hc_in, hb_nin⟩
      · obtain ⟨d, e, hset, hbd, hde, heb⟩ := extract_other_two_of_mem_tri G hu01 hu12 hu20 hb_in
        refine ⟨b, c, a, d, e, hbc, hca, hab, hbd, hde, heb, ?_, ?_⟩
        · intro hd_in
          have hd_mem : d ∈ ({u0, u1, u2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
          rcases hd_in with rfl | rfl | rfl
          · exact G.ne_of_adj hbd rfl
          · exact hc_nin hd_mem
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
            rcases hd_mem with h | h | h
            · exact hu_na.1 h.symm
            · exact hu_na.2.1 h.symm
            · exact hu_na.2.2 h.symm
        · intro he_in
          have he_mem : e ∈ ({u0, u1, u2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
          rcases he_in with rfl | rfl | rfl
          · exact G.ne_of_adj heb rfl
          · exact hc_nin he_mem
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
            rcases he_mem with h | h | h
            · exact hu_na.1 h.symm
            · exact hu_na.2.1 h.symm
            · exact hu_na.2.2 h.symm
      · obtain ⟨d, e, hset, hcd, hde, hec⟩ := extract_other_two_of_mem_tri G hu01 hu12 hu20 hc_in
        refine ⟨c, a, b, d, e, hca, hab, hbc, hcd, hde, hec, ?_, ?_⟩
        · intro hd_in
          have hd_mem : d ∈ ({u0, u1, u2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
          rcases hd_in with rfl | rfl | rfl
          · exact G.ne_of_adj hcd rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
            rcases hd_mem with h | h | h
            · exact hu_na.1 h.symm
            · exact hu_na.2.1 h.symm
            · exact hu_na.2.2 h.symm
          · exact hb_nin hd_mem
        · intro he_in
          have he_mem : e ∈ ({u0, u1, u2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_in
          rcases he_in with rfl | rfl | rfl
          · exact G.ne_of_adj hec rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
            rcases he_mem with h | h | h
            · exact hu_na.1 h.symm
            · exact hu_na.2.1 h.symm
            · exact hu_na.2.2 h.symm
          · exact hb_nin he_mem
    obtain ⟨v₀, b₁, b₂, d, e, hv0b1, hb1b2, hb2v0, hv0d, hde, hev0, hd_nin, he_nin⟩ := hex_two_tris
    refine ⟨v₀, b₁, b₂, hv0b1, hb1b2, hb2v0, fun k f hf_er hf_adj => ?_⟩
    have hk0 : k = 0 := by
      by_contra hne0
      exact no_c4_of_not_saving_two G hnot2 k (by omega) f hf_adj
    subst hk0
    let w0 := f 0; let w1 := f 1; let w2 := f 2
    have hw01 : G.Adj w0 w1 := by simpa [w0, w1] using hf_adj 0
    have hw12 : G.Adj w1 w2 := by simpa [w1, w2] using hf_adj 1
    have hw20 : G.Adj w2 w0 := by simpa [w2, w0] using hf_adj 2
    have hw_nv : w0 ≠ v₀ ∧ w1 ≠ v₀ ∧ w2 ≠ v₀ :=
      ⟨(Finset.mem_erase.mp (hf_er 0)).1, (Finset.mem_erase.mp (hf_er 1)).1,
        (Finset.mem_erase.mp (hf_er 2)).1⟩
    have hm_b := tri_meet_pair G hv0b1 hb1b2 hb2v0 hw01 hw12 hw20 hw_nv
      (fun hd => hno_disj_tri hv0b1 hb1b2 hb2v0 hw01 hw12 hw20 hd) hno_c4
    have hm_d := tri_meet_pair G hv0d hde hev0 hw01 hw12 hw20 hw_nv
      (fun hd => hno_disj_tri hv0d hde hev0 hw01 hw12 hw20 hd) hno_c4
    obtain ⟨x, x', hx_in, hxb, hxx', hx'v0⟩ :
        ∃ x x' : Fin n, x ∈ ({w0, w1, w2} : Finset (Fin n)) ∧
          (x = b₁ ∧ x' = b₂ ∨ x = b₂ ∧ x' = b₁) ∧ G.Adj x x' ∧ G.Adj x' v₀ := by
      rcases hm_b with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨b₁, b₂, h1, Or.inl ⟨rfl, rfl⟩, hb1b2, hb2v0⟩
      · exact ⟨b₂, b₁, h2, Or.inr ⟨rfl, rfl⟩, hb1b2.symm, hv0b1.symm⟩
    obtain ⟨y, y', hy_in, hyd, hy'y, hv0y'⟩ :
        ∃ y y' : Fin n, y ∈ ({w0, w1, w2} : Finset (Fin n)) ∧
          (y = d ∧ y' = e ∨ y = e ∧ y' = d) ∧ G.Adj y' y ∧ G.Adj v₀ y' := by
      rcases hm_d with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact ⟨d, e, h1, Or.inl ⟨rfl, rfl⟩, hde.symm, hev0.symm⟩
      · exact ⟨e, d, h2, Or.inr ⟨rfl, rfl⟩, hde, hv0d⟩
    have hx_mem_B : x ∈ ({v₀, b₁, b₂} : Finset (Fin n)) := by
      rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hx'_mem_B : x' ∈ ({v₀, b₁, b₂} : Finset (Fin n)) := by
      rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hy_nin_B : y ∉ ({v₀, b₁, b₂} : Finset (Fin n)) := by
      rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hd_nin; exact he_nin
    have hy'_nin_B : y' ∉ ({v₀, b₁, b₂} : Finset (Fin n)) := by
      rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact he_nin; exact hd_nin
    have hxy_ne : x ≠ y := fun h => hy_nin_B (h ▸ hx_mem_B)
    have hxy_adj : G.Adj x y := adj_of_both_mem_tri G hw01 hw12 hw20 hx_in hy_in hxy_ne
    exact hno_c5
      (G.ne_of_adj hx'v0)
      (fun h => hy'_nin_B (by rw [← h]; exact hx'_mem_B))
      (fun h => hy_nin_B (by rw [← h]; exact hx'_mem_B))
      (G.ne_of_adj hxx').symm
      (G.ne_of_adj hv0y')
      (fun h => hy_nin_B (by rw [← h]; exact Finset.mem_insert_self v₀ _))
      (by rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact G.ne_of_adj hv0b1; exact (G.ne_of_adj hb2v0).symm)
      (G.ne_of_adj hy'y)
      (fun h => hy'_nin_B (by rw [h]; exact hx_mem_B))
      hxy_ne.symm
      hx'v0 hv0y' hy'y hxy_adj.symm hxx'

lemma two_del_of_not_saving_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 8 ≤ n)
    (hnot2 : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      2 ≤ (L.map Prod.snd).sum) :
    ∃ u v : Fin n, u ≠ v ∧
      (((((Finset.univ : Finset (Fin n)).erase u).erase v) ×ˢ
        (((Finset.univ : Finset (Fin n)).erase u).erase v)).filter
        (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card ≤ n - 5 := by
  set U : Finset (Fin n) := Finset.univ
  by_cases hacyc : ∀ (k : ℕ) (f : Fin (k + 3) ↪ Fin n),
      (∀ i, f i ∈ U) →
      ¬ (∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
  · have hne : U.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hedges := edges_le_pred_of_no_cycle G U hne hacyc
    rw [Finset.card_fin] at hedges
    exact two_del_of_edges_le_pred G hn hedges
  · push Not at hacyc
    obtain ⟨k₀, f₀, _, hf₀_adj⟩ := hacyc
    have hk₀ : k₀ = 0 := by
      by_contra hne0
      exact no_c4_of_not_saving_two G hnot2 k₀ (by omega) f₀ hf₀_adj
    subst hk₀
    have ha01 : G.Adj (f₀ 0) (f₀ 1) := by simpa using hf₀_adj 0
    have ha12 : G.Adj (f₀ 1) (f₀ 2) := by simpa using hf₀_adj 1
    have ha20 : G.Adj (f₀ 2) (f₀ 0) := by simpa using hf₀_adj 2
    obtain ⟨v₀, b₁, b₂, hv0b1, hb1b2, hb2v0, hV'_acyc⟩ :=
      exists_hit_vert_of_tri G hnot2 ha01 ha12 ha20
    set V' : Finset (Fin n) := U.erase v₀
    have hV'card : V'.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
    have hV'ne : V'.Nonempty := Finset.card_pos.mp (by omega)
    have hF_ub := edges_le_pred_of_no_cycle G V' hV'ne hV'_acyc
    rw [hV'card] at hF_ub
    set EF := ((V' ×ˢ V').filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card
    have hF_le : EF ≤ n - 2 := by omega
    by_cases hEF5 : EF ≤ n - 5
    · obtain ⟨w, hw⟩ := hV'ne
      have hvw : v₀ ≠ w := (Finset.mem_erase.mp hw).1.symm
      have he := edge_erase_eq G V' hw
      change EF = _ + _ at he
      exact ⟨v₀, w, hvw, by dsimp only [V', U] at he ⊢; omega⟩
    · by_cases hEF4 : EF = n - 4
      · have hsum := sum_deg_eq_two_mul_edges G V'
        change ∑ _ ∈ V', _ = 2 * EF at hsum
        obtain ⟨w, hw, hdeg⟩ := exists_deg_ge_of_sum_gt V' (fun x => (V'.filter (G.Adj x)).card) 0
          (by rw [hsum, hV'card]; omega)
        have hvw : v₀ ≠ w := (Finset.mem_erase.mp hw).1.symm
        have he := edge_erase_eq G V' hw
        change EF = _ + _ at he
        exact ⟨v₀, w, hvw, by dsimp only [V', U] at hdeg he ⊢; omega⟩
      · by_cases hEF3 : EF = n - 3
        · have hsum := sum_deg_eq_two_mul_edges G V'
          change ∑ _ ∈ V', _ = 2 * EF at hsum
          obtain ⟨w, hw, hdeg⟩ := exists_deg_ge_of_sum_gt V' (fun x => (V'.filter (G.Adj x)).card) 1
            (by rw [hsum, hV'card]; omega)
          have hvw : v₀ ≠ w := (Finset.mem_erase.mp hw).1.symm
          have he := edge_erase_eq G V' hw
          change EF = _ + _ at he
          exact ⟨v₀, w, hvw, by dsimp only [V', U] at hdeg he ⊢; omega⟩
        · have hEF2 : EF = n - 2 := by omega
          by_cases hdeg3 : ∃ w ∈ V', 3 ≤ (V'.filter (G.Adj w)).card
          · obtain ⟨w, hw, hdeg⟩ := hdeg3
            have hvw : v₀ ≠ w := (Finset.mem_erase.mp hw).1.symm
            have he := edge_erase_eq G V' hw
            change EF = _ + _ at he
            exact ⟨v₀, w, hvw, by dsimp only [V', U] at hdeg he ⊢; omega⟩
          · push Not at hdeg3
            have hle2 : ∀ w ∈ V', (V'.filter (G.Adj w)).card ≤ 2 :=
              fun w hw => Nat.lt_succ_iff.mp (hdeg3 w hw)
            have hEF_pred : EF = V'.card - 1 := by omega
            have hnbr_clique : ∀ x ∈ V', ∀ y ∈ V', x ≠ y →
                G.Adj v₀ x → G.Adj v₀ y → G.Adj x y := by
              intro x hx y hy hxy hvx hvy
              by_contra hnxy
              obtain ⟨ℓ, p, hℓ1, hpV', hp0, hplast, hpAdj⟩ :=
                exists_path_of_edges_eq_pred G V' hV'_acyc hEF_pred hx hy hxy
              have hℓ2 : 2 ≤ ℓ := by
                by_contra hlt2
                have hℓ_eq : ℓ = 1 := by omega
                subst hℓ_eq
                have hadj01 := hpAdj ⟨0, by omega⟩
                have h0 : p ⟨0, by omega⟩ = x := hp0
                have h1 : p ⟨1, by omega⟩ = y := hplast
                exact hnxy (h0 ▸ h1 ▸ hadj01)
              set k := ℓ - 1
              let cyc : Fin (k + 3) ↪ Fin n :=
                ⟨fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else v₀, by
                  intro i₁ i₂ heq
                  dsimp at heq
                  split_ifs at heq with h1 h2 h2
                  · exact Fin.ext (Fin.mk.inj (p.injective heq))
                  · exfalso; exact (Finset.mem_erase.mp (hpV' _)).1 heq
                  · exfalso; exact (Finset.mem_erase.mp (hpV' _)).1 heq.symm
                  · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
              refine no_c4_of_not_saving_two G hnot2 k (by omega) cyc (fun i => ?_)
              by_cases hi1 : i.1 < ℓ
              · have ha1 : i.1 < ℓ + 1 := by omega
                have ha2 : i.1 + 1 < ℓ + 1 := by omega
                have hmod : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hc1 : cyc i = p ⟨i.1, ha1⟩ := dif_pos ha1
                have hc2 : cyc ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p ⟨i.1 + 1, ha2⟩ := by
                  have hidx : (⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) =
                      ⟨i.1 + 1, by omega⟩ := Fin.ext hmod
                  rw [hidx]
                  exact dif_pos ha2
                rw [hc1, hc2]
                exact hpAdj ⟨i.1, hi1⟩
              · by_cases hi2 : i.1 = ℓ
                · have ha1 : i.1 < ℓ + 1 := by omega
                  have hmod : (i.1 + 1) % (k + 3) = ℓ + 1 := by
                    rw [hi2]; exact Nat.mod_eq_of_lt (by omega)
                  have hc1 : cyc i = y :=
                    (dif_pos ha1).trans ((congrArg p (Fin.ext hi2)).trans hplast)
                  have hc2 : cyc ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = v₀ :=
                    dif_neg (by change ¬ ((i.1 + 1) % (k + 3) < ℓ + 1); omega)
                  rw [hc1, hc2]
                  exact hvy.symm
                · have hi3 : i.1 = ℓ + 1 := by have := i.2; omega
                  have ha1 : ¬ (i.1 < ℓ + 1) := by omega
                  have hmod : (i.1 + 1) % (k + 3) = 0 := by
                    have : i.1 + 1 = k + 3 := by omega
                    rw [this, Nat.mod_self]
                  have hc1 : cyc i = v₀ := dif_neg ha1
                  have hc2 : cyc ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = x := by
                    have hidx : (⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) =
                        ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
                    rw [hidx]
                    exact hp0
                  rw [hc1, hc2]
                  exact hvx
            have hb1V' : b₁ ∈ V' := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv0b1).symm, Finset.mem_univ _⟩
            have hb2V' : b₂ ∈ V' := Finset.mem_erase.mpr ⟨G.ne_of_adj hb2v0, Finset.mem_univ _⟩
            have hv0_nbrs : U.filter (G.Adj v₀) = {b₁, b₂} := by
              ext z
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hv0z
                by_contra hnz
                push Not at hnz
                have hzV' : z ∈ V' := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv0z).symm, Finset.mem_univ _⟩
                have hb1z : G.Adj b₁ z := hnbr_clique b₁ hb1V' z hzV' (Ne.symm hnz.1) hv0b1 hv0z
                have hb2z : G.Adj z b₂ := hnbr_clique z hzV' b₂ hb2V' hnz.2 hv0z hb2v0.symm
                obtain ⟨ft, _, hft_mem, hft_adj⟩ := exists_tri_emb G hb1b2 hb2z.symm hb1z.symm
                refine hV'_acyc 0 ft (fun i => ?_) hft_adj
                have hi := hft_mem i
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl | rfl
                · exact hb1V'
                · exact hb2V'
                · exact hzV'
              · rintro (rfl | rfl)
                · exact hv0b1
                · exact hb2v0.symm
            have hv0_deg : (U.filter (G.Adj v₀)).card = 2 := by
              rw [hv0_nbrs, Finset.card_pair (G.ne_of_adj hb1b2)]
            have hEU_eq : ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card = n := by
              have he := edge_erase_eq G U (Finset.mem_univ v₀)
              change _ = EF + (U.filter (G.Adj v₀)).card at he
              omega
            have hb12_deg2 : (V'.filter (G.Adj b₁)).card = 2 ∨ (V'.filter (G.Adj b₂)).card = 2 := by
              by_contra hboth_le1
              push Not at hboth_le1
              have hd1 : (V'.filter (G.Adj b₁)).card ≤ 1 := by
                have := hle2 b₁ hb1V'; have := hboth_le1.1; omega
              have hd2 : (V'.filter (G.Adj b₂)).card ≤ 1 := by
                have := hle2 b₂ hb2V'; have := hboth_le1.2; omega
              have hb2_in1 : b₂ ∈ V'.filter (G.Adj b₁) := Finset.mem_filter.mpr ⟨hb2V', hb1b2⟩
              have hb1_in2 : b₁ ∈ V'.filter (G.Adj b₂) := Finset.mem_filter.mpr ⟨hb1V', hb1b2.symm⟩
              have hn1 : V'.filter (G.Adj b₁) = {b₂} := by
                apply Finset.Subset.antisymm
                · intro x hx
                  exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hd1 x hx b₂ hb2_in1)
                · exact Finset.singleton_subset_iff.mpr hb2_in1
              have hn2 : V'.filter (G.Adj b₂) = {b₁} := by
                apply Finset.Subset.antisymm
                · intro x hx
                  exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hd2 x hx b₁ hb1_in2)
                · exact Finset.singleton_subset_iff.mpr hb1_in2
              have hrem_pos : 0 < (V' \ {b₁, b₂}).card := by
                have := Finset.card_sdiff_add_card_inter V' ({b₁, b₂} : Finset (Fin n))
                have : (V' ∩ {b₁, b₂}).card ≤ ({b₁, b₂} : Finset (Fin n)).card :=
                  Finset.card_le_card Finset.inter_subset_right
                have : ({b₁, b₂} : Finset (Fin n)).card ≤ 2 := Finset.card_insert_le _ _
                omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
              obtain ⟨hzV', hzn⟩ := Finset.mem_sdiff.mp hz
              have hb1z_ne : b₁ ≠ z := fun h => hzn (by simp [h])
              obtain ⟨ℓ, p, hℓ1, hpV', hp0, hplast, hpAdj⟩ :=
                exists_path_of_edges_eq_pred G V' hV'_acyc hEF_pred hb1V' hzV' hb1z_ne
              have hall_b12 : ∀ m : ℕ, (hm : m < ℓ + 1) → p ⟨m, hm⟩ ∈ ({b₁, b₂} : Finset (Fin n)) := by
                intro m
                induction m with
                | zero =>
                  intro hm
                  have h0 : p ⟨0, hm⟩ = b₁ := hp0
                  rw [h0]; simp
                | succ m' ihm =>
                  intro hm
                  have hm' : m' < ℓ + 1 := by omega
                  have hprev := ihm hm'
                  have hadj := hpAdj ⟨m', by omega⟩
                  have hnextV' : p ⟨m' + 1, hm⟩ ∈ V' := hpV' ⟨m' + 1, hm⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hprev ⊢
                  rcases hprev with hp_eq | hp_eq
                  · have hmem : p ⟨m' + 1, hm⟩ ∈ V'.filter (G.Adj b₁) := by
                      rw [Finset.mem_filter]
                      exact ⟨hnextV', hp_eq ▸ hadj⟩
                    rw [hn1, Finset.mem_singleton] at hmem
                    exact Or.inr hmem
                  · have hmem : p ⟨m' + 1, hm⟩ ∈ V'.filter (G.Adj b₂) := by
                      rw [Finset.mem_filter]
                      exact ⟨hnextV', hp_eq ▸ hadj⟩
                    rw [hn2, Finset.mem_singleton] at hmem
                    exact Or.inl hmem
              have hlast_in := hall_b12 ℓ (Nat.lt_succ_self ℓ)
              change p (Fin.last ℓ) ∈ ({b₁, b₂} : Finset (Fin n)) at hlast_in
              rw [hplast] at hlast_in
              exact hzn hlast_in
            obtain ⟨c₀, hc₀V', hc₀v0, hc₀_degV'⟩ :
                ∃ c₀ ∈ V', G.Adj v₀ c₀ ∧ (V'.filter (G.Adj c₀)).card = 2 := by
              rcases hb12_deg2 with h1 | h2
              · exact ⟨b₁, hb1V', hv0b1, h1⟩
              · exact ⟨b₂, hb2V', hb2v0.symm, h2⟩
            have hc₀_degU : (U.filter (G.Adj c₀)).card = 3 := by
              have hsplit : U.filter (G.Adj c₀) = insert v₀ (V'.filter (G.Adj c₀)) := by
                ext x
                simp only [V', U, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
                  Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro hcx
                  by_cases hxv : x = v₀
                  · exact Or.inl hxv
                  · exact Or.inr ⟨hxv, hcx⟩
                · rintro (rfl | ⟨_, hcx⟩)
                  · exact hc₀v0.symm
                  · exact hcx
              rw [hsplit, Finset.card_insert_of_notMem (by simp [V']), hc₀_degV']
            have hsumV' := sum_deg_eq_two_mul_edges G V'
            change ∑ _ ∈ V', _ = 2 * EF at hsumV'
            have hcntV' := card_filter_eq_two_of_le_two (c := 2) V'
              (fun x => (V'.filter (G.Adj x)).card) hle2 (by rw [hsumV', hV'card, hEF2]; omega)
            rw [hV'card] at hcntV'
            set D2 := V'.filter (fun x => (V'.filter (G.Adj x)).card = 2)
            set Nc := insert c₀ (V'.filter (G.Adj c₀))
            have hNc_le : Nc.card ≤ 3 :=
              (Finset.card_insert_le c₀ (V'.filter (G.Adj c₀))).trans (by omega)
            have hdiff_pos : 0 < (D2 \ Nc).card := by
              have := Finset.card_sdiff_add_card_inter D2 Nc
              have : (D2 ∩ Nc).card ≤ Nc.card := Finset.card_le_card Finset.inter_subset_right
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
            obtain ⟨hwD2, hwnNc⟩ := Finset.mem_sdiff.mp hw
            obtain ⟨hwV', hw_degV'⟩ := Finset.mem_filter.mp hwD2
            have hcw_ne : c₀ ≠ w := fun h => hwnNc (Finset.mem_insert.mpr (Or.inl h.symm))
            have hncw : ¬ G.Adj c₀ w := fun h =>
              hwnNc (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwV', h⟩)))
            have hw_deg_er : 2 ≤ ((U.erase c₀).filter (G.Adj w)).card := by
              have hsub : V'.filter (G.Adj w) ⊆ (U.erase c₀).filter (G.Adj w) := by
                intro x hx
                rw [Finset.mem_filter] at hx ⊢
                refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hx.2⟩
                rintro rfl
                exact hncw hx.2.symm
              calc 2 = (V'.filter (G.Adj w)).card := hw_degV'.symm
                _ ≤ ((U.erase c₀).filter (G.Adj w)).card := Finset.card_le_card hsub
            have he1 := edge_erase_eq G U (Finset.mem_univ c₀)
            have he2 := edge_erase_eq G (U.erase c₀)
              (Finset.mem_erase.mpr ⟨hcw_ne.symm, Finset.mem_univ w⟩)
            exact ⟨c₀, w, hcw_ne, by omega⟩

lemma hasSaving_compl_of_not_two {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 8 ≤ n)
    (hnot2 : ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      2 ≤ (L.map Prod.snd).sum) :
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      n - 4 ≤ (L.map Prod.snd).sum := by
  classical
  obtain ⟨u, v, huv, hedges⟩ := two_del_of_not_saving_two G hn hnot2
  set B : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase u).erase v
  have hBcard : B.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    omega
  let P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hF_le : F.card ≤ n - 5 := (Finset.card_image_le).trans hedges
  refine ⟨[(B, n - 4)], by simp, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  dsimp only
  refine Or.inl ⟨by omega, by omega, F, by omega, fun a ha b hb hab hnGc => ?_⟩
  have hadj : G.Adj a b := by
    by_contra hnG
    exact hnGc ((G.compl_adj a b).mpr ⟨hab, hnG⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

/- ============================================================================
   SECTION 4: Final Nordhaus–Gaddum Assembly (`main`)
   ============================================================================ -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1807_06436_R1.H2 := by
  intro h1 h2 h3 h4 n G hn
  have hn1 : 1 ≤ n := by omega
  have hlow : ∀ K : SimpleGraph (Fin n),
      (¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L,
          ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
            ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
          ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
            ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
        2 ≤ (L.map Prod.snd).sum) →
      q K + q Kᶜ ≤ n + 2 := by
    intro K hnot2
    have hsav_c := hasSaving_compl_of_not_two K hn hnot2
    have hqc4 : q Kᶜ + (n - 4) ≤ n := q_add_saving_le_card h1 h2 Kᶜ hn1 (n - 4) hsav_c
    by_cases hqK : n ≤ q K + 1
    · exact h3 n K hn hqK
    · omega
  by_cases hG2 : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      2 ≤ (L.map Prod.snd).sum
  · by_cases hGc2 : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L,
          ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
            ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ F) ∨
          ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
            ∀ i : Fin (k + 3), Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
        2 ≤ (L.map Prod.snd).sum
    · obtain ⟨s, t, hs, ht, hst⟩ := h4 n G hn hG2 hGc2
      have hqG := q_add_saving_le_card h1 h2 G hn1 s hs
      have hqGc := q_add_saving_le_card h1 h2 Gᶜ hn1 t ht
      omega
    · have := hlow Gᶜ hGc2
      rw [compl_compl] at this
      omega
  · exact hlow G hG2

end OMA.R_arxiv_1807_06436_R1_H2_R1
