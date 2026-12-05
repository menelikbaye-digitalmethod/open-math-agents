import FormalConjectures.ErdosProblems.«812»

open Finset SimpleGraph

namespace E812

def GR (v a b : ℕ) : Prop := ∀ G : SimpleGraph (Fin v), ¬(G.CliqueFree a ∧ Gᶜ.CliqueFree b)

noncomputable def R (a b : ℕ) : ℕ := sInf {v | GR v a b}

lemma key {v a : ℕ} {G : SimpleGraph (Fin v)} {c : Finset (Fin v) → Bool} {b : Bool}
    (h : ∀ x y, x ≠ y → (G.Adj x y ↔ c {x, y} = b)) {S : Finset (Fin v)} :
    G.IsNClique a S ↔ #S = a ∧ ∀ e ⊆ S, #e = 2 → c e = b := by
  rw [isNClique_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun hc e he h2 => ?_, fun hc x hx y hy hxy =>
    (h x y hxy).2 (hc _ (insert_subset hx (singleton_subset_iff.2 hy)) (card_pair hxy))⟩
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  exact (h x y hxy).1 (hc (he (by simp)) (he (by simp)) hxy)

noncomputable def cG {v : ℕ} (G : SimpleGraph (Fin v)) (e : Finset (Fin v)) : Bool := by
  classical exact decide (G.IsClique (e : Set (Fin v)))

lemma col {v : ℕ} (G : SimpleGraph (Fin v)) (b : Bool) :
    ∀ x y, x ≠ y → ((if b then G else Gᶜ).Adj x y ↔ cG G {x, y} = b) := by
  cases b <;> simp +contextual [cG, compl_adj]

lemma ne (a b : ℕ) : {v | GR v a b}.Nonempty := ⟨(b + a).choose b, fun G ⟨h1, h2⟩ => by
  obtain ⟨S, -, hS, h⟩ | ⟨S, -, hS, h⟩ :=
    Combinatorics.Diagonal.hasRamseyProperty_choose b a (cG G) univ (by simp)
  · exact h2 S ((key (col G false)).2 ⟨hS, h⟩)
  · exact h1 S ((key (col G true)).2 ⟨hS, h⟩)⟩

lemma card_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ} (h1 : G.CliqueFree a)
    (h2 : Gᶜ.CliqueFree b) : Fintype.card V < R a b := by
  by_contra! h
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin V).symm.toEmbedding
  exact Nat.sInf_mem (ne a b) (G.comap e) ⟨h1.comap (Embedding.comap e G).isContained,
    h2.comap (Embedding.complEquiv (Embedding.comap e G)).isContained⟩

lemma rs (a b : ℕ) : R a b = R b a := congrArg sInf (Set.ext fun _ =>
  ⟨fun h G hG => h Gᶜ (by simpa [and_comm] using hG), fun h G hG => h Gᶜ (by simpa [and_comm] using hG)⟩)

lemma hyp (n : ℕ) : Combinatorics.hypergraphRamsey 2 n = R n n := by
  classical
  refine congrArg sInf (Set.ext fun v => ⟨fun h G hG => ?_, fun h c => ?_⟩)
  · obtain ⟨S, hS, b, hb⟩ := h (cG G)
    cases b
    · exact hG.2 S ((key (col G false)).2 ⟨hS, hb⟩)
    · exact hG.1 S ((key (col G true)).2 ⟨hS, hb⟩)
  · have := h (fromRel fun x y => c {x, y})
    simp only [CliqueFree, not_and_or, not_forall, not_not] at this
    obtain ⟨S, hS⟩ | ⟨S, hS⟩ := this
    · have := (key (c := c) (b := true) fun x y hxy => by simp [hxy, pair_comm]).1 hS
      exact ⟨S, this.1, true, this.2⟩
    · have := (key (c := c) (b := false) fun x y hxy => by simp [hxy, compl_adj, pair_comm]).1 hS
      exact ⟨S, this.1, false, this.2⟩

def addRedVertex {r : ℕ} (G : SimpleGraph (Fin r)) : SimpleGraph (Fin r ⊕ Fin 1) := (Gᶜ.sum ⊥)ᶜ

lemma red1 {r a : ℕ} {G : SimpleGraph (Fin r)} (hG : G.CliqueFree a) : (addRedVertex G).CliqueFree (a + 1) := by
  intro S hS
  apply hG.mono (m := a) (n := #S.toLeft) ?_ S.toLeft ⟨fun x hx y hy hxy => ?_, rfl⟩
  · have := S.card_toLeft_add_card_toRight
    have : #S.toRight ≤ 1 := by simpa using card_le_univ S.toRight
    have := hS.card_eq
    omega
  · simpa [addRedVertex, compl_adj, hxy] using hS.isClique (mem_toLeft.1 hx) (mem_toLeft.1 hy) (by simpa using hxy)

lemma red2 {r t : ℕ} {G : SimpleGraph (Fin r)} (ht : 2 ≤ t) (hG : Gᶜ.CliqueFree t) :
    (addRedVertex G)ᶜ.CliqueFree t := by
  intro S hS
  have hr : S.toRight = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    have := card_le_card (show S ⊆ {.inr x} from fun y hy => mem_singleton.2 (by
      by_contra hne; cases y <;> simpa [addRedVertex] using hS.isClique hy (mem_toRight.1 hx) hne))
    rw [hS.card_eq, card_singleton] at this
    omega
  refine hG S.toLeft ⟨fun x hx y hy hxy => ?_, by simpa [hr, hS.card_eq] using S.card_toLeft_add_card_toRight⟩
  simpa [addRedVertex] using hS.isClique (mem_toLeft.1 hx) (mem_toLeft.1 hy) (by simpa using hxy)

lemma crit (k t : ℕ) (ht : 2 ≤ t) : ∃ (r : ℕ) (G : SimpleGraph (Fin r)) (i : Fin k ↪ Fin r),
    r + 1 = R (k + 2) t ∧ G.CliqueFree (k + 2) ∧ Gᶜ.CliqueFree t ∧ ∀ j z, j ≠ z → G.Adj (i j) (i z) := by
  have : 0 < R (k + 2) t := card_lt (V := Fin 0) (G := ⊥) (cliqueFree_of_card_lt (by simp))
    (cliqueFree_of_card_lt (by simp; omega))
  obtain ⟨G, hG, hGc⟩ : ∃ G : SimpleGraph (Fin (R (k + 2) t - 1)), G.CliqueFree (k + 2) ∧ Gᶜ.CliqueFree t := by
    simpa [GR] using Nat.notMem_of_lt_sInf (show R (k + 2) t - 1 < R (k + 2) t by omega)
  have hk : ¬G.CliqueFree k := fun h => by
    have := card_lt (a := k + 2) (red1 (h.mono (Nat.le_succ k))) (red2 ht hGc)
    simp at this
    omega
  exact ⟨_, G, (topEmbeddingOfNotCliqueFree hk).toEmbedding, by omega, hG, hGc, fun j z h =>
    (topEmbeddingOfNotCliqueFree hk).map_adj_iff.2 h⟩

def enlarged {k : ℕ} (G : SimpleGraph α) (i : Fin k ↪ α) :
    SimpleGraph (α ⊕ (Fin (k + 1) ⊕ Fin k)) where
  Adj a b := match a, b with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr (.inl b) => ∃ z : Fin k, a = i z ∧ b = z.castSucc
    | .inr (.inl b), .inl a => ∃ z : Fin k, a = i z ∧ b = z.castSucc
    | .inl a, .inr (.inr w) => G.Adj a (i w)
    | .inr (.inr w), .inl a => G.Adj a (i w)
    | .inr (.inl b), .inr (.inl c) => b ≠ c
    | .inr (.inr w), .inr (.inr z) => w ≠ z
    | .inr (.inl b), .inr (.inr w) => b ≠ w.castSucc
    | .inr (.inr w), .inr (.inl b) => b ≠ w.castSucc
  symm := ⟨by
    intro a b h
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    all_goals first | exact h | exact G.adj_symm h | exact Ne.symm h⟩
  loopless := ⟨by
    rintro (a | (b | w))
    · exact G.irrefl
    · exact fun h => h rfl
    · exact fun h => h rfl⟩

lemma enlarged_cliqueFree {k : ℕ} (G : SimpleGraph α) (i : Fin k ↪ α)
    (hi : ∀ j z, j ≠ z → G.Adj (i j) (i z)) (hG : G.CliqueFree (k + 2)) :
    (enlarged G i).CliqueFree (k + 2) := by
  classical
  intro s hs
  obtain ⟨hc, hsCard⟩ := hs
  let A := s.toLeft
  let B := s.toRight.toLeft
  let W := s.toRight.toRight
  have hCard : A.card + B.card + W.card = k + 2 := by
    have hA := card_toLeft_add_card_toRight (u := s)
    have hB := card_toLeft_add_card_toRight (u := s.toRight)
    dsimp [A, B, W]
    omega
  have memA {a : α} (ha : a ∈ A) : Sum.inl a ∈ s :=
    mem_toLeft.mp ha
  have memB {b : Fin (k + 1)} (hb : b ∈ B) : Sum.inr (Sum.inl b) ∈ s :=
    mem_toRight.mp (mem_toLeft.mp hb)
  have memW {w : Fin k} (hw : w ∈ W) : Sum.inr (Sum.inr w) ∈ s :=
    mem_toRight.mp (mem_toRight.mp hw)
  have hAB {a b} (ha : a ∈ A) (hb : b ∈ B) :
      ∃ z : Fin k, a = i z ∧ b = z.castSucc :=
    hc (memA ha) (memB hb) (by simp)
  have hAW {a w} (ha : a ∈ A) (hw : w ∈ W) : G.Adj a (i w) :=
    hc (memA ha) (memW hw) (by simp)
  have hBW {b w} (hb : b ∈ B) (hw : w ∈ W) : b ≠ w.castSucc :=
    hc (memB hb) (memW hw) (by simp)
  by_cases hAn : A.Nonempty
  · by_cases hBn : B.Nonempty
    · obtain ⟨a, ha⟩ := hAn
      obtain ⟨b, hb⟩ := hBn
      obtain ⟨z, haz, hbz⟩ := hAB ha hb
      have hAs : A ⊆ {a} := by
        intro a' ha'
        obtain ⟨j, haj, hbj⟩ := hAB ha' hb
        have hj : j = z := Fin.castSucc_injective _ (hbj.symm.trans hbz)
        exact mem_singleton.mpr ((haj.trans (congrArg i hj)).trans haz.symm)
      have hBs : B ⊆ {b} := by
        intro b' hb'
        obtain ⟨j, haj, hbj⟩ := hAB ha hb'
        have hj : j = z := i.injective (haj.symm.trans haz)
        exact mem_singleton.mpr ((hbj.trans (congrArg Fin.castSucc hj)).trans hbz.symm)
      have hAc : A.card ≤ 1 := by simpa using card_le_card hAs
      have hBc : B.card ≤ 1 := by simpa using card_le_card hBs
      have hz : z ∉ W := fun hw => hBW hb hw hbz
      have hWc := card_le_univ (insert z W)
      rw [card_insert_of_notMem hz, Fintype.card_fin] at hWc
      omega
    · have hBc : B.card = 0 :=
        card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hBn)
      have hDisj : Disjoint A (W.map i) := by
        apply Finset.disjoint_left.mpr
        intro a ha haw
        obtain ⟨w, hw, rfl⟩ := mem_map.mp haw
        exact G.irrefl (hAW ha hw)
      apply hG (A ∪ W.map i)
      refine ⟨?_, ?_⟩
      · intro x hx y hy hne
        rcases mem_union.mp hx with hx | hx
        · rcases mem_union.mp hy with hy | hy
          · exact hc (memA hx) (memA hy) (fun h => hne (Sum.inl.inj h))
          · obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
            exact hAW hx hw
        · obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
          rcases mem_union.mp hy with hy | hy
          · exact G.adj_symm (hAW hy hv)
          · obtain ⟨w, _, rfl⟩ := mem_map.mp hy
            exact hi v w (fun h => hne (congrArg i h))
      · rw [card_union_of_disjoint hDisj, card_map]
        omega
  · have hAc : A.card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hAn)
    have hDisj : Disjoint B (W.map Fin.castSuccEmb) := by
      apply Finset.disjoint_left.mpr
      intro b hb hbw
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hbw
      exact hBW hb hw rfl
    have hBWc := card_le_univ (B ∪ W.map Fin.castSuccEmb)
    rw [card_union_of_disjoint hDisj, card_map, Fintype.card_fin] at hBWc
    omega

lemma enlarged_compl_cliqueFree {k : ℕ} (G : SimpleGraph α)
    (i : Fin k ↪ α) {t : ℕ} (hG : Gᶜ.CliqueFree t) :
    (enlarged G i)ᶜ.CliqueFree (t + 1) := by
  classical
  intro S hS
  let A := S.toLeft
  let B := S.toRight.toLeft
  let W := S.toRight.toRight
  have hcard : A.card + B.card + W.card = t + 1 := by
    have h₁ := card_toLeft_add_card_toRight (u := S)
    have h₂ := card_toLeft_add_card_toRight (u := S.toRight)
    have h₃ := hS.card_eq
    dsimp [A, B, W]
    omega
  have memA {a : α} (ha : a ∈ A) : Sum.inl a ∈ S := by
    simpa [A] using ha
  have memB {b : Fin (k + 1)} (hb : b ∈ B) : Sum.inr (Sum.inl b) ∈ S := by
    simpa [B] using hb
  have memW {w : Fin k} (hw : w ∈ W) : Sum.inr (Sum.inr w) ∈ S := by
    simpa [W] using hw
  have hA : Gᶜ.IsClique (A : Set α) := by
    intro a ha a' ha' hne
    have h := hS.isClique (memA ha) (memA ha') (by simpa using hne)
    exact (compl_adj G a a').2 ⟨hne, h.2⟩
  have hB : B.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro b b' hb hb'
    by_contra hne
    have h := hS.isClique (memB hb) (memB hb') (by simpa using hne)
    exact h.2 hne
  have hW : W.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro w w' hw hw'
    by_contra hne
    have h := hS.isClique (memW hw) (memW hw') (by simpa using hne)
    exact h.2 hne
  have card_lt {U : Finset α} (hU : Gᶜ.IsClique (U : Set α)) : U.card < t := by
    by_contra! h
    exact hG.mono h U ⟨hU, rfl⟩
  have hAcard := card_lt hA
  have hBpos : 0 < B.card := by omega
  have hWpos : 0 < W.card := by omega
  obtain ⟨b, hb⟩ := card_pos.mp hBpos
  obtain ⟨w, hw⟩ := card_pos.mp hWpos
  have hbw : b = w.castSucc := by
    have h := hS.isClique (memB hb) (memW hw) (by simp)
    exact not_not.mp h.2
  have hnotmem : i w ∉ A := by
    intro hi
    have h := hS.isClique (memA hi) (memB hb) (by simp)
    exact h.2 ⟨w, rfl, hbw⟩
  have hinsert : Gᶜ.IsClique (↑(insert (i w) A) : Set α) := by
    rw [coe_insert]
    apply hA.insert
    intro a ha hne
    have h := hS.isClique (memA ha) (memW hw) (by simp)
    exact (compl_adj G (i w) a).2 ⟨hne, fun hadj ↦ h.2 (hadj.symm)⟩
  have hlarge := card_lt hinsert
  rw [card_insert_of_notMem hnotmem] at hlarge
  omega

end E812

open E812 in
theorem OMA.solution : type_of% @Erdos812.erdos_812.variants.lower_bound := by
  have step (k t) (ht : 2 ≤ t) : R (k + 2) t + (2 * k + 1) ≤ R (k + 2) (t + 1) := by
    obtain ⟨r, G, i, hr, hG, hGc, hi⟩ := crit k t ht
    have := card_lt (enlarged_cliqueFree G i hi hG) (enlarged_compl_cliqueFree G i hGc)
    simp at this
    omega
  intro n hn
  have h₁ := step (n - 2) n hn
  have h₂ := step (n - 1) n hn
  rw [show n - 2 + 2 = n by omega] at h₁
  rw [show n - 1 + 2 = n + 1 by omega, rs] at h₂
  rw [hyp, hyp]
  omega
