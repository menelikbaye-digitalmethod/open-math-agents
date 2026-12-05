import OMAStatements.S_arxiv_2401_10853

-- Reduction arxiv-2401.10853.R1 of Kovari-Sos-Turan theorem for hereditary families
-- Credit: @Corcholog
-- Proves Ramsey's theorem R(a, b) <= (a + b).choose a from scratch, settles s = 1, h <= 2,
-- all H containing K_{s,s} as a subgraph (with C = 1), and all connected stars K_{1, t}
-- (for arbitrary s >= 1 and t >= 2, via Ramsey degree bounding and a matching lower bound
-- on extremalNumber n H), and splits the remaining non-star connected bipartite graphs
-- (h >= 3, s >= 2, K_{s,s}-free H) into trees (H1) and non-trees (H2).

open SimpleGraph
open scoped Classical

namespace OMA.R_arxiv_2401_10853_R1

private lemma ramsey_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (m a b : ℕ), a + b = m →
      ∀ S : Finset V, (a + b).choose a ≤ S.card →
        (∃ K : Finset V, K ⊆ S ∧ K.card = a ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∨
        (∃ I : Finset V, I ⊆ S ∧ I.card = b ∧ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y) := by
  intro m
  induction m with
  | zero =>
    intro a b hab S _
    have ha : a = 0 := by omega
    subst ha
    left
    exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
  | succ m ih =>
    intro a b hab S hS
    cases a with
    | zero =>
      left
      exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
    | succ a =>
      cases b with
      | zero =>
        right
        exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
      | succ b =>
        have hpos : 0 < S.card := by
          have hc : 1 ≤ (a + 1 + (b + 1)).choose (a + 1) :=
            Nat.choose_pos (by omega)
          omega
        rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
        let N := (S.erase v).filter (fun u => G.Adj v u)
        let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
        have hsplit : N.card + M.card = S.card - 1 := by
          have hu : N ∪ M = S.erase v := by
            ext u; simp only [N, M, Finset.mem_union, Finset.mem_filter]; tauto
          have hd : Disjoint N M := by
            rw [Finset.disjoint_left]
            intro u huN huM
            exact (Finset.mem_filter.mp huM).2 (Finset.mem_filter.mp huN).2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem hv]
        have hpascal : (a + 1 + (b + 1)).choose (a + 1) =
            (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
          rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ,
            show a + (b + 1) = a + b + 1 by omega, show a + 1 + b = a + b + 1 by omega]
        by_cases hN : (a + (b + 1)).choose a ≤ N.card
        · rcases ih a (b + 1) (by omega) N hN with
            ⟨K, hKS, hKcard, hKclq⟩ | ⟨I, hIS, hIcard, hIind⟩
          · left
            have hvnotK : v ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKS h)).1).1 rfl
            refine ⟨insert v K, ?_, by rw [Finset.card_insert_of_notMem hvnotK, hKcard], ?_⟩
            · intro u hu
              simp only [Finset.mem_insert] at hu
              rcases hu with rfl | huK
              · exact hv
              · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hKS huK)).1).2
            · intro x hx y hy hne
              simp only [Finset.mem_insert] at hx hy
              rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp (hKS hyK)).2
              · exact ((Finset.mem_filter.mp (hKS hxK)).2).symm
              · exact hKclq x hxK y hyK hne
          · right
            refine ⟨I, fun u hu => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIS hu)).1).2,
              hIcard, hIind⟩
        · have hM : (a + 1 + b).choose (a + 1) ≤ M.card := by omega
          rcases ih (a + 1) b (by omega) M hM with
            ⟨K, hKS, hKcard, hKclq⟩ | ⟨I, hIS, hIcard, hIind⟩
          · left
            refine ⟨K, fun u hu => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKS hu)).1).2,
              hKcard, hKclq⟩
          · right
            have hvnotI : v ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIS h)).1).1 rfl
            refine ⟨insert v I, ?_, by rw [Finset.card_insert_of_notMem hvnotI, hIcard], ?_⟩
            · intro u hu
              simp only [Finset.mem_insert] at hu
              rcases hu with rfl | huI
              · exact hv
              · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hIS huI)).1).2
            · intro x hx y hy hne
              simp only [Finset.mem_insert] at hx hy
              rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp (hIS hyI)).2
              · exact fun h => (Finset.mem_filter.mp (hIS hxI)).2 h.symm
              · exact hIind x hxI y hyI hne

private lemma edgeSet_ncard_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma case_s_one {h : ℕ} (H : SimpleGraph (Fin h)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin 1) (Fin 1)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H := by
  refine ⟨1, by norm_num, fun n G hfree _ => ?_⟩
  have hnoedge : G.edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      intro hadj
      have hadj' : G.Adj u v := hadj
      have hne : u ≠ v := G.ne_of_adj hadj'
      let toF : Fin 1 ⊕ Fin 1 → Fin n := fun x => match x with | Sum.inl _ => u | Sum.inr _ => v
      let f : completeBipartiteGraph (Fin 1) (Fin 1) ↪g G :=
        { toFun := toF
          inj' := fun a b hab => by
            rcases a with a | a <;> rcases b with b | b
            · exact congrArg Sum.inl (Subsingleton.elim a b)
            · exact absurd hab hne
            · exact absurd hab.symm hne
            · exact congrArg Sum.inr (Subsingleton.elim a b)
          map_rel_iff' := by
            intro a b
            change G.Adj (toF a) (toF b) ↔ _
            rcases a with a | a <;> rcases b with b | b <;>
              simp [toF, completeBipartiteGraph, hadj', hadj'.symm] }
      exact hfree ⟨f.toCopy⟩
  rw [hnoedge, Set.ncard_empty]
  simp only [Nat.cast_zero, one_mul]
  exact Nat.cast_nonneg _

private lemma case_h_le_two {h : ℕ} (H : SimpleGraph (Fin h)) (hconn : H.Connected)
    (hle : h ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H := by
  refine ⟨1, by norm_num, fun n G _ hnoH => ?_⟩
  have hne : Nonempty (Fin h) := hconn.nonempty
  have hpos : 0 < h := Fintype.card_pos_iff.mpr hne |> fun hc => by simpa using hc
  have hnoedge : G.edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    induction e using Sym2.ind with
    | _ u v =>
      intro hadj
      have hadj' : G.Adj u v := hadj
      have hneuv : u ≠ v := G.ne_of_adj hadj'
      by_cases hh1 : h = 1
      · subst hh1
        refine hnoH ⟨{
          toFun := fun _ => u
          inj' := fun a b _ => Subsingleton.elim a b
          map_rel_iff' := by
            intro a b
            have : a = b := Subsingleton.elim a b
            subst this; simp }⟩
      · have hh2 : h = 2 := by omega
        subst hh2
        have hHadj : H.Adj 0 1 := by
          rcases hconn 0 1 with ⟨w⟩
          cases w with
          | @cons _ z _ hadj0 _ =>
            have hz : z = 1 := by
              fin_cases z
              · exact absurd hadj0 (H.loopless.irrefl 0)
              · rfl
            exact hz ▸ hadj0
        let toF : Fin 2 → Fin n := fun i => if i = 0 then u else v
        refine hnoH ⟨{
          toFun := toF
          inj' := fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp [toF] at hab ⊢
            · exact hneuv hab
            · exact hneuv hab.symm
          map_rel_iff' := by
            intro a b
            change G.Adj (toF a) (toF b) ↔ H.Adj a b
            fin_cases a <;> fin_cases b <;> simp [toF, hadj', hadj'.symm, hHadj, hHadj.symm] }⟩
  rw [hnoedge, Set.ncard_empty]
  simp only [Nat.cast_zero, one_mul]
  exact Nat.cast_nonneg _

private lemma case_not_kss_free {h s : ℕ} (H : SimpleGraph (Fin h))
    (hsub : ¬ (completeBipartiteGraph (Fin s) (Fin s)).Free H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H := by
  refine ⟨1, by norm_num, fun n G hfree _ => ?_⟩
  have hHfree : H.Free G := by
    rintro ⟨copyH⟩
    apply hfree
    have hcopy : Nonempty (SimpleGraph.Copy (completeBipartiteGraph (Fin s) (Fin s)) H) := by
      by_contra hnone
      exact hsub hnone
    rcases hcopy with ⟨copyK⟩
    exact ⟨copyH.comp copyK⟩
  rw [edgeSet_ncard_eq_card_edgeFinset, one_mul]
  exact_mod_cast (by simpa using SimpleGraph.card_edgeFinset_le_extremalNumber hHfree :
    G.edgeFinset.card ≤ extremalNumber n H)

private lemma case_star {h s : ℕ} (H : SimpleGraph (Fin h)) (hconn : H.Connected)
    (hh3 : 3 ≤ h) (hs : 0 < s)
    (hstar : ∃ v : Fin h, ∀ u w : Fin h, H.Adj u w → u = v ∨ w = v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free G →
        (¬ Nonempty (H ↪g G)) →
        (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H := by
  rcases hstar with ⟨v, hv⟩
  have hv_adj : ∀ u : Fin h, u ≠ v → H.Adj v u := by
    intro u huv
    rcases hconn u v with ⟨w⟩
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ z _ hadj _ =>
      rcases hv u z hadj with rfl | rfl
      · exact absurd rfl huv
      · exact hadj.symm
  let R : ℕ := (2 * s + (h - 1)).choose (2 * s)
  refine ⟨(2 * R + 1 : ℝ), by positivity, fun n G hfree hnoH => ?_⟩
  by_cases hn2 : n < 2
  · have hnoedge : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        omega
    rw [hnoedge, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity
  · have hdeg_lt : ∀ x : Fin n, G.degree x < R := by
      intro x
      by_contra hge
      have hcard : R ≤ (G.neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      rcases ramsey_bound G (2 * s + (h - 1)) (2 * s) (h - 1) rfl (G.neighborFinset x) hcard with
        ⟨K, hKS, hKcard, hKclq⟩ | ⟨I, hIS, hIcard, hIind⟩
      · let eK : Fin (2 * s) ≃ {u : Fin n // u ∈ K} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hKcard])).symm
        let f : completeBipartiteGraph (Fin s) (Fin s) →g G :=
          { toFun := fun p => match p with
              | Sum.inl i => (eK ⟨i.val, by omega⟩).1
              | Sum.inr j => (eK ⟨s + j.val, by omega⟩).1
            map_rel' := by
              intro a b hab
              rcases a with i | i <;> rcases b with j | j
              · simp [completeBipartiteGraph] at hab
              · refine hKclq _ (eK _).2 _ (eK _).2 (fun heq => ?_)
                have := eK.injective (Subtype.ext heq)
                have hval := congrArg Fin.val this
                simp at hval; omega
              · refine hKclq _ (eK _).2 _ (eK _).2 (fun heq => ?_)
                have := eK.injective (Subtype.ext heq)
                have hval := congrArg Fin.val this
                simp at hval; omega
              · simp [completeBipartiteGraph] at hab }
        have hfinj : Function.Injective f := by
          intro a b hab
          rcases a with i | i <;> rcases b with j | j
          · have hval := congrArg Fin.val (eK.injective (Subtype.ext hab))
            exact congrArg Sum.inl (Fin.ext (by simpa using hval))
          · have hval := congrArg Fin.val (eK.injective (Subtype.ext hab))
            simp at hval; omega
          · have hval := congrArg Fin.val (eK.injective (Subtype.ext hab))
            simp at hval; omega
          · have hval := congrArg Fin.val (eK.injective (Subtype.ext hab))
            exact congrArg Sum.inr (Fin.ext (by simp at hval; omega))
        exact hfree ⟨⟨f, hfinj⟩⟩
      · have hxnotI : x ∉ I := fun hxI =>
          G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (hIS hxI))
        let hv_rem : Finset (Fin h) := Finset.univ.erase v
        have hrem_card : hv_rem.card = h - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
        let eI : {u : Fin h // u ∈ hv_rem} ≃ {y : Fin n // y ∈ I} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrem_card])).trans
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])).symm
        let toF : Fin h → Fin n := fun u =>
          if hu : u = v then x else (eI ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩).1
        let f : H ↪g G :=
          { toFun := toF
            inj' := fun a b hab => by
              by_cases ha : a = v <;> by_cases hb : b = v
              · rw [ha, hb]
              · simp only [toF, ha, hb, ↓reduceDIte] at hab
                exact absurd (hab ▸ (eI _).2) hxnotI
              · simp only [toF, ha, hb, ↓reduceDIte] at hab
                exact absurd (hab.symm ▸ (eI _).2) hxnotI
              · simp only [toF, ha, hb, ↓reduceDIte] at hab
                exact Subtype.ext_iff.mp (eI.injective (Subtype.ext hab))
            map_rel_iff' := by
              intro a b
              change G.Adj (toF a) (toF b) ↔ H.Adj a b
              by_cases ha : a = v <;> by_cases hb : b = v
              · subst ha hb; simp
              · simp only [toF, ha, hb, ↓reduceDIte]
                have hadjG : G.Adj x (eI ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩).1 :=
                  (G.mem_neighborFinset x _).mp (hIS (eI _).2)
                have hadjH : H.Adj v b := hv_adj b hb
                simp [hadjG, hadjH]
              · simp only [toF, ha, hb, ↓reduceDIte]
                have hadjG : G.Adj (eI ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩).1 x :=
                  ((G.mem_neighborFinset x _).mp (hIS (eI _).2)).symm
                have hadjH : H.Adj a v := (hv_adj a ha).symm
                simp [hadjG, hadjH]
              · simp only [toF, ha, hb, ↓reduceDIte]
                have hnotH : ¬ H.Adj a b := fun h => (hv a b h).elim ha hb
                have hnotG : ¬ G.Adj (eI ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩).1
                    (eI ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩).1 := by
                  by_cases hab : a = b
                  · subst hab; exact G.loopless.irrefl _
                  · refine hIind _ (eI _).2 _ (eI _).2 (fun heq => ?_)
                    exact hab (Subtype.ext_iff.mp (eI.injective (Subtype.ext heq)))
                simp [hnotH, hnotG] }
        exact hnoH ⟨f⟩
    have hedges : 2 * G.edgeFinset.card ≤ n * R := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc ∑ x : Fin n, G.degree x ≤ ∑ _x : Fin n, R :=
            Finset.sum_le_sum (fun x _ => le_of_lt (hdeg_lt x))
        _ = n * R := by simp
    let M : SimpleGraph (Fin n) :=
      { Adj := fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩ }
    have hMfree : H.Free M := by
      rintro ⟨c⟩
      have hrem_card : (Finset.univ.erase v).card = h - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase v).card) with
        ⟨u₁, hu₁, u₂, hu₂, h12⟩
      have hu₁v : u₁ ≠ v := (Finset.mem_erase.mp hu₁).1
      have hu₂v : u₂ ≠ v := (Finset.mem_erase.mp hu₂).1
      have ha1 : M.Adj (c v) (c u₁) := c.toHom.map_rel (hv_adj u₁ hu₁v)
      have ha2 : M.Adj (c v) (c u₂) := c.toHom.map_rel (hv_adj u₂ hu₂v)
      have hneq1 : (c v).val ≠ (c u₁).val := fun h => ha1.2 (Fin.ext h)
      have hneq2 : (c v).val ≠ (c u₂).val := fun h => ha2.2 (Fin.ext h)
      have hneq12 : (c u₁).val ≠ (c u₂).val := fun h => h12 (c.injective (Fin.ext h))
      have hd1 : (c v).val / 2 = (c u₁).val / 2 := ha1.1
      have hd2 : (c v).val / 2 = (c u₂).val / 2 := ha2.1
      omega
    have hMcard : n / 2 ≤ M.edgeFinset.card := by
      let pairEdge : Fin (n / 2) → Sym2 (Fin n) := fun i =>
        s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
      have hinj : Function.Injective pairEdge := by
        intro i j hij
        simp only [pairEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h1; exact Fin.ext (by simp at this; omega)
        · have := congrArg Fin.val h1; simp at this; omega
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (n / 2))), pairEdge i ∈ M.edgeFinset := by
        intro i _
        rw [SimpleGraph.mem_edgeFinset]
        show M.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
        refine ⟨by simp; omega, fun h => by have := congrArg Fin.val h; simp at this⟩
      have hle := Finset.card_le_card_of_injOn pairEdge (fun i hi => hmaps i hi)
        (fun a _ b _ h => hinj h)
      simpa using hle
    have hex : n / 2 ≤ extremalNumber n H :=
      le_trans hMcard (by simpa using SimpleGraph.card_edgeFinset_le_extremalNumber hMfree)
    rw [edgeSet_ncard_eq_card_edgeFinset]
    have hleN : G.edgeFinset.card ≤ (2 * R + 1) * (n / 2) := by
      have hn : n ≤ 2 * (n / 2) + 1 := by omega
      have h3 : n ≤ 3 * (n / 2) := by omega
      nlinarith
    have hleEx : G.edgeFinset.card ≤ (2 * R + 1) * extremalNumber n H :=
      le_trans hleN (Nat.mul_le_mul_left _ hex)
    exact_mod_cast hleEx

def H1 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), 3 ≤ h → H.IsTree → H.Colorable 2 →
    (¬ ∃ v : Fin h, ∀ u w : Fin h, H.Adj u w → u = v ∨ w = v) →
    ∀ s : ℕ, 2 ≤ s → (completeBipartiteGraph (Fin s) (Fin s)).Free H →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (completeBipartiteGraph (Fin s) (Fin s)).Free G →
          (¬ Nonempty (H ↪g G)) →
          (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H

def H2 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), 3 ≤ h → H.Connected → ¬ H.IsTree → H.Colorable 2 →
    (¬ ∃ v : Fin h, ∀ u w : Fin h, H.Adj u w → u = v ∨ w = v) →
    ∀ s : ℕ, 2 ≤ s → (completeBipartiteGraph (Fin s) (Fin s)).Free H →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (completeBipartiteGraph (Fin s) (Fin s)).Free G →
          (¬ Nonempty (H ↪g G)) →
          (G.edgeSet.ncard : ℝ) ≤ C * extremalNumber n H

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_10853.main := by
  intro h1 h2 h H hconn hcol s hs
  by_cases hs1 : s = 1
  · subst hs1
    exact case_s_one H
  · by_cases hh2 : h ≤ 2
    · exact case_h_le_two H hconn hh2
    · by_cases hfreeH : (completeBipartiteGraph (Fin s) (Fin s)).Free H
      · by_cases hstar : ∃ v : Fin h, ∀ u w : Fin h, H.Adj u w → u = v ∨ w = v
        · exact case_star H hconn (by omega) hs hstar
        · by_cases htree : H.IsTree
          · exact h1 h H (by omega) htree hcol hstar s (by omega) hfreeH
          · exact h2 h H (by omega) hconn htree hcol hstar s (by omega) hfreeH
      · exact case_not_kss_free H hfreeH

end OMA.R_arxiv_2401_10853_R1
