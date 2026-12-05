import OMAStatements.S_arxiv_2208_00117
import Mathlib

-- Lemma 4 of arXiv:2208.00117. An augmented independent set of order k contains an independent
-- set of size k (delete one endpoint of each induced edge). Conversely take a maximum independent
-- set S and a largest T containing S whose induced graph is a matching: the edges inside T
-- correspond to the vertices of T outside S, and a vertex outside T with at most one neighbour in
-- T would give either a larger T or a larger independent set.

namespace OMA.Proof_arxiv_2208_00117

open OMA.S_arxiv_2208_00117 Classical

variable {V : Type*}

lemma indep_insert (G : SimpleGraph V) (I : Finset V) (x : V) (hI : G.IsIndepSet (I : Set V))
    (hx : ∀ b ∈ I, ¬ G.Adj x b) : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact hx b hb hadj
  · exact hx a ha hadj.symm
  · exact hI ha hb hab hadj

lemma le_indepNum [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Finset V) (h : IsAugmentedIndepSet G k S) :
    k ≤ G.indepNum := by
  obtain ⟨r, hc, hr, -, -⟩ := h
  set E : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S} with hE
  have hfin : E.Finite := Set.toFinite E
  set I : Finset V := S \ hfin.toFinset.image (fun e => e.out.1) with hI
  have hind : G.IsIndepSet (I : Set V) := by
    intro a ha b hb hab hadj
    simp only [hI, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.coe_image,
      Set.mem_image, Set.Finite.coe_toFinset, not_exists, not_and] at ha hb
    have hmem : s(a, b) ∈ E :=
      ⟨hadj, by intro x hx; rcases Sym2.mem_iff.1 hx with rfl | rfl; exacts [ha.1, hb.1]⟩
    have hout : (s(a, b)).out.1 ∈ s(a, b) := Sym2.out_fst_mem _
    rcases Sym2.mem_iff.1 hout with h | h
    · exact ha.2 _ hmem h
    · exact hb.2 _ hmem h
  have hcard : k ≤ I.card := by
    have h1 : (hfin.toFinset.image (fun e => e.out.1)).card ≤ r := by
      calc _ ≤ hfin.toFinset.card := Finset.card_image_le
        _ = r := by rw [← hr, Set.ncard_eq_toFinset_card E hfin]
    have h2 : S.card - (hfin.toFinset.image (fun e => e.out.1)).card ≤ I.card :=
      Finset.le_card_sdiff (hfin.toFinset.image (fun e => e.out.1)) S
    omega
  exact hcard.trans hind.card_le_indepNum

lemma exists_aug [Fintype V] (G : SimpleGraph V) : ∃ S, IsAugmentedIndepSet G G.indepNum S := by
  obtain ⟨S, hS, hSc⟩ := G.exists_isNIndepSet_indepNum
  have hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ S.card :=
    fun I hI => hSc ▸ hI.card_le_indepNum
  have hnbr : ∀ x, x ∉ S → ∃ y ∈ S, G.Adj x y := by
    intro x hx
    by_contra hno
    push Not at hno
    have := hmax _ (indep_insert G S x hS hno)
    rw [Finset.card_insert_of_notMem hx] at this
    omega
  let P : Finset V → Prop := fun T =>
    S ⊆ T ∧ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, G.Adj a b → G.Adj a c → b = c
  have hPS : P S :=
    ⟨subset_rfl, fun a ha b hb c hc hab _ => absurd hab (hS ha hb (G.ne_of_adj hab))⟩
  obtain ⟨T, hT, hTmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter P) Finset.card ⟨S, by simp [hPS]⟩
  obtain ⟨hST, hTm⟩ : P T := (Finset.mem_filter.1 hT).2
  have hTbig : ∀ U, P U → U.card ≤ T.card := fun U h => hTmax U (by simp [h])
  refine ⟨T, (T \ S).card, ?_, ?_, hTm, ?_⟩
  · have := Finset.card_le_card hST
    rw [← hSc, Finset.card_sdiff_of_subset hST]
    omega
  · let φ : V → Sym2 V := fun x =>
      if h : ∃ y, y ∈ S ∧ G.Adj x y then s(x, h.choose) else s(x, x)
    have hφ : ∀ x, x ∉ S → ∃ y, y ∈ S ∧ G.Adj x y ∧ φ x = s(x, y) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hnbr x hx
      have h : ∃ y, y ∈ S ∧ G.Adj x y := ⟨y, hy, hxy⟩
      exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [φ, dif_pos h]⟩
    have himg : {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ T} =
        φ '' ((T \ S : Finset V) : Set V) := by
      ext e
      constructor
      · rintro ⟨he, hin⟩
        induction e using Sym2.ind with
        | _ a b =>
        have hab : G.Adj a b := he
        have haT : a ∈ T := hin a (Sym2.mem_mk_left a b)
        have hbT : b ∈ T := hin b (Sym2.mem_mk_right a b)
        by_cases haS : a ∈ S
        · have hbS : b ∉ S := fun hbS => hS haS hbS (G.ne_of_adj hab) hab
          obtain ⟨y, hy, hby, hφb⟩ := hφ b hbS
          have : a = y := hTm b hbT a haT y (hST hy) hab.symm hby
          exact ⟨b, by simp [hbT, hbS], by rw [hφb, ← this, Sym2.eq_swap]⟩
        · obtain ⟨y, hy, hay, hφa⟩ := hφ a haS
          have : b = y := hTm a haT b hbT y (hST hy) hab hay
          exact ⟨a, by simp [haT, haS], by rw [hφa, ← this]⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx
        obtain ⟨y, hy, hxy, hφx⟩ := hφ x hx.2
        rw [hφx]
        exact ⟨hxy, fun z hz => by rcases Sym2.mem_iff.1 hz with rfl | rfl; exacts [hx.1, hST hy]⟩
    rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro x hx y hy hxy
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hx hy
    obtain ⟨p, hp, -, h1⟩ := hφ x hx.2
    obtain ⟨q, hq, -, h2⟩ := hφ y hy.2
    rw [h1, h2, Sym2.eq_iff] at hxy
    rcases hxy with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (h ▸ hq) hx.2
  · intro v hvT
    by_contra hlt
    have hsub : ∀ a, a ∈ T → G.Adj v a → ∀ b, b ∈ T → G.Adj v b → a = b := by
      have h1 : {u : V | u ∈ T ∧ G.Adj v u}.ncard ≤ 1 := by omega
      rw [Set.ncard_le_one (Set.toFinite _)] at h1
      exact fun a ha hva b hb hvb => h1 a ⟨ha, hva⟩ b ⟨hb, hvb⟩
    by_cases hQ : ∀ a ∈ T, G.Adj v a → ∀ w ∈ T, ¬ G.Adj a w
    · have hP : P (insert v T) := by
        refine ⟨hST.trans (Finset.subset_insert v T), ?_⟩
        intro a ha b hb c hc hab hac
        simp only [Finset.mem_insert] at ha hb hc
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact absurd hab (G.irrefl)
          · rcases hc with rfl | hc
            · exact absurd hac (G.irrefl)
            · exact hsub b hb hab c hc hac
        · rcases hb with rfl | hb
          · rcases hc with rfl | hc
            · rfl
            · exact absurd hac (hQ a ha hab.symm c hc)
          · rcases hc with rfl | hc
            · exact absurd hab (hQ a ha hac.symm b hb)
            · exact hTm a ha b hb c hc hab hac
      have := hTbig _ hP
      rw [Finset.card_insert_of_notMem hvT] at this
      omega
    · push Not at hQ
      obtain ⟨u, huT, hvu, w, hwT, huw⟩ := hQ
      have hvS : v ∉ S := fun h => hvT (hST h)
      by_cases huS : u ∈ S
      · have hwS : w ∉ S := fun hwS => hS huS hwS (G.ne_of_adj huw) huw
        have h1 : G.IsIndepSet ((S.erase u : Finset V) : Set V) :=
          hS.mono (by simp)
        have h2 := indep_insert G (S.erase u) w h1 (by
          intro b hb hwb
          have hbe := Finset.mem_erase.1 hb
          exact hbe.1 (hTm w hwT b (hST hbe.2) u huT hwb huw.symm))
        have h3 := indep_insert G _ v h2 (by
          intro b hb hvb
          rcases Finset.mem_insert.1 hb with rfl | hb
          · have := hsub u huT hvu b hwT hvb
            exact G.irrefl (this ▸ huw)
          · have hbe := Finset.mem_erase.1 hb
            exact hbe.1 (hsub b (hST hbe.2) hvb u huT hvu))
        have := hmax _ h3
        have hwn : w ∉ S.erase u := fun h => hwS (Finset.mem_of_mem_erase h)
        have hvn : v ∉ insert w (S.erase u) := by
          intro h
          rcases Finset.mem_insert.1 h with rfl | h
          · exact hvT hwT
          · exact hvS (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hvn, Finset.card_insert_of_notMem hwn,
          Finset.card_erase_of_mem huS] at this
        have := Finset.card_pos.2 ⟨u, huS⟩
        omega
      · have h3 := indep_insert G S v hS (by
          intro b hb hvb
          exact huS (hsub b (hST hb) hvb u huT hvu ▸ hb))
        have := hmax _ h3
        rw [Finset.card_insert_of_notMem hvS] at this
        omega

end OMA.Proof_arxiv_2208_00117

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_00117.main := by
  intro V _ G k
  constructor
  · rintro rfl
    refine ⟨OMA.Proof_arxiv_2208_00117.exists_aug G, ?_⟩
    rintro j hk ⟨S, hS⟩
    have := OMA.Proof_arxiv_2208_00117.le_indepNum G j S hS
    omega
  · rintro ⟨⟨S, hS⟩, hno⟩
    have h1 := OMA.Proof_arxiv_2208_00117.le_indepNum G k S hS
    by_contra hne
    exact hno _ (by omega) (OMA.Proof_arxiv_2208_00117.exists_aug G)
