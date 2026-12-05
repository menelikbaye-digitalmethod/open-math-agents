import OMAReductions.R_arxiv_1810_06660_R2

-- uses note #467048

namespace OMA.R_arxiv_1810_06660_R2_H2_R1

theorem small_parameters {n k ℓ μ d f g : ℕ}
    (hn : 16 ≤ n) (hk : 4 ≤ k) (hk' : k ≤ 5) (hℓ : ℓ + 1 ≤ k)
    (hμ : 1 ≤ μ) (hμ' : μ < k) (heven : Even n)
    (hparam : k * (k - ℓ - 1) = (n - k - 1) * μ)
    (hsq : ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2)
    (hfg : f + g = n - 1)
    (htrace : 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) +
      ((f : ℤ) - g) * (d : ℤ) = 0) :
    n = 16 ∧ k = 5 ∧ ℓ = 0 ∧ μ = 2 ∧ d = 4 ∧ f = 10 ∧ g = 5 := by
  have candidates : (n = 26 ∧ k = 5 ∧ ℓ = 0 ∧ μ = 1) ∨
      (n = 16 ∧ k = 5 ∧ ℓ = 0 ∧ μ = 2) ∨ (n = 16 ∧ k = 5 ∧ ℓ = 2 ∧ μ = 1) := by
    obtain ⟨half, hhalf⟩ := heven
    have hlmax : ℓ ≤ 4 := by omega
    have hmmax : μ ≤ 4 := by omega
    interval_cases k <;> interval_cases ℓ <;> interval_cases μ <;> omega
  rcases candidates with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    norm_num at hsq htrace hfg <;>
    have hdle : d ≤ 4 := by
      by_contra! hlarge
      have hfive : (5 : ℤ) ≤ d := by omega
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 5) hfive]
  all_goals interval_cases d <;> norm_num at * <;> omega

private theorem no_triangle {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 5 0 2) {left right vertex : Fin 16}
    (hl : G.Adj left right) (hr : G.Adj left vertex) : ¬ G.Adj right vertex := by
  intro hedge
  have hzero := hG.of_adj left right hl
  have hpos : 0 < Fintype.card (G.commonNeighbors left right) :=
    Fintype.card_pos_iff.mpr ⟨⟨vertex, hr, hedge⟩⟩
  omega

private theorem common_pair_injective {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 5 0 2) {root left right : Fin 16}
    (hl : left ≠ root) (hr : right ≠ root) (hnl : ¬ G.Adj root left)
    (heq : (G.commonNeighbors root left).toFinset = (G.commonNeighbors root right).toFinset) :
    left = right := by
  have hcard : (G.commonNeighbors root left).toFinset.card = 2 := by
    rw [Set.toFinset_card, hG.of_not_adj hl.symm hnl]
  obtain ⟨first, second, hne, hpair⟩ := Finset.card_eq_two.mp hcard
  have common {label : Fin 16} (hlabel : label ∈ ({first, second} : Finset (Fin 16))) :
      G.Adj root label ∧ G.Adj left label ∧ G.Adj right label := by
    have hlmem : label ∈ (G.commonNeighbors root left).toFinset := hpair.symm ▸ hlabel
    have hrmem : label ∈ (G.commonNeighbors root right).toFinset := heq ▸ hlmem
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hlmem hrmem
    exact ⟨hlmem.1, hlmem.2, hrmem.2⟩
  obtain ⟨haf, hlf, hrf⟩ := common (label := first) (by simp)
  obtain ⟨has, hls, hrs⟩ := common (label := second) (by simp)
  let witnesses := (G.commonNeighbors first second).toFinset
  have htwo : witnesses.card = 2 := by
    rw [Set.toFinset_card, hG.of_not_adj hne (no_triangle hG haf has)]
  have inside {vertex : Fin 16} (hf : G.Adj vertex first) (hs : G.Adj vertex second) : vertex ∈ witnesses :=
    Set.mem_toFinset.mpr ⟨hf.symm, hs.symm⟩
  have hsub : ({root, left} : Finset (Fin 16)) ⊆ witnesses := by
    intro vertex hvertex
    rcases Finset.mem_insert.mp hvertex with rfl | hleft
    · exact inside haf has
    · rw [Finset.mem_singleton.mp hleft]; exact inside hlf hls
  have hall := Finset.eq_of_subset_of_card_le hsub (by rw [htwo, Finset.card_pair hl.symm])
  have hright := inside hrf hrs
  rw [← hall, Finset.mem_insert, Finset.mem_singleton] at hright
  exact (hright.resolve_left hr).symm

theorem clebsch_coordinates (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 5 0 2) (root : Fin 16) :
    ∃ signature : Fin 16 → Finset (Fin 16), (∀ vertex, signature vertex ⊆ G.neighborFinset root) ∧
      Function.Injective signature ∧ ∀ left right, G.Adj left right →
        ((G.neighborFinset root).filter fun label => label ∈ signature left ↔ label ∈ signature right).card = 1 := by
  let signature (vertex : Fin 16) : Finset (Fin 16) :=
    if vertex = root then ∅ else if G.Adj root vertex then (G.neighborFinset root).erase vertex
    else (G.commonNeighbors root vertex).toFinset
  have signature_subset (vertex : Fin 16) : signature vertex ⊆ G.neighborFinset root := by
    by_cases heq : vertex = root
    · simp [signature, heq]
    by_cases hadj : G.Adj root vertex
    · simpa [signature, heq, hadj] using (Finset.erase_subset vertex (G.neighborFinset root))
    intro label hlabel
    simp only [signature, heq, if_false, hadj, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hlabel
    exact (G.mem_neighborFinset root label).mpr hlabel.1
  have signature_card (vertex : Fin 16) :
      (signature vertex).card = if vertex = root then 0 else if G.Adj root vertex then 4 else 2 := by
    by_cases heq : vertex = root
    · simp [signature, heq]
    by_cases hadj : G.Adj root vertex
    · have hmem := (G.mem_neighborFinset root vertex).mpr hadj
      simp only [signature, if_neg heq, if_pos hadj, Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hG.regular root]
    · simp only [signature, if_neg heq, if_neg hadj, Set.toFinset_card, hG.of_not_adj (Ne.symm heq) hadj]
  have signature_injective : Function.Injective (signature) := by
    intro left right heq
    have hc := congrArg Finset.card heq
    rw [signature_card left, signature_card right] at hc
    by_cases hl : left = root <;> by_cases hr : right = root
    · exact hl.trans hr.symm
    · by_cases ha : G.Adj root right <;> simp [hl, hr, ha] at hc
    · by_cases ha : G.Adj root left <;> simp [hl, hr, ha] at hc
    · by_cases hal : G.Adj root left <;> by_cases har : G.Adj root right
      · by_contra hne
        have hmem : left ∈ signature right := by simp [signature, hr, har, hne, hal]
        rw [← heq] at hmem
        simp [signature, hl, hal] at hmem
      · simp [hl, hr, hal, har] at hc
      · simp [hl, hr, hal, har] at hc
      · apply common_pair_injective hG hl hr hal
        simpa only [signature, if_neg hl, if_neg hr, if_neg hal, if_neg har] using heq
  let agreement (left right : Fin 16) : Finset (Fin 16) :=
    (G.neighborFinset root).filter fun label => label ∈ signature left ↔ label ∈ signature right
  have agreement_comm (left right : Fin 16) : agreement left right = agreement right left := by
    ext label
    simp only [agreement, Finset.mem_filter]
    tauto
  have agreement_root {vertex : Fin 16} (hadj : G.Adj root vertex) : agreement root vertex = {vertex} := by
    ext label
    by_cases heq : label = vertex
    · subst label; simp [agreement, signature, hadj, hadj.ne']
    · simp [agreement, signature, hadj, hadj.ne', heq]
  have agreement_mixed {left right : Fin 16} (hal : G.Adj root left) (hr : right ≠ root) (har : ¬ G.Adj root right) (edge : G.Adj left right) :
      (agreement left right).card = 1 := by
    have hleft : left ∈ signature right := by
      simp only [signature, if_neg hr, if_neg har, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
      exact ⟨hal, edge.symm⟩
    have hset : agreement left right = (signature right).erase left := by
      ext label
      simp only [agreement, Finset.mem_filter, Finset.mem_erase]
      by_cases hn : label ∈ G.neighborFinset root
      · by_cases heq : label = left
        · subst label
          have hnot : left ∉ signature left := by simp [signature, hal.ne', hal]
          simp [hleft, hnot]
        · have hmem : label ∈ signature left := by
            simp only [signature, if_neg hal.ne', if_pos hal, Finset.mem_erase]
            exact ⟨heq, hn⟩
          simp [heq, hn, hmem]
      · have hnot : label ∉ signature right := fun h => hn (signature_subset right h)
        simp [hn, hnot]
    rw [hset, Finset.card_erase_of_mem hleft, signature_card]
    simp [hr, har]
  have agreement_pairs {left right : Fin 16} (hl : left ≠ root) (hr : right ≠ root) (hal : ¬ G.Adj root left) (har : ¬ G.Adj root right) (edge : G.Adj left right) : (agreement left right).card = 1 := by
    have separate : Disjoint (signature left) (signature right) := by
      refine Finset.disjoint_left.mpr ?_
      intro label hmeml hmemr
      simp only [signature, if_neg hl, if_neg hal, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hmeml
      simp only [signature, if_neg hr, if_neg har, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hmemr
      exact no_triangle hG edge hmeml.2 hmemr.2
    have hset : agreement left right =
        G.neighborFinset root \ (signature left ∪ signature right) := by
      ext label
      simp only [agreement, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      have hnot : ¬ (label ∈ signature left ∧ label ∈ signature right) :=
        fun h => Finset.disjoint_left.mp separate h.1 h.2
      tauto
    have hsub := Finset.union_subset (signature_subset left) (signature_subset right)
    rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint separate,
      G.card_neighborFinset_eq_degree, hG.regular, signature_card, signature_card]
    simp [hl, hr, hal, har]
  have agreement_card {left right : Fin 16} (edge : G.Adj left right) :
      (agreement left right).card = 1 := by
    by_cases hl : left = root
    · subst left; rw [agreement_root edge]; simp
    by_cases hr : right = root
    · subst right; rw [agreement_comm, agreement_root edge.symm]; simp
    by_cases hal : G.Adj root left
    · have har : ¬ G.Adj root right := fun h => no_triangle hG hal h edge
      exact agreement_mixed hal hr har edge
    by_cases har : G.Adj root right
    · rw [agreement_comm]; exact agreement_mixed har hl hal edge.symm
    exact agreement_pairs hl hr hal har edge
  exact ⟨signature, signature_subset, signature_injective, fun _ _ hedge => agreement_card hedge⟩

theorem coloring_from_coordinates {Vertex : Type*} [DecidableEq Vertex] (G : SimpleGraph Vertex)
    (palette : Finset Vertex) {k : ℕ} (hk : 0 < k) (hpalette : palette.card = k)
    (signature : Vertex → Finset Vertex) (hsub : ∀ vertex, signature vertex ⊆ palette)
    (hinj : Function.Injective signature)
    (hedges : ∀ left right, G.Adj left right →
      (palette.filter fun label => label ∈ signature left ↔ label ∈ signature right).card = 1) :
    G.lineGraph.Colorable k := by
  classical
  let agreement (left right : Vertex) :=
    palette.filter fun label => label ∈ signature left ↔ label ∈ signature right
  let index : ↥palette ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe palette).trans hpalette)
  let paint (labels : Finset Vertex) : Fin k :=
    if witness : ∃ label : ↥palette, labels = {label.val} then index witness.choose else ⟨0, hk⟩
  have singleton {left right : Vertex} (edge : G.Adj left right) :
      ∃ label : ↥palette, agreement left right = {label.val} := by
    obtain ⟨label, hlabel⟩ : ∃ label, agreement left right = {label} := Finset.card_eq_one.mp (hedges _ _ edge)
    have hmem : label ∈ agreement left right := by simp [hlabel]
    exact ⟨⟨label, (Finset.mem_filter.mp hmem).1⟩, hlabel⟩
  apply OMA.R_arxiv_1810_06660_R2.lineGraph_colorable_of_symm_fn G k (fun left right => paint (agreement left right))
  · intro left right
    apply congrArg paint
    ext label
    simp only [agreement, Finset.mem_filter]; tauto
  · intro left right other hedge hother hne same
    have hr := singleton hedge
    have ho := singleton hother
    have hidx : index hr.choose = index ho.choose := by simpa only [paint, dif_pos hr, dif_pos ho] using same
    have heq : agreement left right = agreement left other := by rw [hr.choose_spec, ho.choose_spec, index.injective hidx]
    apply hne; apply hinj
    ext label
    by_cases hmem : label ∈ palette
    · have hiff : label ∈ agreement left right ↔ label ∈ agreement left other := by rw [heq]
      simp only [agreement, Finset.mem_filter, hmem, true_and] at hiff
      by_cases hleft : label ∈ signature left <;> tauto
    · exact iff_of_false (fun hm => hmem (hsub right hm)) (fun hm => hmem (hsub other hm))

theorem clebsch_colorable (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 16 5 0 2) : G.lineGraph.Colorable 5 := by
  obtain ⟨signature, hsub, hinj, hedges⟩ := clebsch_coordinates G hG 0
  exact coloring_from_coordinates G (G.neighborFinset 0) (by decide)
    ((G.card_neighborFinset_eq_degree 0).trans (hG.regular 0)) signature hsub hinj hedges

def H1 : Prop :=
  ∀ (n k ℓ d f g : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ 1 → 16 ≤ n → 6 ≤ k → 2 * k < n →
    0 < d → ((ℓ : ℤ) - 1) ^ 2 + 4 * ((k : ℤ) - 1) = (d : ℤ) ^ 2 →
    f + g = n - 1 → 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - 1) + ((f : ℤ) - g) * d = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

def H2 : Prop :=
  ∀ (n k ℓ μ d f g : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k ℓ μ → 16 ≤ n → 6 ≤ k → 2 * k < n → 2 ≤ μ → μ < k →
    0 < d → ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (d : ℤ) ^ 2 →
    f + g = n - 1 → 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - μ) + ((f : ℤ) - g) * d = 0 →
    G.Connected → Even n → G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2.H2 := by
  intro hone hmany n k ℓ μ d f g G inst hG hn hk hsparse hμ hμk hd hsq hfg htrace hconn heven
  by_cases hsmall : k ≤ 5
  · obtain ⟨hℓ, _, _⟩ := OMA.R_arxiv_1810_06660_R2.srg_spec_basic_param_bounds hG (by omega) (by omega)
    obtain ⟨rfl, rfl, rfl, rfl, _, _, _⟩ := small_parameters hn hk hsmall hℓ hμ hμk heven
      (hG.param_eq G (by omega)) hsq hfg htrace
    exact clebsch_colorable G hG
  by_cases hsingle : μ = 1
  · subst μ; exact hone n k ℓ d f g G hG hn (by omega) hsparse hd hsq hfg htrace hconn heven
  · exact hmany n k ℓ μ d f g G hG hn (by omega) hsparse (by omega) hμk hd hsq hfg htrace hconn heven

end OMA.R_arxiv_1810_06660_R2_H2_R1
