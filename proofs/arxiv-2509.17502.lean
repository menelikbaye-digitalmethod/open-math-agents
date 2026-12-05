import OMAStatements.S_arxiv_2509_17502
import Mathlib

open Filter Topology

def OMA.cadj (a b : Fin 16) : Prop :=
  a.val ^^^ b.val = 1 ∨ a.val ^^^ b.val = 2 ∨ a.val ^^^ b.val = 4 ∨
    a.val ^^^ b.val = 8 ∨ a.val ^^^ b.val = 15

instance OMA.cadjDec : DecidableRel OMA.cadj := fun a b =>
  inferInstanceAs (Decidable (a.val ^^^ b.val = 1 ∨ a.val ^^^ b.val = 2 ∨ a.val ^^^ b.val = 4 ∨
    a.val ^^^ b.val = 8 ∨ a.val ^^^ b.val = 15))

theorem OMA.cadj_symm : ∀ a b : Fin 16, OMA.cadj a b → OMA.cadj b a := by decide +kernel

theorem OMA.cadj_irrefl : ∀ a : Fin 16, ¬ OMA.cadj a a := by decide +kernel

def OMA.clebsch : SimpleGraph (Fin 16) :=
  { Adj := OMA.cadj, symm := ⟨OMA.cadj_symm⟩, loopless := ⟨OMA.cadj_irrefl⟩ }

instance OMA.clebschDec : DecidableRel OMA.clebsch.Adj := fun a b =>
  inferInstanceAs (Decidable (OMA.cadj a b))

def OMA.dg (code : ℕ) (i : Fin 5) : Fin 16 :=
  ⟨(code / 16 ^ i.val) % 16, Nat.mod_lt _ (by norm_num)⟩

def OMA.mask (code : ℕ) : ℕ := ∑ x ∈ Finset.univ.image (OMA.dg code), 2 ^ x.val

def OMA.codes : List ℕ := [
  173328, 185616, 157968, 159248, 186640, 175632, 307984, 312080, 553744, 1012496, 574224, 1028880,
  289040, 290320, 309520, 314896, 554256, 1013008, 566544, 1037584, 568848, 577040, 1030416, 1038608,
  308000, 312096, 553760, 1012512, 574240, 1028896, 285216, 285984, 309792, 314656, 554528, 1013280,
  562720, 1041952, 564512, 576800, 1030688, 1042976, 554304, 1013056, 566592, 1037632, 554560, 1013312,
  562752, 1041984, 564032, 568128, 1039424, 1043520, 1030528, 1038720, 1030784, 1043072, 1039488, 1043584,
  369201, 381489, 614961, 942641, 643633, 959025, 346929, 347185, 371505, 384049, 616241, 943921,
  624433, 980785, 625713, 646193, 961329, 981809, 615505, 943185, 635985, 967761, 616273, 943953,
  624465, 980817, 625233, 637521, 970065, 982353, 960657, 968849, 961425, 981905, 970129, 982417,
  412466, 412722, 677682, 874290, 432946, 453682, 689970, 915250, 691250, 891698, 715826, 916274,
  676962, 873570, 701538, 902242, 677730, 874338, 690018, 915298, 690530, 702818, 904802, 917090,
  891042, 903330, 891810, 916386, 904866, 917154, 738675, 804211, 738931, 804467, 763251, 841075,
  759411, 845427, 759923, 764019, 843635, 847731, 821683, 821939, 842163, 846515, 843699, 847795,
  433492, 453204, 821076, 784212, 821844, 761172, 846420, 785748, 821092, 784228, 821604, 842084,
  765540, 786020, 821684, 821940, 842164, 846516, 843700, 847796, 890485, 714357, 890997, 903285,
  704373, 716661, 891045, 903333, 891813, 916389, 904869, 917157, 960630, 968822, 638838, 647030,
  960662, 968854, 961430, 981910, 970134, 982422, 1030535, 1038727, 1030791, 1043079, 1039495, 1043591]

def OMA.masks : List ℕ := [
  1063, 8231, 583, 16455, 8711, 17415, 2075, 4123, 395, 32907, 4363, 34827,
  595, 16467, 2579, 20499, 419, 32931, 1315, 40995, 17667, 20739, 35331, 41475,
  2077, 4125, 397, 32909, 4365, 34829, 1077, 8245, 3093, 12309, 453, 32965,
  837, 49221, 8965, 12549, 35845, 50181, 433, 32945, 1329, 41009, 465, 32977,
  849, 49233, 2833, 3345, 45073, 53265, 35585, 41729, 36097, 50433, 45313, 53505,
  1070, 8238, 590, 16462, 8718, 17422, 2106, 4154, 3114, 12330, 714, 16586,
  906, 49290, 4874, 12810, 19466, 51210, 626, 16498, 2610, 20530, 738, 16610,
  930, 49314, 1826, 3618, 28706, 57378, 18178, 21250, 19970, 51714, 29186, 57858,
  2140, 4188, 1196, 8364, 2636, 20556, 1420, 41100, 5388, 10764, 21516, 43020,
  1140, 8308, 3156, 12372, 1252, 8420, 1476, 41156, 1860, 3652, 28740, 57412,
  9988, 13572, 11780, 44036, 29700, 58372, 2232, 4280, 2264, 4312, 3240, 12456,
  2760, 20680, 2952, 3464, 45192, 53384, 6920, 7432, 14856, 23560, 47112, 55304,
  8816, 17520, 4528, 34992, 5424, 10800, 21552, 43056, 4560, 35024, 4944, 12880,
  19536, 51280, 6928, 7440, 14864, 23568, 47120, 55312, 8928, 17632, 9120, 12704,
  36000, 50336, 10016, 13600, 11808, 44064, 29728, 58400, 17856, 20928, 35520, 41664,
  18240, 21312, 20032, 51776, 29248, 57920, 35712, 41856, 36224, 50560, 45440, 53632]

theorem OMA.codes_good : ∀ code ∈ OMA.codes, Function.Injective (OMA.dg code) ∧
    ∀ i j : Fin 5, OMA.clebsch.Adj (OMA.dg code i) (OMA.dg code j) ↔ (i - j = 1 ∨ j - i = 1) := by
  decide +kernel

theorem OMA.masks_eq : OMA.codes.map OMA.mask = OMA.masks := by decide +kernel

theorem OMA.masks_nodup : OMA.masks.Nodup := by decide +kernel

theorem OMA.codes_card : OMA.codes.toFinset.card = 192 := by decide +kernel

def OMA.emb (t : ℕ) : Fin 16 × Fin t ↪ Fin (2 * (40 * t ^ 2)) where
  toFun x := ⟨x.1.val + 16 * x.2.val, by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have h3 : t ≤ t ^ 2 := Nat.le_self_pow (by norm_num) t
    generalize t ^ 2 = q at h3 ⊢
    omega⟩
  inj' := by
    intro x y h
    have h1 := x.1.isLt
    have h2 := y.1.isLt
    have h' : x.1.val + 16 * x.2.val = y.1.val + 16 * y.2.val := by
      simpa using congrArg Fin.val h
    apply Prod.ext
    · apply Fin.ext; omega
    · apply Fin.ext; omega

def OMA.blow (t : ℕ) : SimpleGraph (Fin 16 × Fin t) :=
  SimpleGraph.comap (Prod.fst : Fin 16 × Fin t → Fin 16) OMA.clebsch

def OMA.G (t : ℕ) : SimpleGraph (Fin (2 * (40 * t ^ 2))) :=
  (OMA.blow t).map (OMA.emb t)

theorem OMA.blow_edges (t : ℕ) : (OMA.blow t).edgeSet.ncard = 40 * t ^ 2 := by
  classical
  have h5 : ∀ a : Fin 16, (OMA.clebsch.neighborFinset a).card = 5 := by decide +kernel
  have hdeg : ∀ x : Fin 16 × Fin t, (OMA.blow t).degree x = 5 * t := by
    intro x
    have hn : (OMA.blow t).neighborFinset x =
        (OMA.clebsch.neighborFinset x.1) ×ˢ (Finset.univ : Finset (Fin t)) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_product, SimpleGraph.mem_neighborFinset]
      simp [OMA.blow]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_product, h5]
    simp
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (OMA.blow t)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hE : (OMA.blow t).edgeSet.ncard = (OMA.blow t).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hE]
  have h2 : 2 * (OMA.blow t).edgeFinset.card = 2 * (40 * t ^ 2) := by
    rw [← hsum]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2

theorem OMA.G_edges (t : ℕ) : (OMA.G t).edgeSet.ncard = 40 * t ^ 2 := by
  unfold OMA.G
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (OMA.emb t).sym2Map.injective]
  exact OMA.blow_edges t

theorem OMA.indIso {W : Type} [DecidableEq W] (G : SimpleGraph W) (ψ : Fin 5 → W)
    (hinj : Function.Injective ψ)
    (hadj : ∀ i j, G.Adj (ψ i) (ψ j) ↔ (i - j = 1 ∨ j - i = 1)) :
    Nonempty (G.induce ((Finset.univ.image ψ : Finset W) : Set W) ≃g
      SimpleGraph.cycleGraph 5) := by
  have hmem : ∀ i, ψ i ∈ ((Finset.univ.image ψ : Finset W) : Set W) := by
    intro i; simp
  let f : Fin 5 → ↥((Finset.univ.image ψ : Finset W) : Set W) := fun i => ⟨ψ i, hmem i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨w, hw⟩
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
      obtain ⟨i, rfl⟩ := hw
      exact ⟨i, rfl⟩
  let e : Fin 5 ≃ ↥((Finset.univ.image ψ : Finset W) : Set W) := Equiv.ofBijective f hf
  have iso : SimpleGraph.cycleGraph 5 ≃g
      G.induce ((Finset.univ.image ψ : Finset W) : Set W) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        show G.Adj (ψ a) (ψ b) ↔ (SimpleGraph.cycleGraph (3 + 2)).Adj a b
        rw [SimpleGraph.cycleGraph_adj, hadj] }
  exact ⟨iso.symm⟩

theorem OMA.count_ge (t : ℕ) :
    192 * t ^ 5 ≤ OMA.S_arxiv_2509_17502.inducedCycles (OMA.G t) 5 := by
  classical
  unfold OMA.S_arxiv_2509_17502.inducedCycles
  let ψ : ℕ → (Fin 5 → Fin t) → Fin 5 → Fin (2 * (40 * t ^ 2)) :=
    fun c g i => OMA.emb t (OMA.dg c i, g i)
  have hψinj : ∀ c ∈ OMA.codes, ∀ g, Function.Injective (ψ c g) := by
    intro c hc g i j h
    have h1 := (OMA.emb t).injective h
    exact (OMA.codes_good c hc).1 (congrArg Prod.fst h1)
  have hψadj : ∀ c ∈ OMA.codes, ∀ g, ∀ i j,
      (OMA.G t).Adj (ψ c g i) (ψ c g j) ↔ (i - j = 1 ∨ j - i = 1) := by
    intro c hc g i j
    rw [← (OMA.codes_good c hc).2 i j]
    show ((OMA.blow t).map (OMA.emb t)).Adj (OMA.emb t _) (OMA.emb t _) ↔ _
    rw [SimpleGraph.map_adj_apply]
    rfl
  let Φ : (↥OMA.codes.toFinset) × (Fin 5 → Fin t) →
      {S : Finset (Fin (2 * (40 * t ^ 2))) //
        Nonempty ((OMA.G t).induce (S : Set (Fin (2 * (40 * t ^ 2)))) ≃g
          SimpleGraph.cycleGraph 5)} :=
    fun p => ⟨Finset.univ.image (ψ p.1.1 p.2),
      OMA.indIso (OMA.G t) (ψ p.1.1 p.2) (hψinj _ (List.mem_toFinset.1 p.1.2) _)
        (hψadj _ (List.mem_toFinset.1 p.1.2) _)⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨c, hc⟩, g⟩ ⟨⟨c', hc'⟩, g'⟩ h
    have hS : Finset.univ.image (ψ c g) = Finset.univ.image (ψ c' g') :=
      congrArg Subtype.val h
    have hc1 := List.mem_toFinset.1 hc
    have hc1' := List.mem_toFinset.1 hc'
    let p1 : Fin (2 * (40 * t ^ 2)) → Fin 16 :=
      fun u => ⟨u.val % 16, Nat.mod_lt _ (by norm_num)⟩
    have hp : ∀ c g, (Finset.univ.image (ψ c g)).image p1 = Finset.univ.image (OMA.dg c) := by
      intro c g
      rw [Finset.image_image]
      congr 1
      funext i
      apply Fin.ext
      show ((OMA.dg c i).val + 16 * (g i).val) % 16 = (OMA.dg c i).val
      have := (OMA.dg c i).isLt
      omega
    have hmask : OMA.mask c = OMA.mask c' := by
      unfold OMA.mask
      rw [← hp c g, ← hp c' g', hS]
    have hcc : c = c' := by
      have hnd : (OMA.codes.map OMA.mask).Nodup := by
        rw [OMA.masks_eq]; exact OMA.masks_nodup
      exact List.inj_on_of_nodup_map hnd hc1 hc1' hmask
    subst hcc
    have hg : g = g' := by
      funext i
      have hi : ψ c g i ∈ Finset.univ.image (ψ c g') := by
        rw [← hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
      have h1 := (OMA.emb t).injective hj
      have h2 : OMA.dg c j = OMA.dg c i := congrArg Prod.fst h1
      have h3 : j = i := (OMA.codes_good c hc1).1 h2
      subst h3
      exact (congrArg Prod.snd h1).symm
    subst hg
    rfl
  have hcard := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, OMA.codes_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

theorem OMA.maxcount_ge (t : ℕ) :
    192 * t ^ 5 ≤ OMA.S_arxiv_2509_17502.maximumCycleCount 5 (40 * t ^ 2) := by
  unfold OMA.S_arxiv_2509_17502.maximumCycleCount
  have hbdd : BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin (2 * (40 * t ^ 2))),
      G.edgeSet.ncard = 40 * t ^ 2 ∧ c = OMA.S_arxiv_2509_17502.inducedCycles G 5} := by
    refine ⟨Nat.card (Finset (Fin (2 * (40 * t ^ 2)))), ?_⟩
    rintro c ⟨G, -, rfl⟩
    exact Finite.card_subtype_le _
  exact le_trans (OMA.count_ge t) (le_csSup hbdd ⟨OMA.G t, OMA.G_edges t, rfl⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_17502.main) := by
  intro h
  have h5 := h 5 (le_refl 5)
  have hev := (tendsto_order.1 h5).2 (21 / 20) (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have hm : M ≤ 40 * (M + 1) ^ 2 := by nlinarith
  have hlt := hM (40 * (M + 1) ^ 2) hm
  have hge := OMA.maxcount_ge (M + 1)
  have hgeR : (192 : ℝ) * ((M : ℝ) + 1) ^ 5 ≤
      (OMA.S_arxiv_2509_17502.maximumCycleCount 5 (40 * (M + 1) ^ 2) : ℝ) := by
    exact_mod_cast hge
  have hbase : (((40 * (M + 1) ^ 2 : ℕ) : ℝ)) / ((5 : ℕ) : ℝ) = 8 * ((M : ℝ) + 1) ^ 2 := by
    push_cast; ring
  have hexp : ((5 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
  rw [hbase, hexp] at hlt
  have hpos : (0 : ℝ) < 8 * ((M : ℝ) + 1) ^ 2 := by positivity
  have hy : (0 : ℝ) < (8 * ((M : ℝ) + 1) ^ 2) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  have hy2 : ((8 * ((M : ℝ) + 1) ^ 2) ^ ((5 : ℝ) / 2)) ^ 2 = (8 * ((M : ℝ) + 1) ^ 2) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
    norm_num
  rw [div_lt_iff₀ hy] at hlt
  have h1 : (192 : ℝ) * ((M : ℝ) + 1) ^ 5 <
      21 / 20 * (8 * ((M : ℝ) + 1) ^ 2) ^ ((5 : ℝ) / 2) := lt_of_le_of_lt hgeR hlt
  have h2 : ((192 : ℝ) * ((M : ℝ) + 1) ^ 5) ^ 2 <
      (21 / 20 * (8 * ((M : ℝ) + 1) ^ 2) ^ ((5 : ℝ) / 2)) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow (21 / 20 : ℝ) ((8 * ((M : ℝ) + 1) ^ 2) ^ ((5 : ℝ) / 2)) 2, hy2] at h2
  have ht10 : (0 : ℝ) < ((M : ℝ) + 1) ^ 10 := by positivity
  ring_nf at h2
  nlinarith [h2, ht10]
