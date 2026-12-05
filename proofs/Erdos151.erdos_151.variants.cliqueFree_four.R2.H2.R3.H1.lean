import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3
import Mathlib.Logic.Equiv.Fin.Basic



open Finset SimpleGraph
open scoped Classical

namespace Erdos151RamseyQuarter

private def Witness (n cap : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
    ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap

private theorem Witness.upper {n cap : ℕ} (h : Witness n cap) : Erdos151.H n ≤ cap := by
  obtain ⟨G, hG, hcap⟩ := h
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun F _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa only [hs.card_eq] using hcap s hs.isIndepSet

private theorem Witness.weaken {n a b : ℕ} (h : Witness n a) (hab : a ≤ b) :
    Witness n b := by
  obtain ⟨G, hG, hcap⟩ := h
  exact ⟨G, hG, fun s hs => (hcap s hs).trans hab⟩

private theorem Witness.restrict {m n cap : ℕ} (h : Witness n cap) (hmn : m ≤ n) :
    Witness m cap := by
  obtain ⟨G, hG, hcap⟩ := h
  let e := Fin.castLEEmb hmn
  refine ⟨G.comap e, hG.comap (SimpleGraph.Embedding.comap e G).isContained, ?_⟩
  intro s hs
  have hind : G.IsIndepSet ((s.map e : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  simpa only [Finset.card_map] using hcap (s.map e) hind

private theorem sum_triangle_free {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (hG : G.CliqueFree 3) (hF : F.CliqueFree 3) : (G ⊕g F).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    simp_all only [SimpleGraph.sum, reduceCtorEq]
  · exact hG _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)
  · exact hF _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)

private theorem Witness.disjSum {m n a b : ℕ} (h : Witness m a) (h' : Witness n b) :
    Witness (m + n) (a + b) := by
  obtain ⟨G, hG, hcapG⟩ := h
  obtain ⟨F, hF, hcapF⟩ := h'
  let e := (finSumFinEquiv (m := m) (n := n)).symm.toEmbedding
  refine ⟨(G ⊕g F).comap e, (sum_triangle_free hG hF).comap
    (SimpleGraph.Embedding.comap e (G ⊕g F)).isContained, ?_⟩
  intro s hs
  let t := s.map e
  have hind : (G ⊕g F).IsIndepSet (t : Set (Fin m ⊕ Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  have hleft : G.IsIndepSet (t.toLeft : Set (Fin m)) := by
    intro x hx y hy hxy hxyG
    exact hind (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (fun h => hxy (Sum.inl.inj h)) (SimpleGraph.sum_adj_inl.mpr hxyG)
  have hright : F.IsIndepSet (t.toRight : Set (Fin n)) := by
    intro x hx y hy hxy hxyF
    exact hind (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
      (fun h => hxy (Sum.inr.inj h)) (SimpleGraph.sum_adj_inr.mpr hxyF)
  have ht := Finset.card_toLeft_add_card_toRight (u := t)
  have hc : t.card ≤ a + b := ht ▸ Nat.add_le_add (hcapG _ hleft) (hcapF _ hright)
  simpa only [t, Finset.card_map] using hc

private def edge (rows : Array Nat) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

private def valid (rows : Array Nat) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    !edge rows i i && (List.range n).all fun j =>
      (edge rows i j == edge rows j i) &&
      (!edge rows i j || (rows.getD i 0 &&& rows.getD j 0) == 0)


private def bounded (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, x :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun y => !adj x y)
      | _, _ => false

private theorem bounded_sound (adj : ℕ → ℕ → Bool) (fuel cap : ℕ) (xs : List ℕ)
    (s : Finset ℕ) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset ℕ} {ys : List ℕ} (incl : ∀ x ∈ t, x ∈ ys) :
      t.card ≤ ys.length := by
    exact (Finset.card_le_card (show t ⊆ ys.toFinset from fun _ hx => by simpa using incl _ hx)).trans
      ys.toFinset_card_le
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons x tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k + 1) tail = true ∧
            bounded adj fuel k (tail.filter fun y => !adj x y) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases hx : x ∈ s
        · have hsmall : (s.erase x).card ≤ k := by
            apply ih k _ (s.erase x) both.2
            · intro y hy
              obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (mem y hyS)).resolve_left hyx,
                by simp [ind x hx y hyS hyx.symm]⟩
            · intro y hy z hz hyz
              exact ind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
          have := Finset.card_erase_add_one hx
          omega
        · apply ih (k + 1) tail s both.1 _ ind
          intro y hy
          exact (List.mem_cons.mp (mem y hy)).resolve_left (fun he => hx (he ▸ hy))

private def laterNonneighbors (rows : Array Nat) (n i : ℕ) : List ℕ :=
  (List.range n).filter fun j => decide (i < j) && !edge rows i j

private theorem of_rows (rows : Array Nat) (n cap : ℕ) (hv : valid rows n = true)
    (checks : ∀ i : Fin n, bounded (edge rows) n cap (laterNonneighbors rows n i) = true) :
    Witness n (cap + 1) := by
  have hrow (i : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr i.isLt))
  have hpair (i j : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr j.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => edge rows i j = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by simpa [h] using (hrow i).1⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    change edge rows a b = true at hab
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      simpa [hab] using (hpair a b).2
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  · intro s hs
    let t := s.map ⟨Fin.val, Fin.val_injective⟩
    have hcards : t.card = s.card := Finset.card_map _
    by_cases ht : t.Nonempty
    · let i := t.min' ht
      have hi : i ∈ t := t.min'_mem ht
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hi
      change a.val = i at hea
      have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → edge rows x y = false := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact Bool.eq_false_iff.mpr (hs hu hv (fun h => hxy (congrArg Fin.val h)))
      have hsmall : (t.erase i).card ≤ cap := by
        apply bounded_sound (edge rows) n cap (laterNonneighbors rows n a)
          (t.erase i) (checks a)
        · intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : i < j := lt_of_le_of_ne (t.min'_le j hjt) hne.symm
          have hnot := hind i hi j hjt hne.symm
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hjt
          change i < b.val at hlt
          change edge rows i b.val = false at hnot
          exact List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, by simp [hea, hlt, hnot]⟩
        · intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have heq := Finset.card_erase_add_one hi
      omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [hempty, Finset.card_empty] at hcards
      omega

private theorem four : Witness 4 2 :=
  of_rows #[2, 1, 8, 4] 4 1 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsEight : Array Nat := #[146, 37, 74, 148, 41, 82, 164, 73]

private theorem eight : Witness 8 3 :=
  of_rows rowsEight 8 2 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsThirteen : Array Nat :=
  #[4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]

private theorem thirteen : Witness 13 4 :=
  of_rows rowsThirteen 13 3 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsThirtyFive : Array Nat := #[
  17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

private def rowsThirtyNine : Array Nat := #[
  8665465938, 17330931845, 138782314762, 2686722580, 347926446121, 17718973008,
  69831237793, 2223522114, 279323903620, 146298439976, 71408568577, 4336948738,
  283551803428, 154754240584, 1344545936, 17450993921, 70334452226, 2189762596,
  279257432136, 8725496976, 279259390468, 77448921128, 429775717440, 70351194241,
  139629695234, 9210824784, 154787909761, 35771654402, 71542292996, 38965150760,
  294347948100, 5654054024, 148714555664, 55870755329, 78454497314, 490297360384,
  51818595408, 38742794756, 35438989584]

private def rowsFortySix : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540, 10449924002822,
  2336533725960, 24192494355458, 45093264424970, 4975753728032, 17592465502241,
  35193129861209, 3588722130952, 2406256493336, 13489569792512, 1409026101349,
  8796519137544, 9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002, 35880727257152,
  18764796003590, 9346691629088, 2886226453632, 85966572176, 23125265743874,
  4832047173, 35356177082692, 4433520101520, 34383072644, 2336745464072,
  2214593249288, 13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265, 9758737433152, 2476074075264]

private def rowsFiftyTwo : Array Nat := #[
  44017215603840, 90164472848640, 4400659583488, 290293904098304, 582788038264832,
  1161177761715200, 2322356060299264, 145510543392769, 612571054082, 400508388356,
  148030347018793, 2328164340858896, 152729039667236, 6409199550530, 1128889273417740,
  658951196639496, 51267212673536, 384004989665312, 767460223486272, 1254544981889544,
  2509227402731776, 2854343191581186, 3141304720557190, 1990667412703237, 2990783296831502,
  3729685175607317, 2815033772425251, 1407941820317783, 1214995247464588, 175990923985232,
  2322306005476024, 141012368949621, 1649302045418, 291370667345360, 582741296950184,
  285873308455761, 290271623441056, 580543247899712, 1161086493702784, 2322172995532032,
  140750646585344, 17189688338, 34362600580, 1125977221959689, 2251954710282258,
  275439747105, 551133284418, 1408477097628800, 140849337991176, 154717683728,
  149808904421408, 18143140382784]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyFive : Witness 35 8 := by
  apply of_rows rowsThirtyFive 35 7 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyNine : Witness 39 9 := by
  apply of_rows rowsThirtyNine 39 8 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem fortySix : Witness 46 10 := by
  apply of_rows rowsFortySix 46 9 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem fiftyTwo : Witness 52 11 := by
  apply of_rows rowsFiftyTwo 52 10 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

private theorem base (n : ℕ) (hlo : 32 ≤ n) (hhi : n ≤ 63) : Witness n (n / 4) := by
  by_cases h35 : n ≤ 35
  · exact (thirtyFive.restrict h35).weaken (by omega)
  by_cases h39 : n ≤ 39
  · exact (thirtyNine.restrict h39).weaken (by omega)
  by_cases h46 : n ≤ 46
  · exact (fortySix.restrict h46).weaken (by omega)
  by_cases h52 : n ≤ 52
  · exact (fiftyTwo.restrict h52).weaken (by omega)
  by_cases h56 : n ≤ 56
  · exact ((fiftyTwo.disjSum four).restrict h56).weaken (by omega)
  by_cases h60 : n ≤ 60
  · exact ((fiftyTwo.disjSum eight).restrict h60).weaken (by omega)
  exact ((fiftyTwo.disjSum thirteen).restrict (by omega : n ≤ 65)).weaken (by omega)

private theorem quarter (n : ℕ) (hn : 32 ≤ n) : Witness n (n / 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 63
    · exact base n hn hsmall
    have hblock : Witness 32 8 := thirtyFive.restrict (by decide)
    have hrest : Witness (n - 32) ((n - 32) / 4) := ih (n - 32) (by omega) (by omega)
    exact ((hrest.disjSum hblock).restrict (by omega)).weaken (by omega)

private theorem copies_of_fiftyTwo (k : ℕ) : Witness (52 * k) (11 * k) := by
  induction k with
  | zero =>
    refine ⟨⊥, cliqueFree_bot (by decide), fun s _ => ?_⟩
    simpa using Finset.card_le_univ s
  | succ k ih =>
    simpa only [Nat.mul_succ] using ih.disjSum fiftyTwo


theorem bound_of_order (n : ℕ) (hn : 32 ≤ n) :
    4 * Erdos151.H n + 8 * ((n - 32) / 52) ≤ n := by
  let q := (n - 32) / 52
  let r := 32 + (n - 32) % 52
  have hr : 32 ≤ r := by dsimp [r]; omega
  have hnr : r + 52 * q = n := by dsimp [r, q]; omega
  have hH : Erdos151.H n ≤ r / 4 + 11 * q := by
    rw [← hnr]
    exact ((quarter r hr).disjSum (copies_of_fiftyTwo q)).upper
  change 4 * Erdos151.H n + 8 * q ≤ n
  omega

private theorem forty_le_of_threshold {n : ℕ} (hn : 10 ≤ Erdos151.H n) : 40 ≤ n := by
  by_contra! hsmall
  have hbad := (thirtyNine.restrict (m := n) (by omega)).upper
  omega

theorem bound (n : ℕ) (hn : 10 ≤ Erdos151.H n) : 4 * Erdos151.H n ≤ n := by
  have hbound := bound_of_order n ((by decide : 32 ≤ 40).trans (forty_le_of_threshold hn))
  omega


end Erdos151RamseyQuarter

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3.H1 := by
  exact Erdos151RamseyQuarter.bound
