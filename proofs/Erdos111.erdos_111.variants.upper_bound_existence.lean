import FormalConjectures.ErdosProblems.«111»

/-! Shift-graph construction of Erdős–Hajnal–Szemerédi (1982) on `ω₁`-indexed beth blocks. -/

open Cardinal Ordinal Set Filter SimpleGraph Finset
open scoped Cardinal Ordinal

namespace OMA.E111

abbrev Level := (ω₁ : Ordinal.{0}).ToType
noncomputable def firstL : Level := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos _⟩
noncomputable def nextL (i : Level) : Level :=
  Ordinal.ToType.mk ⟨Order.succ i.toOrd.val,
    (Cardinal.isSuccLimit_omega 1).succ_lt (show i.toOrd.val < (ω₁ : Ordinal.{0}) from i.toOrd.property)⟩

lemma next_val (i : Level) : (nextL i).toOrd.val = Order.succ i.toOrd.val := by
  simp [nextL, Ordinal.ToType.toOrd]

abbrev Block (i : Level) := (ℶ_ i.toOrd.val).out
abbrev Domain := (i : Level) × Block i
abbrev Prefix (i : Level) := {d : Domain // d.1 ≤ i}

lemma level_mk : #Level = ℵ₁ := by rw [Cardinal.mk_toType, Ordinal.card_omega]

lemma block_le (i : Level) : ℶ_ i.toOrd.val ≤ #Domain := by
  rw [← Cardinal.mk_out (ℶ_ i.toOrd.val)]
  exact Cardinal.mk_le_of_injective (f := fun x : Block i => (⟨i, x⟩ : Domain))
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2

lemma aleph1_le_next (i : Level) : ℵ₁ ≤ ℶ_ (nextL i).toOrd.val := by
  rw [next_val]; exact (Cardinal.aleph_le_beth 1).trans (Cardinal.beth_le_beth.2 (by simp))

lemma prefix_sets_le (i : Level) : #(Set (Prefix i)) ≤ #Domain := by
  classical
  have hpref : #(Prefix i) ≤ ℶ_ (nextL i).toOrd.val := by
    let emb {j : Level} (hj : j ≤ i) : Block j ↪ Block i := Classical.choice <|
      (Cardinal.le_def _ _).1 <| by
        rw [Cardinal.mk_out, Cardinal.mk_out]
        exact Cardinal.beth_le_beth.2 (Ordinal.ToType.mk.symm.monotone hj)
    have hinj : Function.Injective (fun x : Prefix i => (x.1.1, emb x.2 x.1.2)) := by
      rintro ⟨⟨j, x⟩, hx⟩ ⟨⟨k, y⟩, hy⟩ eq
      obtain rfl : j = k := congrArg Prod.fst eq
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((emb hx).injective (congrArg Prod.snd eq))))
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    simp only [Cardinal.mk_prod, Cardinal.lift_id, level_mk, Cardinal.mk_out]
    exact (mul_le_mul' (aleph1_le_next i)
      (Cardinal.beth_le_beth.2 (by rw [next_val]; exact Order.le_succ _))).trans
      (Cardinal.mul_eq_self (Cardinal.aleph0_le_beth _)).le
  rw [Cardinal.mk_set]
  calc (2 : Cardinal) ^ #(Prefix i) ≤ 2 ^ ℶ_ (nextL i).toOrd.val :=
        Cardinal.power_le_power_left two_ne_zero hpref
    _ = ℶ_ (nextL (nextL i)).toOrd.val := by rw [next_val (nextL i), Cardinal.beth_succ]
    _ ≤ _ := block_le _

abbrev Arc := {p : Set Domain × Set Domain // p.1 ≠ p.2}

noncomputable def piece (x y : Set Domain) (h : x ≠ y) : Domain :=
  Classical.choose (Classical.not_forall.1 (Set.ext_iff.not.1 h))

noncomputable def label (e : Arc) : Level := (piece e.1.1 e.1.2 e.2).1

noncomputable def graph : SimpleGraph Arc where
  Adj e f := (e.1.2 = f.1.1 ∨ f.1.2 = e.1.1) ∧ label e ≠ label f
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

lemma chromatic_graph : graph.chromaticCardinal = ℵ₁ := by
  classical
  let proper : graph.Coloring Level := SimpleGraph.Coloring.mk label fun h => h.2
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨Level, level_mk, ⟨proper⟩⟩)
    (le_csInf ⟨_, Level, rfl, ⟨proper⟩⟩ ?_)
  rintro _ ⟨C, rfl, ⟨c0⟩⟩
  by_contra! h
  have hC : #C ≤ ℵ₀ := by simpa [Cardinal.aleph_one_le_iff] using not_le.2 h
  obtain ⟨g⟩ := (Cardinal.le_def C ℕ).1 (by simpa using hC)
  let c : graph.Coloring ℕ := SimpleGraph.Coloring.mk (g ∘ c0) fun h he => c0.valid h (g.injective he)
  let pat (x : Set Domain) := {n : ℕ | ∃ e : Arc, e.1.2 = x ∧ c e = n}
  let chosen (x : Set Domain) (n : ℕ) : Level :=
    if h : n ∈ pat x then label (Classical.choose h) else firstL
  have hbd (x : Set Domain) : ∃ b : Level, ∀ n, chosen x n ≤ b := by
    refine ⟨Ordinal.ToType.mk ⟨⨆ n, (chosen x n).toOrd.val,
      Ordinal.iSup_lt_omega_one fun n => (chosen x n).toOrd.property⟩, fun n => ?_⟩
    apply Ordinal.ToType.mk.symm.le_iff_le.1
    rw [OrderIso.symm_apply_apply]
    exact le_ciSup Ordinal.bddAbove_of_small n
  choose cut hcut using hbd
  obtain ⟨e, he, hh⟩ : ∃ e : Arc, pat e.1.1 = pat e.1.2 ∧ cut e.1.1 < label e := by
    by_contra! no
    let enc (i : Level) : Set (Prefix i) ↪ Domain :=
      Classical.choice ((Cardinal.le_def _ _).1 (prefix_sets_le i))
    have hinj : Function.Injective (fun x : Set Domain =>
        (pat x, cut x, enc (cut x) (Subtype.val ⁻¹' x))) := fun x y eq => by
      by_contra ne
      have hp : pat x = pat y := congrArg Prod.fst eq
      have hc : cut x = cut y := congrArg (Prod.fst ∘ Prod.snd) eq
      have codes : enc (cut x) (Subtype.val ⁻¹' x) = enc (cut y) (Subtype.val ⁻¹' y) :=
        congrArg (Prod.snd ∘ Prod.snd) eq
      rw [← hc] at codes
      exact Classical.choose_spec (Classical.not_forall.1 (Set.ext_iff.not.1 ne))
        (Set.ext_iff.1 ((enc (cut x)).injective codes) ⟨piece x y ne, no ⟨(x, y), ne⟩ hp⟩)
    have hD : ℵ₁ ≤ #Domain := (aleph1_le_next firstL).trans (block_le _)
    have hN : #(Set ℕ) ≤ #Domain := by
      rw [Cardinal.mk_set, Cardinal.mk_nat]
      exact ((Cardinal.beth_one.symm.le.trans
        (Cardinal.beth_le_beth.2 (show 1 ≤ (nextL firstL).toOrd.val by rw [next_val]; simp))) : 𝔠 ≤ _).trans
        (block_le (nextL firstL))
    have hinf : ℵ₀ ≤ #Domain := aleph0_lt_aleph_one.le.trans hD
    apply (Cardinal.cantor #Domain).not_ge
    rw [← Cardinal.mk_set]
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    simp only [Cardinal.mk_prod, Cardinal.lift_id, level_mk]
    calc #(Set ℕ) * (ℵ₁ * #Domain) ≤ #Domain * (#Domain * #Domain) := by gcongr
      _ = #Domain := by rw [Cardinal.mul_eq_self hinf, Cardinal.mul_eq_self hinf]
  have hn : c e ∈ pat e.1.1 := he ▸ ⟨e, rfl, rfl⟩
  let a := Classical.choose hn
  have ha : a.1.2 = e.1.1 ∧ c a = c e := Classical.choose_spec hn
  have hlab : label a = label e := by_contra fun h => c.valid ⟨Or.inl ha.1, h⟩ ha.2
  have hl := hcut e.1.1 (c e)
  rw [show chosen e.1.1 (c e) = label a by simp [chosen, hn, a], hlab] at hl
  exact hh.not_ge hl

lemma deletion_bound (S : Set Arc) [Fintype S] :
    Erdos111.bipartiteDistance (graph.induce S) ≤ Fintype.card S * ((Fintype.card S).sqrt + 1) := by
  classical
  let n := Fintype.card S
  let t := n.sqrt + 1
  let head (a : S) := a.1.1.2
  let tail (a : S) := a.1.1.1
  let inc (x : Set Domain) := univ.filter fun a : S => head a = x
  let L := (Finset.univ.image head).filter fun x => t ≤ (inc x).card
  have heavy (x : Set Domain) : x ∈ L ↔ t ≤ (inc x).card :=
    ⟨fun hx => (mem_filter.1 hx).2, fun hx => mem_filter.2 ⟨by
      obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) hx)
      exact mem_image.2 ⟨a, mem_univ _, (mem_filter.1 ha).2⟩, hx⟩⟩
  have hLt : L.card ≤ t := by
    have hsum : L.card * t ≤ n := calc
      L.card * t = ∑ _ ∈ L, t := by simp
      _ ≤ ∑ x ∈ L, (inc x).card := sum_le_sum fun x hx => (heavy x).1 hx
      _ = (univ.filter fun a : S => head a ∈ L).card := sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ n := by simpa [n] using card_filter_le univ (fun a : S => head a ∈ L)
    have hsq : n < t * t := Nat.sqrt_lt.1 (Nat.lt_succ_self n.sqrt)
    by_contra! h; exact hsq.not_ge ((Nat.mul_le_mul_right t h.le).trans hsum)
  let color (a : S) : Fin 2 := if tail a ∈ L then 1 else 0
  let bad (b : S) := univ.filter fun a : S => head a = tail b ∧ color a = color b
  have bad_le (b : S) : (bad b).card ≤ t := by
    by_cases hb : tail b ∈ L
    · refine (card_le_card_of_injOn tail (t := L)
        (fun a ha => by simpa [color, hb] using (mem_filter.1 ha).2.2)
        (fun a ha d hd eq => Subtype.ext <| Subtype.ext <|
          Prod.ext eq ((mem_filter.1 ha).2.1.trans (mem_filter.1 hd).2.1.symm))).trans hLt
    · exact (Finset.card_le_card (show bad b ⊆ inc (tail b) from fun a ha =>
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩)).trans
        (lt_of_not_ge fun hc => hb ((heavy _).2 hc)).le
  let G := graph.induce S
  let H : SimpleGraph S :=
    { Adj := fun a b => G.Adj a b ∧ color a ≠ color b
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  let U := univ.biUnion fun b : S => (bad b).image fun a => s(a, b)
  have contains : G.edgeSet \ H.edgeSet ⊆ (U : Set (Sym2 S)) := fun p => by
    induction p using Sym2.inductionOn with
    | _ a b =>
      rintro ⟨hg, hh⟩
      have hc : color a = color b := by_contra fun h => hh ⟨hg, h⟩
      rcases (show graph.Adj a.1 b.1 from hg).1 with hd | hd
      · exact mem_biUnion.2 ⟨b, mem_univ _, mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, hd, hc⟩, rfl⟩⟩
      · exact mem_biUnion.2 ⟨a, mem_univ _, mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hd, hc.symm⟩, Sym2.eq_swap⟩⟩
  have hcnt : (G.edgeSet \ H.edgeSet).ncard ≤ n * t := calc
    _ ≤ (U : Set (Sym2 S)).ncard := Set.ncard_le_ncard contains
    _ = U.card := Set.ncard_coe_finset _
    _ ≤ ∑ b : S, ((bad b).image fun a => s(a, b)).card := card_biUnion_le
    _ ≤ ∑ _ : S, t := sum_le_sum fun b _ => card_image_le.trans (bad_le b)
    _ = n * t := by simp [n]
  refine le_trans ?_ hcnt
  exact Nat.sInf_le ⟨H, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk color fun h => h.2⟩, rfl⟩

lemma asymp : (fun n : ℕ => (Erdos111.hG graph n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbd : Erdos111.hG graph n ≤ n * (n.sqrt + 1) := csSup_le' fun k ⟨S, hS, hk⟩ => by
    let : Fintype S := (Set.finite_of_ncard_pos (show 0 < S.ncard by omega)).fintype
    simpa [Set.fintypeCard_eq_ncard, hS, hk] using deletion_bound S
  calc (Erdos111.hG graph n : ℝ) ≤ (n : ℝ) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hbd
    _ ≤ (n : ℝ) * (Real.sqrt n + Real.sqrt n) := by gcongr
    _ = 2 * ((n : ℝ) * Real.sqrt n) := by ring
    _ = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

end OMA.E111

theorem OMA.solution : type_of% @Erdos111.erdos_111.variants.upper_bound_existence :=
  ⟨OMA.E111.Arc, OMA.E111.graph, OMA.E111.chromatic_graph, OMA.E111.asymp⟩
