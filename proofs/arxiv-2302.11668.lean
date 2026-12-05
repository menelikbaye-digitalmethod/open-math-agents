import OMAStatements.S_arxiv_2302_11668

/-!
# Fractional domatic number at least 7/3 when strictly greater than 2

We prove that for every finite simple graph `G`, if `2 < fdn G`, then `(7 : ℝ) / 3 ≤ fdn G`.
-/

namespace OMA.S_arxiv_2302_11668

section Core

open scoped BigOperators Classical Pointwise

/-- A graph is `Good` if for every nonnegative vertex weight `y`, there exists a dominating
set of total `y`-weight at most `(3 / 7)` of the total `y`-weight. -/
def Good {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ y : V → ℝ, (∀ v, 0 ≤ y v) →
    ∃ S : Finset V, IsDominating G S ∧ ∑ v ∈ S, y v ≤ (3 / 7 : ℝ) * ∑ v, y v

/-- Explicit characterization of a 4-cycle on `V`. -/
def IsC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d) ∧
    (∀ u v : V, G.Adj u v ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨
      (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
      (u = c ∧ v = d) ∨ (u = d ∧ v = c) ∨
      (u = d ∧ v = a) ∨ (u = a ∧ v = d))

/-! ## Step 1: Basic properties of `fdn` and Hahn-Banach duality -/

/-- The feasible set in the definition of `fdn` is independent of the `[DecidableEq V]` instance. -/
private def fdnSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Set ℝ :=
  {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, ¬ IsDominating G S → w S = 0) ∧
    (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S}

private lemma fdn_eq_sSup_fdnSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fdn G = sSup (fdnSet G) := rfl

private lemma fdnSet_nonempty {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (fdnSet G).Nonempty := by
  refine ⟨0, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => ?_, ?_⟩ <;> simp

lemma fdn_eq_zero_of_isEmpty {V : Type} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) : fdn G = 0 := by
  rw [fdn_eq_sSup_fdnSet]
  apply Real.sSup_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hmem : max B 0 + 1 ∈ fdnSet G := by
    refine ⟨fun S => if S = ∅ then max B 0 + 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro S
      by_cases hS : S = ∅
      · simp [hS]; linarith [le_max_right B 0]
      · simp [hS]
    · intro S hS
      exfalso; apply hS; intro v; exact isEmptyElim v
    · intro v; exact isEmptyElim v
    · simp [Finset.sum_ite_eq']
      intro h; exact absurd rfl h
  have hle := hB hmem
  linarith [le_max_left B 0]

lemma nonempty_of_two_lt_fdn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : 2 < fdn G) : Nonempty V := by
  by_contra hE
  have : IsEmpty V := not_nonempty_iff.mp hE
  rw [fdn_eq_zero_of_isEmpty G] at h
  linarith

lemma fdnSet_bddAbove {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : BddAbove (fdnSet G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro t ⟨w, hw0, hwdom, hcov, rfl⟩
  have hwempty : w ∅ = 0 := by
    apply hwdom
    intro hdom
    obtain ⟨v⟩ := ‹Nonempty V›
    rcases hdom v with hv | ⟨u, hu, _⟩
    · simp at hv
    · simp at hu
  have h1 : ∑ S : Finset V, w S ≤ ∑ S : Finset V, (S.card : ℝ) * w S := by
    refine Finset.sum_le_sum ?_
    intro S _
    by_cases hS : S = ∅
    · subst hS; simp [hwempty]
    · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hpos' : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
      calc w S = 1 * w S := (one_mul _).symm
        _ ≤ (S.card : ℝ) * w S := mul_le_mul_of_nonneg_right hpos' (hw0 S)
  have h2 : ∑ S : Finset V, (S.card : ℝ) * w S =
      ∑ v : V, ∑ S : Finset V, (if v ∈ S then w S else 0) := by
    have hterm : ∀ S : Finset V, (S.card : ℝ) * w S =
        ∑ v : V, (if v ∈ S then w S else 0) := by
      intro S
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, one_mul]
      simp [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hterm]
    exact Finset.sum_comm
  have h3 : ∑ v : V, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ (Fintype.card V : ℝ) := by
    calc ∑ v : V, ∑ S : Finset V, (if v ∈ S then w S else 0)
        ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => hcov v
      _ = (Fintype.card V : ℝ) := by simp
  linarith

lemma fdn_le_of_cover {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (A : Finset V) (c : ℝ) (hc : 0 < c)
    (hdom : ∀ S : Finset V, IsDominating G S → c ≤ ((S ∩ A).card : ℝ)) :
    fdn G ≤ (A.card : ℝ) / c := by
  rw [fdn_eq_sSup_fdnSet]
  apply csSup_le (fdnSet_nonempty G)
  rintro t ⟨w, hw0, hwdom, hcov, rfl⟩
  rw [le_div_iff₀ hc]
  have h1 : ∑ S : Finset V, w S * c ≤ ∑ S : Finset V, ((S ∩ A).card : ℝ) * w S := by
    refine Finset.sum_le_sum ?_
    intro S _
    by_cases hS : IsDominating G S
    · rw [mul_comm (w S) c]
      exact mul_le_mul_of_nonneg_right (hdom S hS) (hw0 S)
    · simp [hwdom S hS]
  have h2 : ∑ S : Finset V, ((S ∩ A).card : ℝ) * w S =
      ∑ v ∈ A, ∑ S : Finset V, (if v ∈ S then w S else 0) := by
    have hcard : ∀ S : Finset V, ((S ∩ A).card : ℝ) * w S =
        ∑ v ∈ A, (if v ∈ S then w S else 0) := by
      intro S
      rw [Finset.inter_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul,
        one_mul, Finset.sum_ite_mem, Finset.inter_comm]
    simp_rw [hcard]
    exact Finset.sum_comm
  have h3 : ∑ v ∈ A, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ (A.card : ℝ) := by
    calc ∑ v ∈ A, ∑ S : Finset V, (if v ∈ S then w S else 0)
        ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum fun v _ => hcov v
      _ = (A.card : ℝ) := by simp
  rw [← Finset.sum_mul] at h1
  linarith

lemma two_le_degree_of_two_lt_fdn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : 2 < fdn G) (v : V) : 2 ≤ G.degree v := by
  have : Nonempty V := nonempty_of_two_lt_fdn G h
  by_contra hlt
  have hle1 : G.degree v ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · have hfdn : fdn G ≤ 1 := by
      have := fdn_le_of_cover G {v} 1 one_pos (fun S hS => by
        rcases hS v with hv | ⟨u, _, hadj⟩
        · simp [hv]
        · have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
          have hcard : 0 < G.degree v := Finset.card_pos.mpr ⟨u, hmem⟩
          omega)
      simpa using this
    linarith
  · have hdeg1 : G.degree v = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
    have hadj_uv : G.Adj v u := by
      have : u ∈ G.neighborFinset v := by rw [hu]; simp
      exact (G.mem_neighborFinset v u).mp this
    have huv : u ≠ v := (G.ne_of_adj hadj_uv).symm
    have hfdn : fdn G ≤ 2 := by
      have hcard : ({v, u} : Finset V).card = 2 := Finset.card_pair huv.symm
      have := fdn_le_of_cover G {v, u} 1 one_pos (fun S hS => by
        rcases hS v with hv | ⟨w, hw, hadjw⟩
        · have hmem : v ∈ S ∩ {v, u} := Finset.mem_inter.mpr ⟨hv, by simp⟩
          have hpos' : 1 ≤ (S ∩ {v, u}).card := Finset.card_pos.mpr ⟨v, hmem⟩
          exact_mod_cast hpos'
        · have hwmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadjw.symm
          rw [hu, Finset.mem_singleton] at hwmem
          subst hwmem
          have hmem : w ∈ S ∩ {v, w} := Finset.mem_inter.mpr ⟨hw, by simp⟩
          have hpos' : 1 ≤ (S ∩ {v, w}).card := Finset.card_pos.mpr ⟨w, hmem⟩
          exact_mod_cast hpos')
      rw [hcard] at this
      norm_num at this
      exact this
    linarith

lemma not_isC4_component_of_two_lt_fdn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : 2 < fdn G) (C : G.ConnectedComponent) :
    ¬ IsC4 (G.induce C.supp) := by
  have : Nonempty V := nonempty_of_two_lt_fdn G h
  rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hadj⟩
  let A : Finset V := C.supp.toFinset
  have hAcard : A.card = 4 := by
    have hsupp : A = {a.1, b.1, c.1, d.1} := by
      ext x
      simp only [A, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hcov ⟨x, hx⟩ with h1 | h1 | h1 | h1
        · left; exact congrArg Subtype.val h1
        · right; left; exact congrArg Subtype.val h1
        · right; right; left; exact congrArg Subtype.val h1
        · right; right; right; exact congrArg Subtype.val h1
      · rintro (rfl | rfl | rfl | rfl) <;> exact Subtype.coe_prop _
    rw [hsupp]
    have hab' : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
    have hac' : a.1 ≠ c.1 := fun e => hac (Subtype.ext e)
    have had' : a.1 ≠ d.1 := fun e => had (Subtype.ext e)
    have hbc' : b.1 ≠ c.1 := fun e => hbc (Subtype.ext e)
    have hbd' : b.1 ≠ d.1 := fun e => hbd (Subtype.ext e)
    have hcd' : c.1 ≠ d.1 := fun e => hcd (Subtype.ext e)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab', hac', had', hbc', hbd', hcd']
  have hfdn : fdn G ≤ 2 := by
    have h2 : fdn G ≤ (A.card : ℝ) / 2 := by
      apply fdn_le_of_cover G A 2 (by norm_num)
      intro S hS
      suffices hle : 2 ≤ (S ∩ A).card by exact_mod_cast hle
      by_contra hlt
      have hle1 : (S ∩ A).card ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos (S ∩ A).card with h0 | h1
      · have h0' : S ∩ A = ∅ := Finset.card_eq_zero.mp h0
        rcases hS a.1 with ha | ⟨u, hu, hadj_ua⟩
        · have : a.1 ∈ S ∩ A := Finset.mem_inter.mpr ⟨ha, Set.mem_toFinset.mpr a.2⟩
          rw [h0'] at this; simp at this
        · have huC : u ∈ C.supp := by
            have hu_eq : G.connectedComponentMk u = G.connectedComponentMk a.1 :=
              SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj_ua .nil⟩
            rw [C.mem_supp_iff, hu_eq, ← C.mem_supp_iff]; exact a.2
          have : u ∈ S ∩ A := Finset.mem_inter.mpr ⟨hu, Set.mem_toFinset.mpr huC⟩
          rw [h0'] at this; simp at this
      · have hcard1 : (S ∩ A).card = 1 := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have hxS : x ∈ S := (Finset.mem_inter.mp (by rw [hx]; simp)).1
        have hxA : x ∈ C.supp := Set.mem_toFinset.mp (Finset.mem_inter.mp (by rw [hx]; simp)).2
        have honly : ∀ y ∈ S, y ∈ C.supp → y = x := by
          intro y hyS hyC
          have hy_int : y ∈ S ∩ A := Finset.mem_inter.mpr ⟨hyS, Set.mem_toFinset.mpr hyC⟩
          rw [hx, Finset.mem_singleton] at hy_int
          exact hy_int
        have hdom_C : ∀ z : C.supp, z.1 = x ∨ (G.induce C.supp).Adj ⟨x, hxA⟩ z := by
          intro z
          rcases hS z.1 with hz | ⟨u, hu, hadj_uz⟩
          · left; exact honly z.1 hz z.2
          · have huC : u ∈ C.supp := by
              have hu_eq : G.connectedComponentMk u = G.connectedComponentMk z.1 :=
                SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj_uz .nil⟩
              rw [C.mem_supp_iff, hu_eq, ← C.mem_supp_iff]; exact z.2
            obtain rfl := honly u hu huC
            right; exact hadj_uz
        rcases hcov ⟨x, hxA⟩ with hxa | hxb | hxc | hxd
        · rcases hdom_C c with hca | hca
          · exact hac (by rw [← hxa]; exact Subtype.ext hca.symm)
          · have h_ac : (G.induce C.supp).Adj a c := by rwa [← hxa]
            rw [hadj] at h_ac
            rcases h_ac with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              tauto
        · rcases hdom_C d with hdb | hdb
          · exact hbd (by rw [← hxb]; exact Subtype.ext hdb.symm)
          · have h_bd : (G.induce C.supp).Adj b d := by rwa [← hxb]
            rw [hadj] at h_bd
            rcases h_bd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              tauto
        · rcases hdom_C a with hac' | hac'
          · exact hac (by rw [← hxc]; exact Subtype.ext hac')
          · have h_ca : (G.induce C.supp).Adj c a := by rwa [← hxc]
            rw [hadj] at h_ca
            rcases h_ca with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              tauto
        · rcases hdom_C b with hbd' | hbd'
          · exact hbd (by rw [← hxd]; exact Subtype.ext hbd')
          · have h_db : (G.induce C.supp).Adj d b := by rwa [← hxd]
            rw [hadj] at h_db
            rcases h_db with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              tauto
    rw [hAcard] at h2
    norm_num at h2
    exact h2
  linarith

/-- Hahn-Banach duality: if `G` is `Good` on a nonempty vertex set, then `7/3 ≤ fdn G`. -/
lemma seven_thirds_le_fdn_of_good {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hgood : Good G) : (7 : ℝ) / 3 ≤ fdn G := by
  let ind : Finset V → (V → ℝ) := fun S v => if v ∈ S then 1 else 0
  let K : Set (V → ℝ) := convexHull ℝ (ind '' {S : Finset V | IsDominating G S})
  let Q : Set (V → ℝ) := {z : V → ℝ | ∀ v, 0 ≤ z v}
  let P : Set (V → ℝ) := K + Q
  have hK_fin : (ind '' {S : Finset V | IsDominating G S}).Finite := Set.toFinite _
  have hK_compact : IsCompact K := hK_fin.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hQ_closed : IsClosed Q := by
    have : Q = ⋂ v : V, {z : V → ℝ | 0 ≤ z v} := by ext z; simp [Q]
    rw [this]
    refine isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb _ v
    exact add_nonneg (mul_nonneg ha (hx v)) (mul_nonneg hb (hy v))
  have hP_closed : IsClosed P := hQ_closed.add_left_of_isCompact hK_compact
  have hP_conv : Convex ℝ P := hK_conv.add hQ_conv
  let target : V → ℝ := fun _ => (3 / 7 : ℝ)
  by_cases hmem : target ∈ P
  · rcases hmem with ⟨k, hk, z, hz, hkz⟩
    dsimp [K] at hk
    rw [convexHull_eq] at hk
    rcases hk with ⟨ι, t, w0, g, hw0, hsum, hg, rfl⟩
    let w : Finset V → ℝ := fun S => (7 / 3 : ℝ) * ∑ i ∈ t, (if g i = ind S then w0 i else 0)
    have hind_inj : Function.Injective ind := by
      intro S₁ S₂ hS
      ext v
      have := congr_fun hS v
      simp only [ind] at this
      split_ifs at this with h1 h2 <;> simp_all
    have hfdn_mem : (7 / 3 : ℝ) ∈ fdnSet G := by
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro S
        apply mul_nonneg (by norm_num)
        refine Finset.sum_nonneg fun i hi => ?_
        split_ifs
        · exact hw0 i hi
        · exact le_rfl
      · intro S hS
        simp only [w]
        suffices h0 : ∑ i ∈ t, (if g i = ind S then w0 i else 0) = 0 by simp [h0]
        refine Finset.sum_eq_zero fun i hi => ?_
        split_ifs with heq
        · exfalso
          rcases hg i hi with ⟨S', hS', hSg⟩
          have : S' = S := hind_inj (hSg.trans heq)
          subst this; exact hS hS'
        · rfl
      · intro v
        have hsum_v : ∑ S : Finset V, (if v ∈ S then w S else 0) =
            (7 / 3 : ℝ) * (t.centerMass w0 g) v := by
          simp only [w, Finset.centerMass, hsum, inv_one, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, one_mul]
          have hpull : ∀ S : Finset V,
              (if v ∈ S then 7 / 3 * ∑ i ∈ t, (if g i = ind S then w0 i else 0) else 0) =
              7 / 3 * (if v ∈ S then ∑ i ∈ t, (if g i = ind S then w0 i else 0) else 0) := by
            intro S; split_ifs <;> ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          have hswap : ∀ i ∈ t,
              ∑ S : Finset V, (if v ∈ S then if g i = ind S then w0 i else 0 else 0) =
                w0 i * (g i v) := by
            intro i hi
            rcases hg i hi with ⟨S₀, _, hS₀⟩
            rw [← hS₀]
            have hsingle : ∀ S : Finset V,
                (if v ∈ S then if ind S₀ = ind S then w0 i else 0 else 0) =
                (if S = S₀ then if v ∈ S₀ then w0 i else 0 else 0) := by
              intro S
              by_cases hSS : S = S₀
              · subst hSS; simp
              · have : ind S₀ ≠ ind S := fun e => hSS (hind_inj e.symm)
                simp [hSS, this]
            simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            simp only [ind]
            split_ifs <;> ring
          calc ∑ S : Finset V, (if v ∈ S then ∑ i ∈ t, (if g i = ind S then w0 i else 0) else 0)
              = ∑ S : Finset V, ∑ i ∈ t, (if v ∈ S then if g i = ind S then w0 i else 0 else 0) := by
                  refine Finset.sum_congr rfl fun S _ => ?_
                  split_ifs <;> simp
            _ = ∑ i ∈ t, ∑ S : Finset V, (if v ∈ S then if g i = ind S then w0 i else 0 else 0) :=
                  Finset.sum_comm
            _ = ∑ i ∈ t, w0 i * g i v := Finset.sum_congr rfl hswap
        rw [hsum_v]
        have hle : (t.centerMass w0 g) v ≤ 3 / 7 := by
          have := congr_fun hkz v
          have hzv : 0 ≤ z v := hz v
          simp only [Pi.add_apply, target] at this
          linarith
        linarith
      · have htot : ∑ S : Finset V, ∑ i ∈ t, (if g i = ind S then w0 i else 0) = 1 := by
          rw [Finset.sum_comm, ← hsum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rcases hg i hi with ⟨S₀, _, hS₀⟩
          rw [← hS₀]
          have hsingle : ∀ S : Finset V,
              (if ind S₀ = ind S then w0 i else 0) = (if S = S₀ then w0 i else 0) := by
            intro S
            by_cases hSS : S = S₀
            · subst hSS; simp
            · have : ind S₀ ≠ ind S := fun e => hSS (hind_inj e.symm)
              simp [hSS, this]
          simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        simp only [w, ← Finset.mul_sum, htot, mul_one]
    rw [fdn_eq_sSup_fdnSet]
    exact le_csSup (fdnSet_bddAbove G) hfdn_mem
  · exfalso
    obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed hP_conv hP_closed hmem
    let y : V → ℝ := fun v => f (Pi.single v 1)
    have hf_eq : ∀ x : V → ℝ, f x = ∑ v : V, x v * y v := by
      intro x
      have hx : x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
        ext w
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul, y]
    have hdom_univ : IsDominating G (Finset.univ : Finset V) := fun v => Or.inl (Finset.mem_univ v)
    have hones_K : (fun _ : V => (1 : ℝ)) ∈ K := by
      apply subset_convexHull ℝ _
      exact ⟨Finset.univ, hdom_univ, by ext v; simp [ind]⟩
    have hy_nonneg : ∀ v : V, 0 ≤ y v := by
      intro v
      by_contra hlt
      have hneg : y v < 0 := lt_of_not_ge hlt
      let t : ℝ := (|u - f (fun _ => 1)| + 1) / (-y v)
      have ht0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
      have ht_mem : (fun _ : V => (1 : ℝ)) + t • Pi.single v (1 : ℝ) ∈ P := by
        refine ⟨fun _ => 1, hones_K, t • Pi.single v 1, ?_, rfl⟩
        intro w
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · rw [mul_one]; exact ht0
        · simp
      have hlt_u := hfb _ ht_mem
      have hval : f ((fun _ : V => (1 : ℝ)) + t • Pi.single v (1 : ℝ)) =
          f (fun _ => 1) + t * y v := by
        simp [map_add, map_smul, smul_eq_mul, y]
      rw [hval] at hlt_u
      have hty : t * y v = -(|u - f (fun _ => 1)| + 1) := by
        dsimp [t]
        have hy0 : y v ≠ 0 := ne_of_lt hneg
        field_simp [hy0]
      rw [hty] at hlt_u
      linarith [le_abs_self (u - f (fun _ => 1)), neg_le_abs (u - f (fun _ => 1))]
    obtain ⟨S, hSdom, hSy⟩ := hgood y hy_nonneg
    have hS_K : ind S ∈ K := subset_convexHull ℝ _ ⟨S, hSdom, rfl⟩
    have hS_P : ind S ∈ P := ⟨ind S, hS_K, 0, fun _ => le_rfl, add_zero _⟩
    have h1 := hfb (ind S) hS_P
    have h2 : f (ind S) = ∑ v ∈ S, y v := by
      rw [hf_eq (ind S)]
      simp [ind]
    have h3 : f target = (3 / 7 : ℝ) * ∑ v : V, y v := by
      rw [hf_eq target]
      simp [target, Finset.mul_sum]
    linarith

/-! ## Step 2: `Good` combinators and the Master Reduction Lemma -/

lemma good_of_mono {V : Type} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    (hgood : Good H) : Good G := by
  intro y hy
  obtain ⟨S, hSdom, hSy⟩ := hgood y hy
  refine ⟨S, fun v => ?_, hSy⟩
  rcases hSdom v with hv | ⟨u, hu, hadj⟩
  · exact Or.inl hv
  · exact Or.inr ⟨u, hu, hHG hadj⟩

lemma good_of_equiv {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hgood : Good H) : Good G := by
  intro y hy
  let y' : W → ℝ := fun w => y (e.symm w)
  have hy' : ∀ w, 0 ≤ y' w := fun w => hy (e.symm w)
  obtain ⟨S', hS'dom, hS'y⟩ := hgood y' hy'
  refine ⟨S'.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
  · intro v
    rcases hS'dom (e v) with hv | ⟨u, hu, hadj⟩
    · left; exact Finset.mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩
    · right
      refine ⟨e.symm u, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
      · simpa using e.symm.map_rel_iff.mpr hadj
  · have hsum1 : ∑ v ∈ S'.map e.symm.toEquiv.toEmbedding, y v = ∑ w ∈ S', y' w := by
      rw [Finset.sum_map]
      rfl
    have hsum2 : ∑ w : W, y' w = ∑ v : V, y v :=
      Equiv.sum_comp e.symm.toEquiv y
    rw [hsum1, ← hsum2]
    exact hS'y

lemma good_of_components {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcomp : ∀ C : G.ConnectedComponent, Good (G.induce C.supp)) : Good G := by
  intro y hy
  have hchoice : ∀ C : G.ConnectedComponent,
      ∃ S : Finset C.supp, IsDominating (G.induce C.supp) S ∧
        ∑ x ∈ S, y x.1 ≤ (3 / 7 : ℝ) * ∑ x : C.supp, y x.1 :=
    fun C => hcomp C (fun x => y x.1) (fun x => hy x.1)
  choose S_comp hS_dom hS_sum using hchoice
  let S : Finset V := Finset.univ.biUnion fun C : G.ConnectedComponent =>
    (S_comp C).map (Function.Embedding.subtype _)
  refine ⟨S, ?_, ?_⟩
  · intro v
    let C := G.connectedComponentMk v
    have hvC : v ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_iff C v |>.mpr rfl
    rcases hS_dom C ⟨v, hvC⟩ with hv | ⟨u, hu, hadj⟩
    · left
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_map.mpr ⟨⟨v, hvC⟩, hv, rfl⟩⟩
    · right
      refine ⟨u.1, ?_, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
  · have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
        (fun C => (S_comp C).map (Function.Embedding.subtype _)) := by
      intro C₁ _ C₂ _ hne
      change Disjoint ((S_comp C₁).map _) ((S_comp C₂).map _)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_map.mp hv1 with ⟨x1, _, rfl⟩
      rcases Finset.mem_map.mp hv2 with ⟨x2, _, hx2⟩
      have h1 : G.connectedComponentMk x1.1 = C₁ := C₁.mem_supp_iff x1.1 |>.mp x1.2
      have hx2' : x2.1 = x1.1 := hx2
      have h2 : G.connectedComponentMk x1.1 = C₂ := C₂.mem_supp_iff x1.1 |>.mp (hx2' ▸ x2.2)
      exact hne (h1.symm.trans h2)
    have hsumS : ∑ v ∈ S, y v = ∑ C : G.ConnectedComponent, ∑ x ∈ S_comp C, y x.1 := by
      dsimp [S]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_map]
      rfl
    have hsumV : ∑ v : V, y v = ∑ C : G.ConnectedComponent, ∑ x : C.supp, y x.1 := by
      have hpart : (Finset.univ : Finset V) = Finset.univ.biUnion fun C : G.ConnectedComponent =>
          (Finset.univ : Finset C.supp).map (Function.Embedding.subtype _) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coe_subtype,
          Subtype.exists, true_and, true_iff]
        exact ⟨G.connectedComponentMk v, v, rfl, rfl⟩
      have hdisjV : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
          (fun C : G.ConnectedComponent =>
            (Finset.univ : Finset C.supp).map (Function.Embedding.subtype _)) := by
        intro C₁ _ C₂ _ hne
        change Disjoint ((Finset.univ : Finset C₁.supp).map _) ((Finset.univ : Finset C₂.supp).map _)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_map.mp hv1 with ⟨x1, _, rfl⟩
        rcases Finset.mem_map.mp hv2 with ⟨x2, _, hx2⟩
        have h1 : G.connectedComponentMk x1.1 = C₁ := C₁.mem_supp_iff x1.1 |>.mp x1.2
        have hx2' : x2.1 = x1.1 := hx2
        have h2 : G.connectedComponentMk x1.1 = C₂ := C₂.mem_supp_iff x1.1 |>.mp (hx2' ▸ x2.2)
        exact hne (h1.symm.trans h2)
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisjV]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_map]
      rfl
    rw [hsumS, hsumV, Finset.mul_sum]
    exact Finset.sum_le_sum fun C _ => hS_sum C

lemma good_of_finDist {V Ω : Type} [Fintype V] [Fintype Ω] (G : SimpleGraph V)
    (μ : Ω → ℝ) (D : Ω → Finset V)
    (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω : Ω, μ ω = 1)
    (hDdom : ∀ ω, 0 < μ ω → IsDominating G (D ω))
    (hcov : ∀ v : V, ∑ ω : Ω, (if v ∈ D ω then μ ω else 0) ≤ (3 / 7 : ℝ)) :
    Good G := by
  intro y hy
  have havg : ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) ≤ (3 / 7 : ℝ) * ∑ v : V, y v := by
    have hswap : ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) =
        ∑ v : V, y v * (∑ ω : Ω, (if v ∈ D ω then μ ω else 0)) := by
      have hterm : ∀ ω : Ω, μ ω * (∑ v ∈ D ω, y v) =
          ∑ v : V, y v * (if v ∈ D ω then μ ω else 0) := by
        intro ω
        rw [Finset.mul_sum]
        have hsub : ∑ v ∈ D ω, μ ω * y v = ∑ v : V, (if v ∈ D ω then μ ω * y v else 0) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsub]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm (3 / 7 : ℝ) (y v)]
    exact mul_le_mul_of_nonneg_left (hcov v) (hy v)
  by_contra hnone
  push Not at hnone
  have hgt : (3 / 7 : ℝ) * ∑ v : V, y v < ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) := by
    have hpos_ex : ∃ ω₀ : Ω, 0 < μ ω₀ := by
      by_contra hle0
      push Not at hle0
      have h0 : ∑ ω : Ω, μ ω ≤ 0 := Finset.sum_nonpos fun ω _ => hle0 ω
      linarith
    obtain ⟨ω₀, hω₀⟩ := hpos_ex
    have hterm_ge : ∀ ω : Ω, μ ω * ((3 / 7 : ℝ) * ∑ v : V, y v) ≤ μ ω * (∑ v ∈ D ω, y v) := by
      intro ω
      rcases lt_or_eq_of_le (hμ0 ω) with hpos | heq
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone (D ω) (hDdom ω hpos))) (hμ0 ω)
      · rw [← heq]; simp
    have hterm_gt : μ ω₀ * ((3 / 7 : ℝ) * ∑ v : V, y v) < μ ω₀ * (∑ v ∈ D ω₀, y v) :=
      mul_lt_mul_of_pos_left (hnone (D ω₀) (hDdom ω₀ hω₀)) hω₀
    have hsum_lt : ∑ ω : Ω, μ ω * ((3 / 7 : ℝ) * ∑ v : V, y v) <
        ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) :=
      Finset.sum_lt_sum (fun ω _ => hterm_ge ω) ⟨ω₀, Finset.mem_univ _, hterm_gt⟩
    rw [← Finset.sum_mul, hμ1, one_mul] at hsum_lt
    exact hsum_lt
  linarith

/-- Master Reduction Lemma: if `S_sub` attaches to the rest of `G` solely through `v ∉ S_sub`,
the remaining induced subgraph `G.induce {x | x ∉ S_sub}` is `Good`, and for every `y ≥ 0` we can
find `D_0, D_1 ⊆ S_sub` dominating `S_sub` (respectively without/with `v`) with
`4 * y(D_0) + 3 * y(D_1) ≤ 3 * y(S_sub)`, then `G` is `Good`. -/
lemma good_of_attachment {V : Type} [Fintype V] (G : SimpleGraph V)
    (S_sub : Finset V) (v : V) (hv : v ∉ S_sub)
    (_hattach : ∀ a ∈ S_sub, ∀ b ∉ S_sub, G.Adj a b → b = v)
    (hHgood : Good (G.induce {x : V | x ∉ S_sub}))
    (hlocal : ∀ y : V → ℝ, (∀ x, 0 ≤ y x) →
      ∃ D₀ D₁ : Finset V, D₀ ⊆ S_sub ∧ D₁ ⊆ S_sub ∧
        (∀ x ∈ S_sub, x ∈ D₀ ∨ ∃ u ∈ D₀, G.Adj u x) ∧
        (∀ x ∈ S_sub, x ∈ D₁ ∨ G.Adj v x ∨ ∃ u ∈ D₁, G.Adj u x) ∧
        4 * (∑ x ∈ D₀, y x) + 3 * (∑ x ∈ D₁, y x) ≤ 3 * (∑ x ∈ S_sub, y x)) :
    Good G := by
  intro y hy
  obtain ⟨D₀, D₁_raw, hD₀sub, hD₁raw_sub, hD₀dom, hD₁raw_dom, hineq_raw⟩ := hlocal y hy
  let D₁ : Finset V := if ∑ x ∈ D₁_raw, y x ≤ ∑ x ∈ D₀, y x then D₁_raw else D₀
  have hD₁sub : D₁ ⊆ S_sub := by
    dsimp [D₁]; split_ifs <;> assumption
  have hD₁dom : ∀ x ∈ S_sub, x ∈ D₁ ∨ G.Adj v x ∨ ∃ u ∈ D₁, G.Adj u x := by
    intro x hx
    dsimp [D₁]
    split_ifs
    · exact hD₁raw_dom x hx
    · rcases hD₀dom x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  let c₀ : ℝ := ∑ x ∈ D₀, y x
  let c₁ : ℝ := ∑ x ∈ D₁, y x
  have hc₁_le : c₁ ≤ c₀ := by
    dsimp [c₁, c₀, D₁]
    split_ifs with h
    · exact h
    · exact le_rfl
  have hineq : 4 * c₀ + 3 * c₁ ≤ 3 * ∑ x ∈ S_sub, y x := by
    dsimp [c₀, c₁, D₁]
    split_ifs with h
    · exact hineq_raw
    · have hgt : ∑ x ∈ D₀, y x < ∑ x ∈ D₁_raw, y x := lt_of_not_ge h
      linarith
  let Δ : ℝ := c₀ - c₁
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hc₁_le
  let α : ℝ := min (y v) Δ
  have hα0 : 0 ≤ α := le_min (hy v) hΔ0
  have hα_yv : α ≤ y v := min_le_left _ _
  have hα_Δ : α ≤ Δ := min_le_right _ _
  let H_type := {x : V | x ∉ S_sub}
  let vH : H_type := ⟨v, hv⟩
  let y₁ : H_type → ℝ := fun x => if x = vH then y v - α else y x.1
  have hy₁ : ∀ x, 0 ≤ y₁ x := by
    intro x; dsimp [y₁]; split_ifs
    · linarith
    · exact hy x.1
  obtain ⟨S₁, hS₁dom, hS₁sum⟩ := hHgood y₁ hy₁
  let D_pick : Finset V := if vH ∈ S₁ then D₁ else D₀
  let T₁ : Finset V := S₁.map (Function.Embedding.subtype _) ∪ D_pick
  have hT₁_dom : IsDominating G T₁ := by
    intro x
    by_cases hxS : x ∈ S_sub
    · by_cases hvS : vH ∈ S₁
      · have hdp : D_pick = D₁ := if_pos hvS
        rcases hD₁dom x hxS with hx1 | hadj | ⟨u, hu, hadj⟩
        · left; exact Finset.mem_union_right _ (hdp ▸ hx1)
        · right; refine ⟨v, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨vH, hvS, rfl⟩), hadj⟩
        · right; refine ⟨u, Finset.mem_union_right _ (hdp ▸ hu), hadj⟩
      · have hdp : D_pick = D₀ := if_neg hvS
        rcases hD₀dom x hxS with hx0 | ⟨u, hu, hadj⟩
        · left; exact Finset.mem_union_right _ (hdp ▸ hx0)
        · right; refine ⟨u, Finset.mem_union_right _ (hdp ▸ hu), hadj⟩
    · rcases hS₁dom ⟨x, hxS⟩ with hx1 | ⟨u, hu, hadj⟩
      · left; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x, hxS⟩, hx1, rfl⟩)
      · right; exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩), hadj⟩
  have hdisj₁ : Disjoint (S₁.map (Function.Embedding.subtype _)) D_pick := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
    have hsub : D_pick ⊆ S_sub := by dsimp [D_pick]; split_ifs <;> assumption
    exact u.2 (hsub hx2)
  have hT₁_sum : ∑ x ∈ T₁, y x ≤
      (3 / 7 : ℝ) * (∑ x : H_type, y x.1) + c₀ - (3 / 7 : ℝ) * α := by
    have hsplit : ∑ x ∈ T₁, y x = ∑ x ∈ S₁, y x.1 + ∑ x ∈ D_pick, y x := by
      exact (Finset.sum_union hdisj₁).trans (by rw [Finset.sum_map]; rfl)
    have hsum_y₁ : ∑ x : H_type, y₁ x = (∑ x : H_type, y x.1) - α := by
      have hterm : ∀ x : H_type, y₁ x = y x.1 - (if x = vH then α else 0) := by
        intro x; dsimp [y₁]; split_ifs with h
        · subst h; rfl
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hS₁_y : ∑ x ∈ S₁, y x.1 = ∑ x ∈ S₁, y₁ x + (if vH ∈ S₁ then α else 0) := by
      by_cases hvS : vH ∈ S₁
      · rw [if_pos hvS]
        have hterm : ∀ x ∈ S₁, y x.1 = y₁ x + (if x = vH then α else 0) := by
          intro x _; dsimp [y₁]; split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hvS]
      · rw [if_neg hvS, add_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp [y₁]
        have hne : x ≠ vH := fun h => hvS (h ▸ hx)
        rw [if_neg hne]
    rw [hsplit, hS₁_y]
    have hc_eq : (if vH ∈ S₁ then α else 0) + ∑ x ∈ D_pick, y x ≤ c₀ := by
      dsimp [D_pick]
      split_ifs
      · change α + c₁ ≤ c₀; linarith
      · change 0 + c₀ ≤ c₀; linarith
    linarith [hS₁sum, hsum_y₁]
  by_cases hyΔ : Δ ≤ y v
  · have hαeq : α = Δ := min_eq_right hyΔ
    refine ⟨T₁, hT₁_dom, ?_⟩
    have hpartV : ∑ x : V, y x = ∑ x : H_type, y x.1 + ∑ x ∈ S_sub, y x := by
      have h1 : ∑ x : H_type, y x.1 = ∑ x ∈ Finset.univ.filter (· ∉ S_sub), y x := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ S_sub)) (by simp [H_type])]
      rw [h1, add_comm]
      have hf := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_sub) y
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hf
      exact hf.symm
    have hineq' : 7 * c₀ - 3 * Δ ≤ 3 * ∑ x ∈ S_sub, y x := by
      dsimp [Δ]; linarith
    linarith
  · have hyv_lt : y v < Δ := lt_of_not_ge hyΔ
    have hαeq : α = y v := min_eq_left (le_of_lt hyv_lt)
    let y₂ : H_type → ℝ := fun x => if x = vH then 0 else y x.1
    have hy₂ : ∀ x, 0 ≤ y₂ x := by
      intro x; dsimp [y₂]; split_ifs
      · exact le_rfl
      · exact hy x.1
    obtain ⟨S₂, hS₂dom, hS₂sum⟩ := hHgood y₂ hy₂
    let S₂' : Finset H_type := S₂ ∪ {vH}
    let T₂ : Finset V := S₂'.map (Function.Embedding.subtype _) ∪ D₁
    have hT₂_dom : IsDominating G T₂ := by
      intro x
      by_cases hxS : x ∈ S_sub
      · rcases hD₁dom x hxS with hx1 | hadj | ⟨u, hu, hadj⟩
        · left; exact Finset.mem_union_right _ hx1
        · right
          refine ⟨v, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨vH, Finset.mem_union_right _ (Finset.mem_singleton_self vH), rfl⟩), hadj⟩
        · right; refine ⟨u, Finset.mem_union_right _ hu, hadj⟩
      · rcases hS₂dom ⟨x, hxS⟩ with hx2 | ⟨u, hu, hadj⟩
        · left; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x, hxS⟩, Finset.mem_union_left _ hx2, rfl⟩)
        · right; exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩), hadj⟩
    have hdisj₂ : Disjoint (S₂'.map (Function.Embedding.subtype _)) D₁ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
      exact u.2 (hD₁sub hx2)
    have hT₂_sum : ∑ x ∈ T₂, y x ≤
        (3 / 7 : ℝ) * (∑ x : H_type, y x.1) + (4 / 7 : ℝ) * y v + c₁ := by
      have hsplit : ∑ x ∈ T₂, y x = ∑ x ∈ S₂', y x.1 + ∑ x ∈ D₁, y x := by
        dsimp [T₂]
        rw [Finset.sum_union hdisj₂, Finset.sum_map]
        rfl
      have hsum_y₂ : ∑ x : H_type, y₂ x = (∑ x : H_type, y x.1) - y v := by
        have hterm : ∀ x : H_type, y₂ x = y x.1 - (if x = vH then y v else 0) := by
          intro x; dsimp [y₂]; split_ifs with h
          · subst h; simp [vH]
          · ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hS₂'_y : ∑ x ∈ S₂', y x.1 ≤ ∑ x ∈ S₂, y₂ x + y v := by
        have hsub : ∑ x ∈ S₂', y x.1 ≤ ∑ x ∈ S₂, y x.1 + y v := by
          dsimp [S₂']
          by_cases hv2 : vH ∈ S₂
          · rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv2)]
            linarith [hy v]
          · rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hv2), Finset.sum_singleton]
        have hS₂_le : ∑ x ∈ S₂, y x.1 ≤ ∑ x ∈ S₂, y₂ x + (if vH ∈ S₂ then y v else 0) := by
          have hterm : ∀ x ∈ S₂, y x.1 = y₂ x + (if x = vH then y v else 0) := by
            intro x _; dsimp [y₂]; split_ifs with h
            · subst h; simp [vH]
            · ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        by_cases hv2 : vH ∈ S₂
        · have hS₂'_eq : S₂' = S₂ := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv2)
          rw [hS₂'_eq]
          have : (if vH ∈ S₂ then y v else 0) = y v := if_pos hv2
          linarith
        · have hsum_eq : ∑ x ∈ S₂, y x.1 = ∑ x ∈ S₂, y₂ x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            dsimp [y₂]
            have hne : x ≠ vH := fun h => hv2 (h ▸ hx)
            rw [if_neg hne]
          linarith
      rw [hsplit]
      linarith [hS₂sum, hsum_y₂, hS₂'_y]
    have hpartV : ∑ x : V, y x = ∑ x : H_type, y x.1 + ∑ x ∈ S_sub, y x := by
      have h1 : ∑ x : H_type, y x.1 = ∑ x ∈ Finset.univ.filter (· ∉ S_sub), y x := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ S_sub)) (by simp [H_type])]
      rw [h1, add_comm]
      have hf := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_sub) y
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hf
      exact hf.symm
    have hcomb : 4 * (∑ x ∈ T₁, y x) + 3 * (∑ x ∈ T₂, y x) ≤ 3 * ∑ x : V, y x := by
      rw [hαeq] at hT₁_sum
      linarith
    by_cases h12 : ∑ x ∈ T₁, y x ≤ ∑ x ∈ T₂, y x
    · exact ⟨T₁, hT₁_dom, by linarith⟩
    · exact ⟨T₂, hT₂_dom, by linarith⟩

/-! ## Step 3: Base graphs and stem/barbell lemmas -/

/-- `K₄ - e` (obtained by adding one edge to a `C₄`) is `Good`. -/
lemma good_of_deleteEdge_isC4 {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V)
    (huv : G.Adj u v) (hc4 : IsC4 (G.deleteEdges {s(u, v)})) : Good G := by
  rcases hc4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hadj⟩
  let H := G.deleteEdges {s(u, v)}
  have hH_le : H ≤ G := SimpleGraph.deleteEdges_le _
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have not_adj_H : ¬ H.Adj u v := by
    intro h
    rw [SimpleGraph.deleteEdges_adj] at h
    exact h.2 (Set.mem_singleton _)
  have hadj_a_b : G.Adj a b := hH_le ((hadj a b).mpr (Or.inl ⟨rfl, rfl⟩))
  have hadj_b_c : G.Adj b c := hH_le ((hadj b c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hadj_c_d : G.Adj c d := hH_le ((hadj c d).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hadj_d_a : G.Adj d a := hH_le ((hadj d a).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have hdiag : (u = a ∧ v = c) ∨ (u = c ∧ v = a) ∨ (u = b ∧ v = d) ∨ (u = d ∧ v = b) := by
    rcases hcov u with rfl | rfl | rfl | rfl <;> rcases hcov v with rfl | rfl | rfl | rfl
    · exact absurd rfl hne_uv
    · exact absurd ((hadj u v).mpr (Or.inl ⟨rfl, rfl⟩)) not_adj_H
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))) not_adj_H
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) not_adj_H
    · exact absurd rfl hne_uv
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) not_adj_H
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) not_adj_H
    · exact absurd rfl hne_uv
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) not_adj_H
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))) not_adj_H
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact absurd ((hadj u v).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) not_adj_H
    · exact absurd rfl hne_uv
  have hdom_u : IsDominating G {u} := by
    intro w
    rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · left; simp
      · right; exact ⟨u, by simp, hadj_a_b⟩
      · right; exact ⟨u, by simp, huv⟩
      · right; exact ⟨u, by simp, hadj_d_a.symm⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨u, by simp, huv⟩
      · right; exact ⟨u, by simp, hadj_b_c.symm⟩
      · left; simp
      · right; exact ⟨u, by simp, hadj_c_d⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨u, by simp, hadj_a_b.symm⟩
      · left; simp
      · right; exact ⟨u, by simp, hadj_b_c⟩
      · right; exact ⟨u, by simp, huv⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨u, by simp, hadj_d_a⟩
      · right; exact ⟨u, by simp, huv⟩
      · right; exact ⟨u, by simp, hadj_c_d.symm⟩
      · left; simp
  have hdom_v : IsDominating G {v} := by
    intro w
    rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨v, by simp, huv.symm⟩
      · right; exact ⟨v, by simp, hadj_b_c.symm⟩
      · left; simp
      · right; exact ⟨v, by simp, hadj_c_d⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · left; simp
      · right; exact ⟨v, by simp, hadj_a_b⟩
      · right; exact ⟨v, by simp, huv.symm⟩
      · right; exact ⟨v, by simp, hadj_d_a.symm⟩
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨v, by simp, hadj_d_a⟩
      · right; exact ⟨v, by simp, huv.symm⟩
      · right; exact ⟨v, by simp, hadj_c_d.symm⟩
      · left; simp
    · rcases hcov w with rfl | rfl | rfl | rfl
      · right; exact ⟨v, by simp, hadj_a_b.symm⟩
      · left; simp
      · right; exact ⟨v, by simp, hadj_b_c⟩
      · right; exact ⟨v, by simp, huv.symm⟩
  let S₃ : Finset V := Finset.univ \ {u, v}
  have hdom_3 : IsDominating G S₃ := by
    intro w
    by_cases hw : w ∈ S₃
    · left; exact hw
    · simp only [S₃, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_not] at hw
      rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hw with rfl | rfl
        · right; exact ⟨b, by simp [S₃, hab.symm, hbc], hadj_a_b.symm⟩
        · right; exact ⟨b, by simp [S₃, hab.symm, hbc], hadj_b_c⟩
      · rcases hw with rfl | rfl
        · right; exact ⟨b, by simp [S₃, hab.symm, hbc], hadj_b_c⟩
        · right; exact ⟨b, by simp [S₃, hab.symm, hbc], hadj_a_b.symm⟩
      · rcases hw with rfl | rfl
        · right; exact ⟨a, by simp [S₃, hab, had], hadj_a_b⟩
        · right; exact ⟨a, by simp [S₃, hab, had], hadj_d_a.symm⟩
      · rcases hw with rfl | rfl
        · right; exact ⟨a, by simp [S₃, had, hab], hadj_d_a.symm⟩
        · right; exact ⟨a, by simp [S₃, had, hab], hadj_a_b⟩
  let D : Fin 3 → Finset V := ![{u}, {v}, S₃]
  let μ : Fin 3 → ℝ := fun _ => (1 / 3 : ℝ)
  apply good_of_finDist G μ D
  · intro i; norm_num [μ]
  · simp [μ]
  · intro i _
    fin_cases i
    · exact hdom_u
    · exact hdom_v
    · exact hdom_3
  · intro w
    by_cases hwu : w = u
    · subst hwu
      have h1 : w ∉ ({v} : Finset V) := by simp [hne_uv]
      have h2 : w ∉ S₃ := by simp [S₃]
      simp [D, μ, Fin.sum_univ_three, h1, h2]; norm_num
    · by_cases hwv : w = v
      · subst hwv
        have h1 : w ∉ ({u} : Finset V) := by simp [hne_uv.symm]
        have h2 : w ∉ S₃ := by simp [S₃]
        simp [D, μ, Fin.sum_univ_three, h1, h2]; norm_num
      · have hw3 : w ∈ S₃ := by simp [S₃, hwu, hwv]
        have h1 : w ∉ ({u} : Finset V) := by simp [hwu]
        have h2 : w ∉ ({v} : Finset V) := by simp [hwv]
        simp [D, μ, Fin.sum_univ_three, h1, h2, hw3]; norm_num

/-- Cut-vertex `C₄` attachment: `S_sub = {x, y, z}` forming a 4-cycle `v - x - y - z - v`. -/
lemma cut_C4_attachment {V : Type} (G : SimpleGraph V) (v x y z : V)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hvx : G.Adj v x) (hxy_adj : G.Adj x y) (hyz_adj : G.Adj y z) (hzv : G.Adj z v)
    (wt : V → ℝ) (_hwt : ∀ w, 0 ≤ wt w) :
    ∃ D₀ D₁ : Finset V, D₀ ⊆ {x, y, z} ∧ D₁ ⊆ {x, y, z} ∧
      (∀ w ∈ ({x, y, z} : Finset V), w ∈ D₀ ∨ ∃ u ∈ D₀, G.Adj u w) ∧
      (∀ w ∈ ({x, y, z} : Finset V), w ∈ D₁ ∨ G.Adj v w ∨ ∃ u ∈ D₁, G.Adj u w) ∧
      4 * (∑ w ∈ D₀, wt w) + 3 * (∑ w ∈ D₁, wt w) ≤ 3 * (∑ w ∈ ({x, y, z} : Finset V), wt w) := by
  let D₀ : Finset V := if wt y ≤ wt x + wt z then {y} else {x, z}
  let D₁ : Finset V :=
    if wt x ≤ wt y ∧ wt x ≤ wt z then {x}
    else if wt y ≤ wt z then {y} else {z}
  refine ⟨D₀, D₁, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [D₀]; split_ifs
    · intro w hw; simp_all
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  · dsimp [D₁]; split_ifs <;> intro w hw <;> simp_all
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    dsimp [D₀]
    split_ifs
    · rcases hw with rfl | rfl | rfl
      · right; exact ⟨y, by simp, hxy_adj.symm⟩
      · left; simp
      · right; exact ⟨y, by simp, hyz_adj⟩
    · rcases hw with rfl | rfl | rfl
      · left; simp
      · right; exact ⟨x, by simp, hxy_adj⟩
      · left; simp
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    dsimp [D₁]
    split_ifs
    · rcases hw with rfl | rfl | rfl
      · left; simp
      · right; right; exact ⟨x, by simp, hxy_adj⟩
      · right; left; exact hzv.symm
    · rcases hw with rfl | rfl | rfl
      · right; left; exact hvx
      · left; simp
      · right; left; exact hzv.symm
    · rcases hw with rfl | rfl | rfl
      · right; left; exact hvx
      · right; right; exact ⟨z, by simp, hyz_adj.symm⟩
      · left; simp
  · have hsumS : ∑ w ∈ ({x, y, z} : Finset V), wt w = wt x + wt y + wt z := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring
    have hsum0 : ∑ w ∈ D₀, wt w ≤ (1 / 2 : ℝ) * (wt x + wt y + wt z) := by
      dsimp [D₀]
      split_ifs with h
      · rw [Finset.sum_singleton]; linarith
      · rw [Finset.sum_pair hxz]; linarith
    have hsum1 : ∑ w ∈ D₁, wt w ≤ (1 / 3 : ℝ) * (wt x + wt y + wt z) := by
      dsimp [D₁]
      split_ifs with h1 h2
      · rw [Finset.sum_singleton]; linarith [h1.1, h1.2]
      · rw [Finset.sum_singleton]
        push Not at h1
        have : wt y ≤ wt x := by
          by_contra hlt
          have hyx : wt x < wt y := lt_of_not_ge hlt
          have hzx : wt z < wt x := h1 (le_of_lt hyx)
          linarith
        linarith
      · rw [Finset.sum_singleton]
        push Not at h1 h2
        have : wt z ≤ wt x := by
          by_contra hlt
          have hzx : wt x < wt z := lt_of_not_ge hlt
          have hxy' : wt x ≤ wt y := le_of_lt (lt_trans hzx h2)
          exact absurd (h1 hxy') (not_lt.mpr (le_of_lt hzx))
        linarith
    linarith

/-- The 7-vertex `C₄`-bowtie graph is `Good`. -/
lemma good_bowtie_C4 {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x₁ y₁ z₁ x₂ y₂ z₂ : V)
    (hnd : ([u, x₁, y₁, z₁, x₂, y₂, z₂] : List V).Nodup)
    (hcov : ∀ w : V, w ∈ ({u, x₁, y₁, z₁, x₂, y₂, z₂} : Finset V))
    (hux₁ : G.Adj u x₁) (hx₁y₁ : G.Adj x₁ y₁) (hy₁z₁ : G.Adj y₁ z₁) (hz₁u : G.Adj z₁ u)
    (hux₂ : G.Adj u x₂) (hx₂y₂ : G.Adj x₂ y₂) (hy₂z₂ : G.Adj y₂ z₂) (hz₂u : G.Adj z₂ u) :
    Good G := by
  have hdisj : ∀ a b : V, a ∈ ([u, x₁, y₁, z₁, x₂, y₂, z₂] : List V) →
      b ∈ ([u, x₁, y₁, z₁, x₂, y₂, z₂] : List V) → a ≠ b → True := fun _ _ _ _ _ => trivial
  have hne : u ≠ x₁ ∧ u ≠ y₁ ∧ u ≠ z₁ ∧ u ≠ x₂ ∧ u ≠ y₂ ∧ u ≠ z₂ ∧
      x₁ ≠ y₁ ∧ x₁ ≠ z₁ ∧ x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ x₁ ≠ z₂ ∧
      y₁ ≠ z₁ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ y₁ ≠ z₂ ∧
      z₁ ≠ x₂ ∧ z₁ ≠ y₂ ∧ z₁ ≠ z₂ ∧
      x₂ ≠ y₂ ∧ x₂ ≠ z₂ ∧ y₂ ≠ z₂ := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  rcases hne with ⟨hux1, huy1, huz1, hux2, huy2, huz2, hx1y1, hx1z1, hx1x2, hx1y2, hx1z2,
    hy1z1, hy1x2, hy1y2, hy1z2, hz1x2, hz1y2, hz1z2, hx2y2, hx2z2, hy2z2⟩
  let D : Fin 10 → Finset V :=
    ![{u, x₁, x₂}, {u, x₁, z₂}, {u, z₁, x₂}, {u, z₁, z₂},
      {x₁, z₁, y₂}, {y₁, x₂, z₂},
      {x₁, y₁, y₂}, {z₁, y₁, y₂}, {y₁, x₂, y₂}, {y₁, z₂, y₂}]
  let μ : Fin 10 → ℝ :=
    ![3/28, 3/28, 3/28, 3/28, 4/28, 4/28, 2/28, 2/28, 2/28, 2/28]
  apply good_of_finDist G μ D
  · intro i; fin_cases i <;> norm_num [μ]
  · simp [μ, Fin.sum_univ_succ]; norm_num
  · intro i _ w
    have hw := hcov w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    fin_cases i
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨x₁, by simp [D], hx₁y₁⟩
      · right; exact ⟨u, by simp [D], hz₁u.symm⟩
      · left; simp [D]
      · right; exact ⟨x₂, by simp [D], hx₂y₂⟩
      · right; exact ⟨u, by simp [D], hz₂u.symm⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨x₁, by simp [D], hx₁y₁⟩
      · right; exact ⟨u, by simp [D], hz₁u.symm⟩
      · right; exact ⟨u, by simp [D], hux₂⟩
      · right; exact ⟨z₂, by simp [D], hy₂z₂.symm⟩
      · left; simp [D]
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · right; exact ⟨u, by simp [D], hux₁⟩
      · right; exact ⟨z₁, by simp [D], hy₁z₁.symm⟩
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨x₂, by simp [D], hx₂y₂⟩
      · right; exact ⟨u, by simp [D], hz₂u.symm⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · right; exact ⟨u, by simp [D], hux₁⟩
      · right; exact ⟨z₁, by simp [D], hy₁z₁.symm⟩
      · left; simp [D]
      · right; exact ⟨u, by simp [D], hux₂⟩
      · right; exact ⟨z₂, by simp [D], hy₂z₂.symm⟩
      · left; simp [D]
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨x₁, by simp [D], hux₁.symm⟩
      · left; simp [D]
      · right; exact ⟨x₁, by simp [D], hx₁y₁⟩
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hx₂y₂.symm⟩
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hy₂z₂⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨x₂, by simp [D], hux₂.symm⟩
      · right; exact ⟨y₁, by simp [D], hx₁y₁.symm⟩
      · left; simp [D]
      · right; exact ⟨y₁, by simp [D], hy₁z₁⟩
      · left; simp [D]
      · right; exact ⟨x₂, by simp [D], hx₂y₂⟩
      · left; simp [D]
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨x₁, by simp [D], hux₁.symm⟩
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨y₁, by simp [D], hy₁z₁⟩
      · right; exact ⟨y₂, by simp [D], hx₂y₂.symm⟩
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hy₂z₂⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨z₁, by simp [D], hz₁u⟩
      · right; exact ⟨y₁, by simp [D], hx₁y₁.symm⟩
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hx₂y₂.symm⟩
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hy₂z₂⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨x₂, by simp [D], hux₂.symm⟩
      · right; exact ⟨y₁, by simp [D], hx₁y₁.symm⟩
      · left; simp [D]
      · right; exact ⟨y₁, by simp [D], hy₁z₁⟩
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨y₂, by simp [D], hy₂z₂⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨z₂, by simp [D], hz₂u⟩
      · right; exact ⟨y₁, by simp [D], hx₁y₁.symm⟩
      · left; simp [D]
      · right; exact ⟨y₁, by simp [D], hy₁z₁⟩
      · right; exact ⟨y₂, by simp [D], hx₂y₂.symm⟩
      · left; simp [D]
      · left; simp [D]
  · intro w
    have hw := hcov w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [D, μ, Fin.sum_univ_succ, hux1, huy1, huz1, hux2, huy2, huz2, hx1y1, hx1z1,
        hx1x2, hx1y2, hx1z2, hy1z1, hy1x2, hy1y2, hy1z2, hz1x2, hz1y2, hz1z2, hx2y2, hx2z2, hy2z2,
        hux1.symm, huy1.symm, huz1.symm, hux2.symm, huy2.symm, huz2.symm, hx1y1.symm, hx1z1.symm,
        hx1x2.symm, hx1y2.symm, hx1z2.symm, hy1z1.symm, hy1x2.symm, hy1y2.symm, hy1z2.symm,
        hz1x2.symm, hz1y2.symm, hz1z2.symm, hx2y2.symm, hx2z2.symm, hy2z2.symm] <;>
      norm_num

/-- Two `C₄`'s joined by a single bridge edge `u - u'` (`r = 0` barbell) is `Good`. -/
lemma good_barbell_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x y z u' x' y' z' : V)
    (hnd : ([u, x, y, z, u', x', y', z'] : List V).Nodup)
    (hcov : ∀ w : V, w ∈ ({u, x, y, z, u', x', y', z'} : Finset V))
    (hux : G.Adj u x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzu : G.Adj z u)
    (hu'x' : G.Adj u' x') (hx'y' : G.Adj x' y') (hy'z' : G.Adj y' z') (hz'u' : G.Adj z' u')
    (huu' : G.Adj u u') : Good G := by
  have hne : u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ u' ∧ u ≠ x' ∧ u ≠ y' ∧ u ≠ z' ∧
      x ≠ y ∧ x ≠ z ∧ x ≠ u' ∧ x ≠ x' ∧ x ≠ y' ∧ x ≠ z' ∧
      y ≠ z ∧ y ≠ u' ∧ y ≠ x' ∧ y ≠ y' ∧ y ≠ z' ∧
      z ≠ u' ∧ z ≠ x' ∧ z ≠ y' ∧ z ≠ z' ∧
      u' ≠ x' ∧ u' ≠ y' ∧ u' ≠ z' ∧
      x' ≠ y' ∧ x' ≠ z' ∧ y' ≠ z' := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  rcases hne with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  let D : Fin 5 → Finset V :=
    ![{y, u', x'}, {y, u', z'}, {u, x, y'}, {u, z, y'}, {x, z, x', z'}]
  let μ : Fin 5 → ℝ := fun _ => (1 / 5 : ℝ)
  apply good_of_finDist G μ D
  · intro i; norm_num [μ]
  · simp [μ]
  · intro i _ w
    have hw := hcov w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    fin_cases i
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨u', by simp [D], huu'.symm⟩
      · right; exact ⟨y, by simp [D], hxy.symm⟩
      · left; simp [D]
      · right; exact ⟨y, by simp [D], hyz⟩
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨x', by simp [D], hx'y'⟩
      · right; exact ⟨u', by simp [D], hz'u'.symm⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨u', by simp [D], huu'.symm⟩
      · right; exact ⟨y, by simp [D], hxy.symm⟩
      · left; simp [D]
      · right; exact ⟨y, by simp [D], hyz⟩
      · left; simp [D]
      · right; exact ⟨u', by simp [D], hu'x'⟩
      · right; exact ⟨z', by simp [D], hy'z'.symm⟩
      · left; simp [D]
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · left; simp [D]
      · right; exact ⟨x, by simp [D], hxy⟩
      · right; exact ⟨u, by simp [D], hzu.symm⟩
      · right; exact ⟨u, by simp [D], huu'⟩
      · right; exact ⟨y', by simp [D], hx'y'.symm⟩
      · left; simp [D]
      · right; exact ⟨y', by simp [D], hy'z'⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [D]
      · right; exact ⟨u, by simp [D], hux⟩
      · right; exact ⟨z, by simp [D], hyz.symm⟩
      · left; simp [D]
      · right; exact ⟨u, by simp [D], huu'⟩
      · right; exact ⟨y', by simp [D], hx'y'.symm⟩
      · left; simp [D]
      · right; exact ⟨y', by simp [D], hy'z'⟩
    · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; exact ⟨x, by simp [D], hux.symm⟩
      · left; simp [D]
      · right; exact ⟨x, by simp [D], hxy⟩
      · left; simp [D]
      · right; exact ⟨x', by simp [D], hu'x'.symm⟩
      · left; simp [D]
      · right; exact ⟨x', by simp [D], hx'y'⟩
      · left; simp [D]
  · intro w
    have hw := hcov w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [D, μ, Fin.sum_univ_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
        h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
        h10.symm, h11.symm, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm, h17.symm, h18.symm,
        h19.symm, h20.symm, h21.symm, h22.symm, h23.symm, h24.symm, h25.symm, h26.symm,
        h27.symm, h28.symm] <;>
      norm_num

/-! ### Pendant `C₄` + stem of length `r ≥ 0` -/

private lemma list_sum_map_mul {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_congr {α : Type*} {L : List α} {f g : α → ℝ}
    (h : ∀ a ∈ L, f a = g a) : (L.map f).sum = (L.map g).sum := by
  congr 1
  exact List.map_congr_left h

/-- Graph adjacency on the canonical stem `Fin (r + 4)`:
`0 - 1 - 2 - 3 - 0` is the `C₄`, and `3 - 4 - ... - (r + 3)` is the path stem. -/
private def stemAdj (r : ℕ) (i j : Fin (r + 4)) : Prop :=
  (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
  (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
  (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) ∨
  (i.1 = 3 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 3) ∨
  (3 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (3 ≤ j.1 ∧ i.1 = j.1 + 1)

private def DomFull (r : ℕ) (S : Finset (Fin (r + 4))) : Prop :=
  ∀ i : Fin (r + 4), i ∈ S ∨ ∃ j ∈ S, stemAdj r j i

private def DomStem (r : ℕ) (S : Finset (Fin (r + 4))) : Prop :=
  ∀ i : Fin (r + 4), i.1 < r + 3 → i ∈ S ∨ ∃ j ∈ S, stemAdj r j i

private structure StemDist (r : ℕ) where
  L₁ : List (ℝ × Finset (Fin (r + 4)))
  L₀ : List (ℝ × Finset (Fin (r + 4)))
  hL₁_pos : ∀ p ∈ L₁, 0 ≤ p.1
  hL₀_pos : ∀ p ∈ L₀, 0 ≤ p.1
  hL₁_sum : (L₁.map Prod.fst).sum = 1
  hL₀_sum : (L₀.map Prod.fst).sum = 1
  hL₁_dom : ∀ p ∈ L₁, 0 < p.1 → DomStem r p.2
  hL₀_dom : ∀ p ∈ L₀, 0 < p.1 → DomFull r p.2
  hmarg : ∀ i : Fin (r + 4),
    (3 / 7 : ℝ) * (L₁.map (fun p => if i ∈ p.2 then p.1 else 0)).sum +
    (4 / 7 : ℝ) * (L₀.map (fun p => if i ∈ p.2 then p.1 else 0)).sum ≤ 3 / 7
  hlast : (1 / 2 : ℝ) ≤ (L₀.map (fun p => if (⟨r + 3, by omega⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum

private lemma stemAdj_lift {r : ℕ} {i j : Fin (r + 4)} (h : stemAdj r i j) :
    stemAdj (r + 3) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simpa [stemAdj] using h

private def liftSet (r : ℕ) (S : Finset (Fin (r + 4))) : Finset (Fin (r + 7)) :=
  S.map ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private lemma mem_liftSet_iff {r : ℕ} {S : Finset (Fin (r + 4))} {x : Fin (r + 7)} :
    x ∈ liftSet r S ↔ ∃ i ∈ S, i.1 = x.1 := by
  simp only [liftSet, Finset.mem_map, Fin.ext_iff]
  rfl

private lemma liftSet_domStem {r : ℕ} {S : Finset (Fin (r + 4))} (hS : DomStem r S) :
    ∀ x : Fin (r + 7), x.1 < r + 3 → x ∈ liftSet r S ∨ ∃ y ∈ liftSet r S, stemAdj (r + 3) y x := by
  intro x hx
  rcases hS ⟨x.1, by omega⟩ hx with hmem | ⟨j, hj, hadj⟩
  · left; exact mem_liftSet_iff.mpr ⟨⟨x.1, by omega⟩, hmem, rfl⟩
  · right; refine ⟨⟨j.1, by omega⟩, mem_liftSet_iff.mpr ⟨j, hj, rfl⟩, stemAdj_lift hadj⟩

private lemma liftSet_domFull {r : ℕ} {S : Finset (Fin (r + 4))} (hS : DomFull r S) :
    ∀ x : Fin (r + 7), x.1 < r + 4 → x ∈ liftSet r S ∨ ∃ y ∈ liftSet r S, stemAdj (r + 3) y x := by
  intro x hx
  rcases hS ⟨x.1, by omega⟩ with hmem | ⟨j, hj, hadj⟩
  · left; exact mem_liftSet_iff.mpr ⟨⟨x.1, by omega⟩, hmem, rfl⟩
  · right; refine ⟨⟨j.1, by omega⟩, mem_liftSet_iff.mpr ⟨j, hj, rfl⟩, stemAdj_lift hadj⟩

private lemma lift_list_marg {r : ℕ} (L : List (ℝ × Finset (Fin (r + 4)))) (x : Fin (r + 7)) :
    (L.map (fun p => if x ∈ liftSet r p.2 then p.1 else 0)).sum =
      if h : x.1 < r + 4 then
        (L.map (fun p => if (⟨x.1, h⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum
      else 0 := by
  by_cases hx : x.1 < r + 4
  · rw [dif_pos hx]
    apply list_sum_map_congr
    intro p _
    have hiff : x ∈ liftSet r p.2 ↔ (⟨x.1, hx⟩ : Fin (r + 4)) ∈ p.2 := by
      rw [mem_liftSet_iff]
      constructor
      · rintro ⟨i, hi, heq⟩
        have hieq : i = ⟨x.1, hx⟩ := Fin.ext heq
        exact hieq ▸ hi
      · intro hi; exact ⟨⟨x.1, hx⟩, hi, rfl⟩
    split_ifs with h1 h2 h2 <;> simp_all
  · rw [dif_neg hx]
    refine List.sum_eq_zero ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
    have hnot : x ∉ liftSet r p.2 := by
      intro hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; exact hx (hi ▸ i.2)
    rw [if_neg hnot]

private noncomputable def stemDist_base_zero : StemDist 0 := by
  refine ⟨[(1, {1})], [(1/2, {0, 2}), (1/4, {3, 0}), (1/4, {3, 2})], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; norm_num
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · simp
  · simp; norm_num
  · intro p hp _
    simp at hp; subst hp
    intro i hi
    fin_cases i
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · exfalso; exact absurd hi (by decide)
  · intro p hp _ i
    simp at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases i
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · right; exact ⟨2, by simp, by simp [stemAdj]⟩
    · left; simp
    · left; simp
  · intro i; fin_cases i <;> simp <;> norm_num
  · simp; norm_num

private lemma stemDist_base_zero_last :
    (3 / 7 : ℝ) * (stemDist_base_zero.L₁.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum +
    (4 / 7 : ℝ) * (stemDist_base_zero.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum ≤ 2 / 7 := by
  simp [stemDist_base_zero]
  norm_num

private noncomputable def stemDist_base_one : StemDist 1 := by
  refine ⟨[(2/3, {0, 2}), (1/3, {3, 1})], [(1/2, {4, 1}), (1/4, {3, 0}), (1/4, {3, 2})],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · simp; norm_num
  · simp; norm_num
  · intro p hp _ i hi
    simp at hp
    rcases hp with rfl | rfl <;> fin_cases i
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · exfalso; exact absurd hi (by decide)
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · exfalso; exact absurd hi (by decide)
  · intro p hp _ i
    simp at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases i
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · right; exact ⟨4, by simp, by simp [stemAdj]⟩
    · left; simp
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · right; exact ⟨2, by simp, by simp [stemAdj]⟩
    · left; simp
    · left; simp
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
  · intro i; fin_cases i <;> simp <;> norm_num
  · simp

private noncomputable def stemDist_base_two : StemDist 2 := by
  refine ⟨[(1/3, {3, 0}), (1/3, {3, 2}), (1/3, {4, 1})],
    [(1/2, {5, 0, 2}), (1/4, {4, 1}), (1/4, {5, 3, 1})],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · simp; norm_num
  · simp; norm_num
  · intro p hp _ i hi
    simp at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases i
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · exfalso; exact absurd hi (by decide)
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · right; exact ⟨2, by simp, by simp [stemAdj]⟩
    · left; simp
    · left; simp
    · right; exact ⟨3, by simp, by simp [stemAdj]⟩
    · exfalso; exact absurd hi (by decide)
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · right; exact ⟨4, by simp, by simp [stemAdj]⟩
    · left; simp
    · exfalso; exact absurd hi (by decide)
  · intro p hp _ i
    simp at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases i
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨0, by simp, by simp [stemAdj]⟩
    · right; exact ⟨5, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · right; exact ⟨4, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨4, by simp, by simp [stemAdj]⟩
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨1, by simp, by simp [stemAdj]⟩
    · left; simp
    · right; exact ⟨5, by simp, by simp [stemAdj]⟩
    · left; simp
  · intro i; fin_cases i <;> simp <;> norm_num
  · simp

private noncomputable def stemDist_step {r : ℕ} (d : StemDist r) : StemDist (r + 3) := by
  let wr : Fin (r + 4) := ⟨r + 3, by omega⟩
  let z₁ : Fin (r + 7) := ⟨r + 4, by omega⟩
  let z₂ : Fin (r + 7) := ⟨r + 5, by omega⟩
  let z₃ : Fin (r + 7) := ⟨r + 6, by omega⟩
  let p_plus : ℝ := (d.L₀.map (fun p => if wr ∈ p.2 then p.1 else 0)).sum
  have hp_ge : (1 / 2 : ℝ) ≤ p_plus := d.hlast
  have hp_pos : 0 < p_plus := by linarith
  have hp_ne : p_plus ≠ 0 := ne_of_gt hp_pos
  let L₀_plus : List (ℝ × Finset (Fin (r + 4))) :=
    d.L₀.map (fun p => (if wr ∈ p.2 then p.1 / p_plus else 0, p.2))
  let L₀_minus : List (ℝ × Finset (Fin (r + 4))) :=
    d.L₀.map (fun p => (if wr ∈ p.2 then p.1 * (2 - 1 / p_plus) else 2 * p.1, p.2))
  have h2m : 0 ≤ 2 - 1 / p_plus := by
    have : 1 / p_plus ≤ 2 := by
      rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hL₀p_pos : ∀ p ∈ L₀_plus, 0 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    split_ifs
    · exact div_nonneg (d.hL₀_pos q hq) (le_of_lt hp_pos)
    · exact le_rfl
  have hL₀m_pos : ∀ p ∈ L₀_minus, 0 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    split_ifs
    · exact mul_nonneg (d.hL₀_pos q hq) h2m
    · linarith [d.hL₀_pos q hq]
  have hL₀p_sum : (L₀_plus.map Prod.fst).sum = 1 := by
    have h1 : (L₀_plus.map Prod.fst).sum =
        (d.L₀.map (fun p => if wr ∈ p.2 then p.1 else 0)).sum / p_plus := by
      dsimp [L₀_plus]
      rw [List.map_map]
      have hc : (List.map (Prod.fst ∘ fun p => (if wr ∈ p.2 then p.1 / p_plus else 0, p.2)) d.L₀).sum =
          (d.L₀.map (fun p => (1 / p_plus) * (if wr ∈ p.2 then p.1 else 0))).sum := by
        apply list_sum_map_congr; intro p _; simp only [Function.comp_apply]
        split_ifs <;> ring
      rw [hc, list_sum_map_mul]; ring
    rw [h1]
    exact div_self hp_ne
  have hL₀m_sum : (L₀_minus.map Prod.fst).sum = 1 := by
    have h1 : (L₀_minus.map Prod.fst).sum =
        2 * (d.L₀.map Prod.fst).sum -
          (d.L₀.map (fun p => if wr ∈ p.2 then p.1 else 0)).sum / p_plus := by
      dsimp [L₀_minus]
      rw [List.map_map]
      have hc : (List.map (Prod.fst ∘ fun p => (if wr ∈ p.2 then p.1 * (2 - 1 / p_plus) else 2 * p.1, p.2)) d.L₀).sum =
          (d.L₀.map (fun p => 2 * p.1 - (1 / p_plus) * (if wr ∈ p.2 then p.1 else 0))).sum := by
        apply list_sum_map_congr; intro p _; simp only [Function.comp_apply]
        split_ifs <;> ring
      rw [hc, list_sum_map_sub, list_sum_map_mul, list_sum_map_mul]; ring
    rw [h1, d.hL₀_sum, div_self hp_ne]
    ring
  have hL₀_comb : ∀ q : Fin (r + 4),
      (1 / 2 : ℝ) * (L₀_plus.map (fun p => if q ∈ p.2 then p.1 else 0)).sum +
      (1 / 2 : ℝ) * (L₀_minus.map (fun p => if q ∈ p.2 then p.1 else 0)).sum =
        (d.L₀.map (fun p => if q ∈ p.2 then p.1 else 0)).sum := by
    intro q
    dsimp [L₀_plus, L₀_minus]
    rw [List.map_map, List.map_map, ← list_sum_map_mul, ← list_sum_map_mul, ← list_sum_map_add]
    apply list_sum_map_congr
    intro p _
    simp only [Function.comp_apply]
    split_ifs <;> ring
  let L₁' : List (ℝ × Finset (Fin (r + 7))) :=
    d.L₁.map (fun p => ((2 / 3 : ℝ) * p.1, insert z₁ (liftSet r p.2))) ++
    L₀_minus.map (fun p => ((1 / 3 : ℝ) * p.1, insert z₂ (liftSet r p.2)))
  let L₀' : List (ℝ × Finset (Fin (r + 7))) :=
    d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2)))) ++
    L₀_plus.map (fun p => ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2))) ++
    L₀_minus.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2)))
  refine ⟨L₁', L₀', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [L₁', List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · linarith [d.hL₁_pos q hq]
    · linarith [hL₀m_pos q hq]
  · intro p hp
    simp only [L₀', List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · linarith [d.hL₁_pos q hq]
    · linarith [hL₀p_pos q hq]
    · linarith [hL₀m_pos q hq]
  · simp only [L₁', List.map_append, List.sum_append, List.map_map]
    have h1 : (List.map (Prod.fst ∘ fun p : ℝ × Finset (Fin (r + 4)) =>
        ((2 / 3 : ℝ) * p.1, insert z₁ (liftSet r p.2))) d.L₁).sum =
        (2 / 3 : ℝ) * (d.L₁.map Prod.fst).sum := by
      rw [← list_sum_map_mul]; apply list_sum_map_congr; intro p _; rfl
    have h2 : (List.map (Prod.fst ∘ fun p : ℝ × Finset (Fin (r + 4)) =>
        ((1 / 3 : ℝ) * p.1, insert z₂ (liftSet r p.2))) L₀_minus).sum =
        (1 / 3 : ℝ) * (L₀_minus.map Prod.fst).sum := by
      rw [← list_sum_map_mul]; apply list_sum_map_congr; intro p _; rfl
    rw [h1, h2, d.hL₁_sum, hL₀m_sum]; norm_num
  · simp only [L₀', List.map_append, List.sum_append, List.map_map]
    have h1 : (List.map (Prod.fst ∘ fun p : ℝ × Finset (Fin (r + 4)) =>
        ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2)))) d.L₁).sum =
        (1 / 4 : ℝ) * (d.L₁.map Prod.fst).sum := by
      rw [← list_sum_map_mul]; apply list_sum_map_congr; intro p _; rfl
    have h2 : (List.map (Prod.fst ∘ fun p : ℝ × Finset (Fin (r + 4)) =>
        ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2))) L₀_plus).sum =
        (1 / 2 : ℝ) * (L₀_plus.map Prod.fst).sum := by
      rw [← list_sum_map_mul]; apply list_sum_map_congr; intro p _; rfl
    have h3 : (List.map (Prod.fst ∘ fun p : ℝ × Finset (Fin (r + 4)) =>
        ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2))) L₀_minus).sum =
        (1 / 4 : ℝ) * (L₀_minus.map Prod.fst).sum := by
      rw [← list_sum_map_mul]; apply list_sum_map_congr; intro p _; rfl
    rw [h1, h2, h3, d.hL₁_sum, hL₀p_sum, hL₀m_sum]; norm_num
  · intro p hp hppos x hx
    simp only [L₁', List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hqpos : 0 < q.1 := by linarith
      rcases (by omega : x.1 < r + 3 ∨ x.1 = r + 3 ∨ x.1 = r + 4 ∨ x.1 = r + 5) with
          hx1 | hx1 | hx1 | hx1
      · rcases liftSet_domStem (d.hL₁_dom q hq hqpos) x hx1 with hm | ⟨y, hy, hadj⟩
        · left; exact Finset.mem_insert_of_mem hm
        · right; exact ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
      · right; refine ⟨z₁, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; right
        exact ⟨by omega, by dsimp [z₁]; omega⟩
      · left; exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx1))
      · right; refine ⟨z₁, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; left
        exact ⟨by dsimp [z₁]; omega, by dsimp [z₁]; omega⟩
    · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      have hq₀pos : 0 < q₀.1 := by
        by_contra hle
        have h0 : q₀.1 = 0 := le_antisymm (not_lt.mp hle) (d.hL₀_pos q₀ hq₀)
        dsimp at hppos
        split_ifs at hppos <;> simp [h0] at hppos
      rcases (by omega : x.1 < r + 4 ∨ x.1 = r + 4 ∨ x.1 = r + 5) with hx1 | hx1 | hx1
      · rcases liftSet_domFull (d.hL₀_dom q₀ hq₀ hq₀pos) x hx1 with hm | ⟨y, hy, hadj⟩
        · left; exact Finset.mem_insert_of_mem hm
        · right; exact ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
      · right; refine ⟨z₂, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; right
        exact ⟨by omega, by dsimp [z₂]; omega⟩
      · left; exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx1))
  · intro p hp hppos x
    simp only [L₀', List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · have hqpos : 0 < q.1 := by linarith
      rcases (by omega : x.1 < r + 3 ∨ x.1 = r + 3 ∨ x.1 = r + 4 ∨ x.1 = r + 5 ∨ x.1 = r + 6) with
          hx1 | hx1 | hx1 | hx1 | hx1
      · rcases liftSet_domStem (d.hL₁_dom q hq hqpos) x hx1 with hm | ⟨y, hy, hadj⟩
        · left; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
        · right; exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy), hadj⟩
      · right; refine ⟨z₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        right; right; right; right; right; right; right; right; right
        exact ⟨by omega, by dsimp [z₁]; omega⟩
      · left; exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Fin.ext hx1)))
      · right; refine ⟨z₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        right; right; right; right; right; right; right; right; left
        exact ⟨by dsimp [z₁]; omega, by dsimp [z₁]; omega⟩
      · left; exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx1))
    · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      have hwr : wr ∈ q₀.2 := by
        by_contra hnot
        dsimp at hppos
        rw [if_neg hnot] at hppos
        linarith
      have hq₀pos : 0 < q₀.1 := by
        by_contra hle
        have h0 : q₀.1 = 0 := le_antisymm (not_lt.mp hle) (d.hL₀_pos q₀ hq₀)
        dsimp at hppos
        rw [if_pos hwr, h0, zero_div, mul_zero] at hppos
        linarith
      rcases (by omega : x.1 < r + 4 ∨ x.1 = r + 4 ∨ x.1 = r + 5 ∨ x.1 = r + 6) with
          hx1 | hx1 | hx1 | hx1
      · rcases liftSet_domFull (d.hL₀_dom q₀ hq₀ hq₀pos) x hx1 with hm | ⟨y, hy, hadj⟩
        · left; exact Finset.mem_insert_of_mem hm
        · right; exact ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
      · right; refine ⟨⟨wr.1, by omega⟩, Finset.mem_insert_of_mem (mem_liftSet_iff.mpr ⟨wr, hwr, rfl⟩), ?_⟩
        right; right; right; right; right; right; right; right; left
        exact ⟨by dsimp [wr]; omega, by dsimp [wr]; omega⟩
      · right; refine ⟨z₃, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; right
        exact ⟨by omega, by dsimp [z₃]; omega⟩
      · left; exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx1))
    · rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      have hq₀pos : 0 < q₀.1 := by
        by_contra hle
        have h0 : q₀.1 = 0 := le_antisymm (not_lt.mp hle) (d.hL₀_pos q₀ hq₀)
        dsimp at hppos
        split_ifs at hppos <;> simp [h0] at hppos
      rcases (by omega : x.1 < r + 4 ∨ x.1 = r + 4 ∨ x.1 = r + 5 ∨ x.1 = r + 6) with
          hx1 | hx1 | hx1 | hx1
      · rcases liftSet_domFull (d.hL₀_dom q₀ hq₀ hq₀pos) x hx1 with hm | ⟨y, hy, hadj⟩
        · left; exact Finset.mem_insert_of_mem hm
        · right; exact ⟨y, Finset.mem_insert_of_mem hy, hadj⟩
      · right; refine ⟨z₂, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; right
        exact ⟨by omega, by dsimp [z₂]; omega⟩
      · left; exact Finset.mem_insert.mpr (Or.inl (Fin.ext hx1))
      · right; refine ⟨z₂, Finset.mem_insert_self _ _, ?_⟩
        right; right; right; right; right; right; right; right; left
        exact ⟨by dsimp [z₂]; omega, by dsimp [z₂]; omega⟩
  · intro x
    have hL₁_helper : ∀ (c : ℝ) (z : Fin (r + 7)) (L : List (ℝ × Finset (Fin (r + 4)))),
        x ≠ z →
        ((L.map (fun p => (c * p.1, insert z (liftSet r p.2)))).map
            (fun p => if x ∈ p.2 then p.1 else 0)).sum =
          c * (L.map (fun p => if x ∈ liftSet r p.2 then p.1 else 0)).sum := by
      intro c z L hxz
      rw [List.map_map, ← list_sum_map_mul]
      apply list_sum_map_congr; intro p _
      simp only [Function.comp_apply, Finset.mem_insert, hxz, false_or]
      split_ifs <;> ring
    have hL₁_const : ∀ (c : ℝ) (z : Fin (r + 7)) (L : List (ℝ × Finset (Fin (r + 4)))),
        x = z →
        ((L.map (fun p => (c * p.1, insert z (liftSet r p.2)))).map
            (fun p => if x ∈ p.2 then p.1 else 0)).sum =
          c * (L.map Prod.fst).sum := by
      intro c z L rfl
      rw [List.map_map, ← list_sum_map_mul]
      apply list_sum_map_congr; intro p _
      simp only [Function.comp_apply, Finset.mem_insert, true_or, if_true]
    rcases (by omega : x.1 < r + 4 ∨ x.1 = r + 4 ∨ x.1 = r + 5 ∨ x.1 = r + 6) with
        hx1 | hx1 | hx1 | hx1
    · have hnz1 : x ≠ z₁ := fun e => by have := congrArg Fin.val e; dsimp [z₁] at this; omega
      have hnz2 : x ≠ z₂ := fun e => by have := congrArg Fin.val e; dsimp [z₂] at this; omega
      have hnz3 : x ≠ z₃ := fun e => by have := congrArg Fin.val e; dsimp [z₃] at this; omega
      have hL₁_m : (L₁'.map (fun p => if x ∈ p.2 then p.1 else 0)).sum =
          (2 / 3 : ℝ) * (d.L₁.map (fun p => if (⟨x.1, hx1⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum +
          (1 / 3 : ℝ) * (L₀_minus.map (fun p => if (⟨x.1, hx1⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum := by
        simp only [L₁', List.map_append, List.sum_append]
        have ha := hL₁_helper (2 / 3) z₁ d.L₁ hnz1
        have hb := hL₁_helper (1 / 3) z₂ L₀_minus hnz2
        have hlifta := lift_list_marg d.L₁ x
        have hliftb := lift_list_marg L₀_minus x
        rw [dif_pos hx1] at hlifta hliftb
        rw [ha, hb, hlifta, hliftb]
      have hL₀_m : (L₀'.map (fun p => if x ∈ p.2 then p.1 else 0)).sum =
          (1 / 4 : ℝ) * (d.L₁.map (fun p => if (⟨x.1, hx1⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum +
          (1 / 2 : ℝ) * (L₀_plus.map (fun p => if (⟨x.1, hx1⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum +
          (1 / 4 : ℝ) * (L₀_minus.map (fun p => if (⟨x.1, hx1⟩ : Fin (r + 4)) ∈ p.2 then p.1 else 0)).sum := by
        simp only [L₀', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
            (fun p => if x ∈ p.2 then p.1 else 0)).sum =
            (1 / 4 : ℝ) * (d.L₁.map (fun p => if x ∈ liftSet r p.2 then p.1 else 0)).sum := by
          rw [List.map_map, ← list_sum_map_mul]; apply list_sum_map_congr; intro p _
          simp only [Function.comp_apply, Finset.mem_insert, hnz3, hnz1, false_or]; split_ifs <;> ring
        have hb := hL₁_helper (1 / 2) z₃ L₀_plus hnz3
        have hc := hL₁_helper (1 / 4) z₂ L₀_minus hnz2
        have hlifta := lift_list_marg d.L₁ x
        have hliftb := lift_list_marg L₀_plus x
        have hliftc := lift_list_marg L₀_minus x
        rw [dif_pos hx1] at hlifta hliftb hliftc
        rw [ha, hb, hc, hlifta, hliftb, hliftc]
      rw [hL₁_m, hL₀_m]
      have hcomb := hL₀_comb ⟨x.1, hx1⟩
      have hbase := d.hmarg ⟨x.1, hx1⟩
      linarith
    · have hxeq : x = z₁ := Fin.ext hx1
      subst hxeq
      have hnz1 : z₁ ≠ z₂ := by intro e; have := congrArg Fin.val e; dsimp [z₁, z₂] at this; omega
      have hnz3 : z₁ ≠ z₃ := by intro e; have := congrArg Fin.val e; dsimp [z₁, z₃] at this; omega
      have hnl1 : ∀ p ∈ L₀_minus, z₁ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₁] at hi; omega
      have hnl2 : ∀ p ∈ L₀_plus, z₁ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₁] at hi; omega
      have hL₁_m : (L₁'.map (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = (2 / 3 : ℝ) := by
        simp only [L₁', List.map_append, List.sum_append]
        have ha := hL₁_const (2 / 3) z₁ d.L₁ rfl
        have hb : ((L₀_minus.map (fun p => ((1 / 3 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
            (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz1, hnl1 p hp]
        rw [ha, hb, d.hL₁_sum]; norm_num
      have hL₀_m : (L₀'.map (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = (1 / 4 : ℝ) := by
        simp only [L₀', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
            (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = (1 / 4 : ℝ) * (d.L₁.map Prod.fst).sum := by
          rw [List.map_map, ← list_sum_map_mul]; apply list_sum_map_congr; intro p _
          simp only [Function.comp_apply, Finset.mem_insert, true_or, or_true, if_true]
        have hb : ((L₀_plus.map (fun p => ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2)))).map
            (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz3, hnl2 p hp]
        have hc : ((L₀_minus.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
            (fun p => if z₁ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz1, hnl1 p hp]
        rw [ha, hb, hc, d.hL₁_sum]; norm_num
      rw [hL₁_m, hL₀_m]; norm_num
    · have hxeq : x = z₂ := Fin.ext hx1
      subst hxeq
      have hnz1 : z₂ ≠ z₁ := by intro e; have := congrArg Fin.val e; dsimp [z₁, z₂] at this; omega
      have hnz3 : z₂ ≠ z₃ := by intro e; have := congrArg Fin.val e; dsimp [z₂, z₃] at this; omega
      have hnl1 : ∀ p ∈ d.L₁, z₂ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₂] at hi; omega
      have hnl2 : ∀ p ∈ L₀_plus, z₂ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₂] at hi; omega
      have hL₁_m : (L₁'.map (fun p => if z₂ ∈ p.2 then p.1 else 0)).sum = (1 / 3 : ℝ) := by
        simp only [L₁', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((2 / 3 : ℝ) * p.1, insert z₁ (liftSet r p.2)))).map
            (fun p => if z₂ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz1, hnl1 p hp]
        have hb := hL₁_const (1 / 3) z₂ L₀_minus rfl
        rw [ha, hb, hL₀m_sum]; norm_num
      have hL₀_m : (L₀'.map (fun p => if z₂ ∈ p.2 then p.1 else 0)).sum = (1 / 4 : ℝ) := by
        simp only [L₀', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
            (fun p => if z₂ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz3, hnz1, hnl1 p hp]
        have hb : ((L₀_plus.map (fun p => ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2)))).map
            (fun p => if z₂ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz3, hnl2 p hp]
        have hc := hL₁_const (1 / 4) z₂ L₀_minus rfl
        rw [ha, hb, hc, hL₀m_sum]; norm_num
      rw [hL₁_m, hL₀_m]; norm_num
    · have hxeq : x = z₃ := Fin.ext hx1
      subst hxeq
      have hnz1 : z₃ ≠ z₁ := by intro e; have := congrArg Fin.val e; dsimp [z₁, z₃] at this; omega
      have hnz2 : z₃ ≠ z₂ := by intro e; have := congrArg Fin.val e; dsimp [z₂, z₃] at this; omega
      have hnl1 : ∀ p ∈ d.L₁, z₃ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₃] at hi; omega
      have hnl2 : ∀ p ∈ L₀_minus, z₃ ∉ liftSet r p.2 := by
        intro p _ hm; rw [mem_liftSet_iff] at hm; rcases hm with ⟨i, _, hi⟩; dsimp [z₃] at hi; omega
      have hL₁_m : (L₁'.map (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = 0 := by
        simp only [L₁', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((2 / 3 : ℝ) * p.1, insert z₁ (liftSet r p.2)))).map
            (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz1, hnl1 p hp]
        have hb : ((L₀_minus.map (fun p => ((1 / 3 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
            (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz2, hnl2 p hp]
        rw [ha, hb, zero_add]
      have hL₀_m : (L₀'.map (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = (3 / 4 : ℝ) := by
        simp only [L₀', List.map_append, List.sum_append]
        have ha : ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
            (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = (1 / 4 : ℝ) * (d.L₁.map Prod.fst).sum := by
          rw [List.map_map, ← list_sum_map_mul]; apply list_sum_map_congr; intro p _
          simp only [Function.comp_apply, Finset.mem_insert, true_or, if_true]
        have hb := hL₁_const (1 / 2) z₃ L₀_plus rfl
        have hc : ((L₀_minus.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
            (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_; intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          simp [hnz2, hnl2 p hp]
        rw [ha, hb, hc, d.hL₁_sum, hL₀p_sum]; norm_num
      rw [hL₁_m, hL₀_m]; norm_num
  · simp only [L₀', List.map_append, List.sum_append]
    have ha : ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = (1 / 4 : ℝ) * (d.L₁.map Prod.fst).sum := by
      rw [List.map_map, ← list_sum_map_mul]; apply list_sum_map_congr; intro p _
      simp only [Function.comp_apply, Finset.mem_insert, true_or, if_true]
    have hb : ((L₀_plus.map (fun p => ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2)))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum = (1 / 2 : ℝ) * (L₀_plus.map Prod.fst).sum := by
      rw [List.map_map, ← list_sum_map_mul]; apply list_sum_map_congr; intro p _
      simp only [Function.comp_apply, Finset.mem_insert, true_or, if_true]
    have hc : ((L₀_minus.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum ≥ 0 := by
      refine List.sum_nonneg ?_; intro y hy
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      split_ifs
      · linarith [hL₀m_pos p hp]
      · exact le_rfl
    change (1 / 2 : ℝ) ≤
      ((d.L₁.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₃ (insert z₁ (liftSet r p.2))))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum +
      ((L₀_plus.map (fun p => ((1 / 2 : ℝ) * p.1, insert z₃ (liftSet r p.2)))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum +
      ((L₀_minus.map (fun p => ((1 / 4 : ℝ) * p.1, insert z₂ (liftSet r p.2)))).map
        (fun p => if z₃ ∈ p.2 then p.1 else 0)).sum
    rw [ha, hb, d.hL₁_sum, hL₀p_sum]
    linarith

private noncomputable def mkStemDist : (r : ℕ) → StemDist r
  | 0 => stemDist_base_zero
  | 1 => stemDist_base_one
  | 2 => stemDist_base_two
  | r + 3 => stemDist_step (mkStemDist r)

private lemma list_elem_le_sum {α : Type*} (L : List (ℝ × α)) (hpos : ∀ p ∈ L, 0 ≤ p.1)
    {q : ℝ × α} (hq : q ∈ L) : q.1 ≤ (L.map Prod.fst).sum := by
  induction L with
  | nil => simp at hq
  | cons a l ih =>
    simp only [List.mem_cons] at hq
    simp only [List.map_cons, List.sum_cons]
    rcases hq with rfl | hl
    · linarith [List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hpos b (List.mem_cons_of_mem q hb)]
    · linarith [hpos a (by simp), ih (fun b hb => hpos b (List.mem_cons_of_mem a hb)) hl]

lemma pendant_C4_stem_attachment {V : Type} (G : SimpleGraph V) (r : ℕ)
    (φ : Fin (r + 4) → V) (hinj : Function.Injective φ)
    (hadj : ∀ i j : Fin (r + 4), stemAdj r i j → G.Adj (φ i) (φ j))
    (v : V) (_hv_not : v ∉ Set.range φ)
    (hvx : G.Adj v (φ ⟨r + 3, by omega⟩))
    (wt : V → ℝ) (hwt : ∀ w, 0 ≤ wt w) :
    let S_sub : Finset V := Finset.univ.image φ
    ∃ D₀ D₁ : Finset V, D₀ ⊆ S_sub ∧ D₁ ⊆ S_sub ∧
      (∀ w ∈ S_sub, w ∈ D₀ ∨ ∃ u ∈ D₀, G.Adj u w) ∧
      (∀ w ∈ S_sub, w ∈ D₁ ∨ G.Adj v w ∨ ∃ u ∈ D₁, G.Adj u w) ∧
      4 * (∑ w ∈ D₀, wt w) + 3 * (∑ w ∈ D₁, wt w) ≤ 3 * (∑ w ∈ S_sub, wt w) := by
  intro S_sub
  let d := mkStemDist r
  have hwt_img : ∀ L : List (ℝ × Finset (Fin (r + 4))),
      (L.map (fun p => p.1 * ∑ w ∈ p.2.image φ, wt w)).sum =
      ∑ i : Fin (r + 4), wt (φ i) * (L.map (fun p => if i ∈ p.2 then p.1 else 0)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hsub : p.1 * ∑ w ∈ p.2.image φ, wt w =
          ∑ i : Fin (r + 4), wt (φ i) * (if i ∈ p.2 then p.1 else 0) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
        have hsum_ite : ∑ i ∈ p.2, p.1 * wt (φ i) =
            ∑ i : Fin (r + 4), (if i ∈ p.2 then p.1 * wt (φ i) else 0) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_ite]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hsub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  have havg_bound :
      (3 / 7 : ℝ) * (d.L₁.map (fun p => p.1 * ∑ w ∈ p.2.image φ, wt w)).sum +
      (4 / 7 : ℝ) * (d.L₀.map (fun p => p.1 * ∑ w ∈ p.2.image φ, wt w)).sum ≤
      (3 / 7 : ℝ) * ∑ w ∈ S_sub, wt w := by
    rw [hwt_img d.L₁, hwt_img d.L₀]
    have hsumS : ∑ w ∈ S_sub, wt w = ∑ i : Fin (r + 4), wt (φ i) :=
      Finset.sum_image (fun a _ b _ h => hinj h)
    rw [hsumS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmarg := d.hmarg i
    have hwi : 0 ≤ wt (φ i) := hwt (φ i)
    nlinarith
  have hmin_list : ∀ (L : List (ℝ × Finset (Fin (r + 4)))) (P : Finset (Fin (r + 4)) → Prop),
      (∀ p ∈ L, 0 ≤ p.1) → 0 < (L.map Prod.fst).sum →
      (∀ p ∈ L, 0 < p.1 → P p.2) →
      ∃ S : Finset (Fin (r + 4)), P S ∧
        (L.map Prod.fst).sum * (∑ w ∈ S.image φ, wt w) ≤
          (L.map (fun p => p.1 * ∑ w ∈ p.2.image φ, wt w)).sum := by
    intro L P hpos hsum hP
    induction L with
    | nil => simp at hsum
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons] at hsum ⊢
      have hp0 : 0 ≤ p.1 := hpos p (by simp)
      have hps0 : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hpos q (by simp [hq])
      have hpsP : ∀ q ∈ ps, 0 < q.1 → P q.2 := fun q hq => hP q (by simp [hq])
      have hps_sum_nonneg : 0 ≤ (ps.map Prod.fst).sum :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact hps0 q hq
      rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
      · rw [← hp_eq] at hsum ⊢
        rw [zero_add] at hsum
        obtain ⟨S, hPS, hSle⟩ := ih hps0 hsum hpsP
        refine ⟨S, hPS, ?_⟩
        rw [zero_add, zero_mul, zero_add]
        exact hSle
      · rcases eq_or_lt_of_le hps_sum_nonneg with hps_zero_eq | hps_pos
        · have h_all_zero : ∀ q ∈ ps, q.1 = 0 := by
            intro q hq
            have hq0 : 0 ≤ q.1 := hps0 q hq
            have hle : q.1 ≤ (ps.map Prod.fst).sum := list_elem_le_sum ps hps0 hq
            linarith
          have hps_w0 : (ps.map (fun q => q.1 * ∑ w ∈ q.2.image φ, wt w)).sum = 0 := by
            refine List.sum_eq_zero ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            rw [h_all_zero q hq, zero_mul]
          refine ⟨p.2, hP p (by simp) hp_pos, ?_⟩
          rw [← hps_zero_eq, hps_w0, add_zero, add_zero]
        · obtain ⟨S', hPS', hS'le⟩ := ih hps0 hps_pos hpsP
          by_cases hcmp : ∑ w ∈ p.2.image φ, wt w ≤ ∑ w ∈ S'.image φ, wt w
          · refine ⟨p.2, hP p (by simp) hp_pos, ?_⟩
            have hmul : (ps.map Prod.fst).sum * (∑ w ∈ p.2.image φ, wt w) ≤
                (ps.map Prod.fst).sum * (∑ w ∈ S'.image φ, wt w) :=
              mul_le_mul_of_nonneg_left hcmp hps_sum_nonneg
            linarith
          · refine ⟨S', hPS', ?_⟩
            have hlt : ∑ w ∈ S'.image φ, wt w < ∑ w ∈ p.2.image φ, wt w := lt_of_not_ge hcmp
            have hmul : p.1 * (∑ w ∈ S'.image φ, wt w) ≤ p.1 * (∑ w ∈ p.2.image φ, wt w) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) hp0
            linarith
  obtain ⟨S₀, hS₀dom, hS₀le⟩ := hmin_list d.L₀ (DomFull r) d.hL₀_pos (by linarith [d.hL₀_sum]) d.hL₀_dom
  obtain ⟨S₁, hS₁dom, hS₁le⟩ := hmin_list d.L₁ (DomStem r) d.hL₁_pos (by linarith [d.hL₁_sum]) d.hL₁_dom
  rw [d.hL₀_sum, one_mul] at hS₀le
  rw [d.hL₁_sum, one_mul] at hS₁le
  refine ⟨S₀.image φ, S₁.image φ, Finset.image_subset_image (Finset.subset_univ _),
    Finset.image_subset_image (Finset.subset_univ _), ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    rcases hS₀dom i with hi | ⟨j, hj, hij⟩
    · left; exact Finset.mem_image_of_mem φ hi
    · right; exact ⟨φ j, Finset.mem_image_of_mem φ hj, hadj j i hij⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    by_cases hlast : i.1 < r + 3
    · rcases hS₁dom i hlast with hi | ⟨j, hj, hij⟩
      · left; exact Finset.mem_image_of_mem φ hi
      · right; right; exact ⟨φ j, Finset.mem_image_of_mem φ hj, hadj j i hij⟩
    · have hi_eq : i = ⟨r + 3, by omega⟩ := Fin.ext (show i.1 = r + 3 by have := i.2; omega)
      rw [hi_eq]
      right; left; exact hvx
  · linarith

private lemma list_sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have hs : ∑ i : Fin (l.length + 1), f (a :: l)[i] =
        f (a :: l)[(0 : Fin (l.length + 1))] + ∑ i : Fin l.length, f (a :: l)[i.succ] :=
      Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f (a :: l)[i])
    change ∑ i : Fin (l.length + 1), f (a :: l)[i] = f a + (l.map f).sum
    rw [hs, ← ih]
    rfl

private lemma sum_prod_ite_left {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (f : I → ℝ) (g : J → ℝ) (P : I → Prop) [DecidablePred P] :
    ∑ i : I, ∑ j : J, (if P i then c * f i * g j else 0) =
      c * (∑ i : I, if P i then f i else 0) * (∑ j : J, g j) := by
  have h1 : ∀ i : I, ∑ j : J, (if P i then c * f i * g j else 0) =
      (c * (if P i then f i else 0)) * ∑ j : J, g j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma sum_prod_ite_right {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (f : I → ℝ) (g : J → ℝ) (Q : J → Prop) [DecidablePred Q] :
    ∑ i : I, ∑ j : J, (if Q j then c * f i * g j else 0) =
      c * (∑ i : I, f i) * (∑ j : J, if Q j then g j else 0) := by
  have h1 : ∀ i : I, ∑ j : J, (if Q j then c * f i * g j else 0) =
      (c * f i) * ∑ j : J, (if Q j then g j else 0) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]

private lemma ite_or_eq_add {P Q : Prop} [Decidable P] [Decidable Q] (x : ℝ) :
    (if P ∨ Q then x else 0) = (if P then x else 0) + (if ¬P ∧ Q then x else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_and_mul_eq {P Q : Prop} [Decidable P] [Decidable Q] (c a b : ℝ) :
    (if P ∧ Q then c * a * b else 0) = (if P then c * a * (if Q then b else 0) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma barbell_marg_phi1_three {V : Type} [Fintype V] (r' : ℕ)
    (d₁ : StemDist 0) (d₂ : StemDist r')
    (hd₁_last : (3 / 7 : ℝ) * (d₁.L₁.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum +
      (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum ≤ 2 / 7)
    (φ₁ : Fin 4 → V) (w₁ : V) (φ₂ : Fin (r' + 4) → V)
    (hdisj₁₂ : ∀ i j, φ₁ i ≠ φ₂ j)
    (hdisj₁w : ∀ i, φ₁ i ≠ w₁)
    (hinj₁ : Function.Injective φ₁) :
    let last₂ : Fin (r' + 4) := ⟨r' + 3, by omega⟩
    let u₁ : V := φ₁ 3
    let μ₁ : Fin d₁.L₁.length × Fin d₂.L₁.length → ℝ := fun (i, j) => (3 / 7 : ℝ) * d₁.L₁[i].1 * d₂.L₁[j].1
    let μ₀ : Fin d₁.L₀.length × Fin d₂.L₀.length → ℝ := fun (i, j) => (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1
    let D₁ : Fin d₁.L₁.length × Fin d₂.L₁.length → Finset V :=
      fun (i, j) => insert w₁ (d₁.L₁[i].2.image φ₁ ∪ d₂.L₁[j].2.image φ₂)
    let D₀ : Fin d₁.L₀.length × Fin d₂.L₀.length → Finset V := fun (i, j) =>
      let S := d₁.L₀[i].2.image φ₁ ∪ d₂.L₀[j].2.image φ₂
      if (3 : Fin 4) ∉ d₁.L₀[i].2 ∧ last₂ ∉ d₂.L₀[j].2 then insert u₁ S else S
    (∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length, if φ₁ 3 ∈ D₁ (i, j) then μ₁ (i, j) else 0) +
    (∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length, if φ₁ 3 ∈ D₀ (i, j) then μ₀ (i, j) else 0) ≤ 3 / 7 := by
  intro last₂ u₁ μ₁ μ₀ D₁ D₀
  have hsum_L₂₁ : ∑ j : Fin d₂.L₁.length, d₂.L₁[j].1 = 1 :=
    (list_sum_map_eq_sum_fin d₂.L₁ Prod.fst).trans d₂.hL₁_sum
  have hsum_L₂₀ : ∑ j : Fin d₂.L₀.length, d₂.L₀[j].1 = 1 :=
    (list_sum_map_eq_sum_fin d₂.L₀ Prod.fst).trans d₂.hL₀_sum
  have hl : ∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length,
      (if φ₁ 3 ∈ D₁ (i, j) then μ₁ (i, j) else 0) =
      (3 / 7 : ℝ) * (d₁.L₁.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum := by
    have hiff : ∀ i j, φ₁ 3 ∈ D₁ (i, j) ↔ (3 : Fin 4) ∈ d₁.L₁[i].2 := fun i j => by
      dsimp only [D₁]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, hdisj₁w 3, false_or,
        hinj₁.eq_iff, exists_eq_right]
      exact ⟨fun h => h.elim id (fun ⟨b, _, hb⟩ => absurd hb.symm (hdisj₁₂ 3 b)), Or.inl⟩
    simp_rw [hiff]
    dsimp only [μ₁]
    rw [sum_prod_ite_left (3 / 7 : ℝ) (fun i : Fin d₁.L₁.length => d₁.L₁[i].1)
      (fun j : Fin d₂.L₁.length => d₂.L₁[j].1) (fun i : Fin d₁.L₁.length => (3 : Fin 4) ∈ d₁.L₁[i].2),
      hsum_L₂₁, mul_one]
    congr 1
    exact list_sum_map_eq_sum_fin d₁.L₁ (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)
  have hr : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
      (if φ₁ 3 ∈ D₀ (i, j) then μ₀ (i, j) else 0) =
      (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum +
      (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum *
        (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum := by
    have hiff : ∀ i j, φ₁ 3 ∈ D₀ (i, j) ↔
        (3 : Fin 4) ∈ d₁.L₀[i].2 ∨ last₂ ∉ d₂.L₀[j].2 := fun i j => by
      dsimp only [D₀]; split_ifs with h
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_or, u₁]
        exact ⟨fun _ => Or.inr h.2, fun _ => trivial⟩
      · push Not at h
        simp only [Finset.mem_union, Finset.mem_image, hinj₁.eq_iff, exists_eq_right]
        exact ⟨fun hx => Or.inl (hx.elim id fun ⟨b, _, hb⟩ => absurd hb.symm (hdisj₁₂ 3 b)),
          fun h3l => Or.inl (h3l.elim id fun hl => by by_contra h3; exact hl (h h3))⟩
    simp_rw [hiff]
    have hterm : ∀ i j, (if (3 : Fin 4) ∈ d₁.L₀[i].2 ∨ last₂ ∉ d₂.L₀[j].2 then
        μ₀ (i, j) else 0) =
        (if (3 : Fin 4) ∈ d₁.L₀[i].2 then (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1 else 0) +
        (if (3 : Fin 4) ∉ d₁.L₀[i].2 ∧ last₂ ∉ d₂.L₀[j].2 then
          (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1 else 0) :=
      fun i j => ite_or_eq_add (μ₀ (i, j))
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
        (if (3 : Fin 4) ∈ d₁.L₀[i].2 then (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1 else 0) =
        (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum := by
      rw [sum_prod_ite_left (4 / 7 : ℝ) (fun i : Fin d₁.L₀.length => d₁.L₀[i].1)
        (fun j : Fin d₂.L₀.length => d₂.L₀[j].1)
        (fun i : Fin d₁.L₀.length => (3 : Fin 4) ∈ d₁.L₀[i].2), hsum_L₂₀, mul_one]
      congr 1
      exact list_sum_map_eq_sum_fin d₁.L₀ (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)
    have hB : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
        (if (3 : Fin 4) ∉ d₁.L₀[i].2 ∧ last₂ ∉ d₂.L₀[j].2 then
          (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1 else 0) =
        (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum *
          (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum := by
      have hfac : ∀ (i : Fin d₁.L₀.length) (j : Fin d₂.L₀.length),
          (if (3 : Fin 4) ∉ d₁.L₀[i].2 ∧ last₂ ∉ d₂.L₀[j].2 then
            (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1 else 0) =
          (if (3 : Fin 4) ∉ d₁.L₀[i].2 then
            (4 / 7 : ℝ) * d₁.L₀[i].1 * (if last₂ ∉ d₂.L₀[j].2 then d₂.L₀[j].1 else 0)
          else 0) :=
        fun i j => ite_and_mul_eq (4 / 7 : ℝ) d₁.L₀[i].1 d₂.L₀[j].1
      simp_rw [hfac]
      rw [sum_prod_ite_left (4 / 7 : ℝ) (fun i : Fin d₁.L₀.length => d₁.L₀[i].1)
        (fun j : Fin d₂.L₀.length => if last₂ ∉ d₂.L₀[j].2 then d₂.L₀[j].1 else 0)
        (fun i : Fin d₁.L₀.length => (3 : Fin 4) ∉ d₁.L₀[i].2)]
      congr 1
      · congr 1
        exact list_sum_map_eq_sum_fin d₁.L₀ (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)
      · exact list_sum_map_eq_sum_fin d₂.L₀ (fun p => if last₂ ∉ p.2 then p.1 else 0)
    rw [hA, hB]
  have hcomp₁ : (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum =
      1 - (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum := by
    have hadd : (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum +
        (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum =
        (d₁.L₀.map Prod.fst).sum := by
      rw [← list_sum_map_add]; apply list_sum_map_congr; intro p _; split_ifs <;> ring
    linarith [d₁.hL₀_sum]
  have hcomp₂ : (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum ≤ 1 / 2 := by
    have hadd : (d₂.L₀.map (fun p => if last₂ ∈ p.2 then p.1 else 0)).sum +
        (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum =
        (d₂.L₀.map Prod.fst).sum := by
      rw [← list_sum_map_add]; apply list_sum_map_congr; intro p _; split_ifs <;> ring
    linarith [d₂.hL₀_sum, d₂.hlast]
  have hnonneg₁ : 0 ≤ (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum := by
    refine List.sum_nonneg ?_; intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    split_ifs <;> first | exact le_refl (0 : ℝ) | exact d₁.hL₀_pos p hp
  have hnonneg₂ : 0 ≤ (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum := by
    refine List.sum_nonneg ?_; intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    split_ifs <;> first | exact le_refl (0 : ℝ) | exact d₂.hL₀_pos p hp
  have hlast₁ : (1 / 2 : ℝ) ≤ (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum :=
    d₁.hlast
  have h1 : (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum ≤ 1 / 2 := by
    linarith
  have hmul : (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum *
      (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum ≤
      (4 / 7 : ℝ) * (1 / 2) * (1 / 2) := by
    have h12 : (d₁.L₀.map (fun p => if (3 : Fin 4) ∉ p.2 then p.1 else 0)).sum *
        (d₂.L₀.map (fun p => if last₂ ∉ p.2 then p.1 else 0)).sum ≤ (1 / 2) * (1 / 2) :=
      mul_le_mul h1 hcomp₂ hnonneg₂ (by norm_num)
    nlinarith
  rw [hl, hr]
  linarith

private lemma good_barbell_pos_aux {V : Type} [Fintype V] (G : SimpleGraph V) (r' : ℕ)
    (d₁ : StemDist 0) (d₂ : StemDist r')
    (hd₁_last : (3 / 7 : ℝ) * (d₁.L₁.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum +
      (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if (3 : Fin 4) ∈ p.2 then p.1 else 0)).sum ≤ 2 / 7)
    (φ₁ : Fin 4 → V) (w₁ : V) (φ₂ : Fin (r' + 4) → V)
    (hdisj₁₂ : ∀ i j, φ₁ i ≠ φ₂ j)
    (hdisj₁w : ∀ i, φ₁ i ≠ w₁)
    (hdisj₂w : ∀ j, φ₂ j ≠ w₁)
    (hinj₁ : Function.Injective φ₁) (hinj₂ : Function.Injective φ₂)
    (hcov : ∀ w : V, w = w₁ ∨ (∃ i, φ₁ i = w) ∨ (∃ j, φ₂ j = w))
    (hadj₁ : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φ₁ i) (φ₁ j))
    (hadj₂ : ∀ i j : Fin (r' + 4), stemAdj r' i j → G.Adj (φ₂ i) (φ₂ j))
    (hbridge₁ : G.Adj (φ₁ 3) w₁)
    (hbridge₂ : G.Adj (φ₂ ⟨r' + 3, by omega⟩) w₁) :
    Good G := by
  let last₂ : Fin (r' + 4) := ⟨r' + 3, by omega⟩
  let u₁ : V := φ₁ 3
  let Ω := (Fin d₁.L₁.length × Fin d₂.L₁.length) ⊕ (Fin d₁.L₀.length × Fin d₂.L₀.length)
  let μ : Ω → ℝ := fun
    | Sum.inl (i, j) => (3 / 7 : ℝ) * d₁.L₁[i].1 * d₂.L₁[j].1
    | Sum.inr (i, j) => (4 / 7 : ℝ) * d₁.L₀[i].1 * d₂.L₀[j].1
  let D : Ω → Finset V := fun
    | Sum.inl (i, j) => insert w₁ (d₁.L₁[i].2.image φ₁ ∪ d₂.L₁[j].2.image φ₂)
    | Sum.inr (i, j) =>
        let S := d₁.L₀[i].2.image φ₁ ∪ d₂.L₀[j].2.image φ₂
        if (3 : Fin 4) ∉ d₁.L₀[i].2 ∧ last₂ ∉ d₂.L₀[j].2 then insert u₁ S else S
  have hsum_L₁₁ : ∑ i : Fin d₁.L₁.length, d₁.L₁[i].1 = 1 :=
    (list_sum_map_eq_sum_fin d₁.L₁ Prod.fst).trans d₁.hL₁_sum
  have hsum_L₂₁ : ∑ j : Fin d₂.L₁.length, d₂.L₁[j].1 = 1 :=
    (list_sum_map_eq_sum_fin d₂.L₁ Prod.fst).trans d₂.hL₁_sum
  have hsum_L₁₀ : ∑ i : Fin d₁.L₀.length, d₁.L₀[i].1 = 1 :=
    (list_sum_map_eq_sum_fin d₁.L₀ Prod.fst).trans d₁.hL₀_sum
  have hsum_L₂₀ : ∑ j : Fin d₂.L₀.length, d₂.L₀[j].1 = 1 :=
    (list_sum_map_eq_sum_fin d₂.L₀ Prod.fst).trans d₂.hL₀_sum
  apply good_of_finDist G μ D
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · have := d₁.hL₁_pos _ (List.getElem_mem i.2); have := d₂.hL₁_pos _ (List.getElem_mem j.2)
      dsimp only [μ]; positivity
    · have := d₁.hL₀_pos _ (List.getElem_mem i.2); have := d₂.hL₀_pos _ (List.getElem_mem j.2)
      dsimp only [μ]; positivity
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hl : ∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length, μ (Sum.inl (i, j)) = 3 / 7 := by
      dsimp only [μ]
      simp_rw [mul_assoc, ← Finset.mul_sum, hsum_L₂₁, mul_one, hsum_L₁₁, mul_one]
    have hr : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length, μ (Sum.inr (i, j)) = 4 / 7 := by
      dsimp only [μ]
      simp_rw [mul_assoc, ← Finset.mul_sum, hsum_L₂₀, mul_one, hsum_L₁₀, mul_one]
    rw [hl, hr]; norm_num
  · rintro (⟨i, j⟩ | ⟨i, j⟩) hpos w
    · have hi_pos : 0 < d₁.L₁[i].1 := by
        by_contra hle
        have h0 : d₁.L₁[i].1 = 0 := le_antisymm (not_lt.mp hle) (d₁.hL₁_pos _ (List.getElem_mem i.2))
        dsimp only [μ] at hpos; rw [h0] at hpos; linarith
      have hj_pos : 0 < d₂.L₁[j].1 := by
        by_contra hle
        have h0 : d₂.L₁[j].1 = 0 := le_antisymm (not_lt.mp hle) (d₂.hL₁_pos _ (List.getElem_mem j.2))
        dsimp only [μ] at hpos; rw [h0] at hpos; linarith
      rcases hcov w with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩
      · left; exact Finset.mem_insert_self _ _
      · by_cases ha : a.1 < 3
        · rcases d₁.hL₁_dom _ (List.getElem_mem i.2) hi_pos a ha with hm | ⟨k, hk, hadj⟩
          · left; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
          · right; exact ⟨φ₁ k, Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ hk)), hadj₁ k a hadj⟩
        · have haeq : a = 3 := Fin.ext (by have := a.2; omega)
          subst haeq; right; exact ⟨w₁, Finset.mem_insert_self _ _, hbridge₁.symm⟩
      · by_cases hb : b.1 < r' + 3
        · rcases d₂.hL₁_dom _ (List.getElem_mem j.2) hj_pos b hb with hm | ⟨k, hk, hadj⟩
          · left; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
          · right; exact ⟨φ₂ k, Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hk)), hadj₂ k b hadj⟩
        · have hbeq : b = last₂ := Fin.ext (show b.1 = r' + 3 by have := b.2; omega)
          rw [hbeq]; right; exact ⟨w₁, Finset.mem_insert_self _ _, hbridge₂.symm⟩
    · have hi_pos : 0 < d₁.L₀[i].1 := by
        by_contra hle
        have h0 : d₁.L₀[i].1 = 0 := le_antisymm (not_lt.mp hle) (d₁.hL₀_pos _ (List.getElem_mem i.2))
        dsimp only [μ] at hpos; rw [h0] at hpos; linarith
      have hj_pos : 0 < d₂.L₀[j].1 := by
        by_contra hle
        have h0 : d₂.L₀[j].1 = 0 := le_antisymm (not_lt.mp hle) (d₂.hL₀_pos _ (List.getElem_mem j.2))
        dsimp only [μ] at hpos; rw [h0] at hpos; linarith
      have hsub_mem : ∀ x, x ∈ d₁.L₀[i].2.image φ₁ ∪ d₂.L₀[j].2.image φ₂ → x ∈ D (Sum.inr (i, j)) := by
        intro x hx; dsimp only [D]; split_ifs
        · exact Finset.mem_insert_of_mem hx
        · exact hx
      rcases hcov w with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩
      · by_cases h3 : (3 : Fin 4) ∈ d₁.L₀[i].2
        · right; exact ⟨u₁, hsub_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h3)), hbridge₁⟩
        · by_cases hl : last₂ ∈ d₂.L₀[j].2
          · right; exact ⟨φ₂ last₂, hsub_mem _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hl)), hbridge₂⟩
          · right; refine ⟨u₁, ?_, hbridge₁⟩
            dsimp only [D]; rw [if_pos ⟨h3, hl⟩]; exact Finset.mem_insert_self _ _
      · rcases d₁.hL₀_dom _ (List.getElem_mem i.2) hi_pos a with hm | ⟨k, hk, hadj⟩
        · left; exact hsub_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
        · right; exact ⟨φ₁ k, hsub_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)),
            hadj₁ k a hadj⟩
      · rcases d₂.hL₀_dom _ (List.getElem_mem j.2) hj_pos b with hm | ⟨k, hk, hadj⟩
        · left; exact hsub_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
        · right; exact ⟨φ₂ k, hsub_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)),
            hadj₂ k b hadj⟩
  · intro v
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rcases hcov v with hv | ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [hv]
      have hl : ∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length,
          (if w₁ ∈ D (Sum.inl (i, j)) then μ (Sum.inl (i, j)) else 0) = 3 / 7 := by
        have hmem : ∀ i j, w₁ ∈ D (Sum.inl (i, j)) := fun i j => Finset.mem_insert_self _ _
        simp_rw [hmem, if_true]
        dsimp only [μ]
        simp_rw [mul_assoc, ← Finset.mul_sum, hsum_L₂₁, mul_one, hsum_L₁₁, mul_one]
      have hr : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
          (if w₁ ∈ D (Sum.inr (i, j)) then μ (Sum.inr (i, j)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hnot : w₁ ∉ D (Sum.inr (i, j)) := by
          dsimp only [D]; split_ifs
          · simp only [u₁, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or]
            refine ⟨(hdisj₁w 3).symm, ⟨?_, ?_⟩⟩
            · rintro ⟨x, _, hx⟩; exact hdisj₁w x hx
            · rintro ⟨y, _, hy⟩; exact hdisj₂w y hy
          · simp only [Finset.mem_union, Finset.mem_image, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨x, _, hx⟩; exact hdisj₁w x hx
            · rintro ⟨y, _, hy⟩; exact hdisj₂w y hy
        rw [if_neg hnot]
      rw [hl, hr]; norm_num
    · by_cases ha3 : a = 3
      · subst ha3
        exact barbell_marg_phi1_three r' d₁ d₂ hd₁_last φ₁ w₁ φ₂ hdisj₁₂ hdisj₁w hinj₁
      · have hl : ∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length,
            (if φ₁ a ∈ D (Sum.inl (i, j)) then μ (Sum.inl (i, j)) else 0) =
            (3 / 7 : ℝ) * (d₁.L₁.map (fun p => if a ∈ p.2 then p.1 else 0)).sum := by
          have hiff : ∀ i j, φ₁ a ∈ D (Sum.inl (i, j)) ↔ a ∈ d₁.L₁[i].2 := fun i j => by
            dsimp only [D]
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, hdisj₁w a, false_or,
              hinj₁.eq_iff, exists_eq_right]
            constructor
            · rintro (h | ⟨b, _, hb⟩)
              · exact h
              · exact absurd hb.symm (hdisj₁₂ a b)
            · intro h; exact Or.inl h
          simp_rw [hiff]
          dsimp only [μ]
          rw [sum_prod_ite_left (3 / 7 : ℝ) (fun i : Fin d₁.L₁.length => d₁.L₁[i].1)
            (fun j : Fin d₂.L₁.length => d₂.L₁[j].1) (fun i : Fin d₁.L₁.length => a ∈ d₁.L₁[i].2),
            hsum_L₂₁, mul_one]
          congr 1
          exact list_sum_map_eq_sum_fin d₁.L₁ (fun p => if a ∈ p.2 then p.1 else 0)
        have hr : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
            (if φ₁ a ∈ D (Sum.inr (i, j)) then μ (Sum.inr (i, j)) else 0) =
            (4 / 7 : ℝ) * (d₁.L₀.map (fun p => if a ∈ p.2 then p.1 else 0)).sum := by
          have hiff : ∀ i j, φ₁ a ∈ D (Sum.inr (i, j)) ↔ a ∈ d₁.L₀[i].2 := fun i j => by
            dsimp only [D]; split_ifs
            · simp only [u₁, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                hinj₁.eq_iff, exists_eq_right, ha3, false_or]
              exact ⟨fun h => h.elim id (fun ⟨b, _, hb⟩ => absurd hb.symm (hdisj₁₂ a b)), Or.inl⟩
            · simp only [Finset.mem_union, Finset.mem_image, hinj₁.eq_iff, exists_eq_right]
              exact ⟨fun h => h.elim id (fun ⟨b, _, hb⟩ => absurd hb.symm (hdisj₁₂ a b)), Or.inl⟩
          simp_rw [hiff]
          dsimp only [μ]
          rw [sum_prod_ite_left (4 / 7 : ℝ) (fun i : Fin d₁.L₀.length => d₁.L₀[i].1)
            (fun j : Fin d₂.L₀.length => d₂.L₀[j].1) (fun i : Fin d₁.L₀.length => a ∈ d₁.L₀[i].2),
            hsum_L₂₀, mul_one]
          congr 1
          exact list_sum_map_eq_sum_fin d₁.L₀ (fun p => if a ∈ p.2 then p.1 else 0)
        rw [hl, hr]; exact d₁.hmarg a
    · have hl : ∑ i : Fin d₁.L₁.length, ∑ j : Fin d₂.L₁.length,
          (if φ₂ b ∈ D (Sum.inl (i, j)) then μ (Sum.inl (i, j)) else 0) =
          (3 / 7 : ℝ) * (d₂.L₁.map (fun p => if b ∈ p.2 then p.1 else 0)).sum := by
        have hiff : ∀ i j, φ₂ b ∈ D (Sum.inl (i, j)) ↔ b ∈ d₂.L₁[j].2 := fun i j => by
          dsimp only [D]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, hdisj₂w b, false_or,
            hinj₂.eq_iff, exists_eq_right]
          exact ⟨fun h => h.elim (fun ⟨a, _, ha⟩ => absurd ha (hdisj₁₂ a b)) id, Or.inr⟩
        simp_rw [hiff]
        dsimp only [μ]
        rw [sum_prod_ite_right (3 / 7 : ℝ) (fun i : Fin d₁.L₁.length => d₁.L₁[i].1)
          (fun j : Fin d₂.L₁.length => d₂.L₁[j].1) (fun j : Fin d₂.L₁.length => b ∈ d₂.L₁[j].2),
          hsum_L₁₁, mul_one]
        congr 1
        exact list_sum_map_eq_sum_fin d₂.L₁ (fun p => if b ∈ p.2 then p.1 else 0)
      have hr : ∑ i : Fin d₁.L₀.length, ∑ j : Fin d₂.L₀.length,
          (if φ₂ b ∈ D (Sum.inr (i, j)) then μ (Sum.inr (i, j)) else 0) =
          (4 / 7 : ℝ) * (d₂.L₀.map (fun p => if b ∈ p.2 then p.1 else 0)).sum := by
        have hiff : ∀ i j, φ₂ b ∈ D (Sum.inr (i, j)) ↔ b ∈ d₂.L₀[j].2 := fun i j => by
          dsimp only [D]; split_ifs
          · simp only [u₁, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              (hdisj₁₂ 3 b).symm, false_or, hinj₂.eq_iff, exists_eq_right]
            exact ⟨fun h => h.elim (fun ⟨a, _, ha⟩ => absurd ha (hdisj₁₂ a b)) id, Or.inr⟩
          · simp only [Finset.mem_union, Finset.mem_image, hinj₂.eq_iff, exists_eq_right]
            exact ⟨fun h => h.elim (fun ⟨a, _, ha⟩ => absurd ha (hdisj₁₂ a b)) id, Or.inr⟩
        simp_rw [hiff]
        dsimp only [μ]
        rw [sum_prod_ite_right (4 / 7 : ℝ) (fun i : Fin d₁.L₀.length => d₁.L₀[i].1)
          (fun j : Fin d₂.L₀.length => d₂.L₀[j].1) (fun j : Fin d₂.L₀.length => b ∈ d₂.L₀[j].2),
          hsum_L₁₀, mul_one]
        congr 1
        exact list_sum_map_eq_sum_fin d₂.L₀ (fun p => if b ∈ p.2 then p.1 else 0)
      rw [hl, hr]; exact d₂.hmarg b

/-- Barbell graph with `r ≥ 1` (`C₄ — w₁ — ... — w_r — C₄`) is `Good`. -/
lemma good_barbell_pos {V : Type} [Fintype V] (G : SimpleGraph V) (r' : ℕ)
    (φ₁ : Fin 4 → V) (w₁ : V) (φ₂ : Fin (r' + 4) → V)
    (hdisj₁₂ : ∀ i j, φ₁ i ≠ φ₂ j)
    (hdisj₁w : ∀ i, φ₁ i ≠ w₁)
    (hdisj₂w : ∀ j, φ₂ j ≠ w₁)
    (hinj₁ : Function.Injective φ₁) (hinj₂ : Function.Injective φ₂)
    (hcov : ∀ w : V, w = w₁ ∨ (∃ i, φ₁ i = w) ∨ (∃ j, φ₂ j = w))
    (hadj₁ : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φ₁ i) (φ₁ j))
    (hadj₂ : ∀ i j : Fin (r' + 4), stemAdj r' i j → G.Adj (φ₂ i) (φ₂ j))
    (hbridge₁ : G.Adj (φ₁ 3) w₁)
    (hbridge₂ : G.Adj (φ₂ ⟨r' + 3, by omega⟩) w₁) :
    Good G :=
  good_barbell_pos_aux G r' stemDist_base_zero (mkStemDist r') stemDist_base_zero_last
    φ₁ w₁ φ₂ hdisj₁₂ hdisj₁w hdisj₂w hinj₁ hinj₂ hcov hadj₁ hadj₂ hbridge₁ hbridge₂

/-! ## Step 4–6: Structural reduction and main theorem -/

private lemma nat_add_mod_iff_sub_mod {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    (a + b) % m = c ↔ a = (c + m - b) % m := by
  by_cases h1 : a + b < m <;> by_cases h2 : b ≤ c
  · have h3 : c + m - b = m + (c - b) := by omega
    rw [Nat.mod_eq_of_lt h1, h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1' : a + b - m < m := by omega
    have h3 : c + m - b = m + (c - b) := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', h3, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1' : a + b - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt (by omega)]
    omega

private lemma good_of_cycle {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hm : m = 3 ∨ 5 ≤ m) (φ : Fin m → V) (hinj : Function.Injective φ)
    (hsurj : Function.Surjective φ)
    (hadj : ∀ i : Fin m, G.Adj (φ i) (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    Good G := by
  have hmpos : 0 < m := by omega
  let q : ℕ := (m + 2) / 3
  let S₀ : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.1 % 3 = 0)
  have hS₀_eq : S₀ = Finset.univ.image (fun t : Fin q => ⟨3 * t.1, by have := t.2; dsimp [q] at *; omega⟩) := by
    ext j
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · intro hmod
      refine ⟨⟨j.1 / 3, by have := j.2; dsimp [q]; omega⟩, by dsimp; omega⟩
    · rintro ⟨t, ht⟩; omega
  have hS₀_card : S₀.card = q := by
    rw [hS₀_eq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  have hcard_ineq : 7 * S₀.card ≤ 3 * m := by
    rw [hS₀_card]; dsimp [q]; rcases hm with rfl | h5 <;> omega
  let D : Fin m → Finset V := fun k =>
    S₀.image (fun j : Fin m => φ ⟨(j.1 + k.1) % m, Nat.mod_lt _ hmpos⟩)
  let μ : Fin m → ℝ := fun _ => 1 / (m : ℝ)
  apply good_of_finDist G μ D
  · intro _; positivity
  · simp [μ, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · intro k _ v
    obtain ⟨i, rfl⟩ := hsurj v
    let j : Fin m := ⟨(i.1 + m - k.1) % m, Nat.mod_lt _ hmpos⟩
    have hj_add : (j.1 + k.1) % m = i.1 := by
      exact (nat_add_mod_iff_sub_mod j.2 k.2 i.2).mpr rfl
    rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with hmod | hmod | hmod
    · left
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩, ?_⟩
      congr 1; exact Fin.ext hj_add
    · have hj1 : j.1 ≥ 1 := by omega
      let j' : Fin m := ⟨j.1 - 1, by omega⟩
      have hj'mem : j' ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j']; omega⟩
      let idx' : Fin m := ⟨(j'.1 + k.1) % m, Nat.mod_lt _ hmpos⟩
      have hsucc : (idx'.1 + 1) % m = i.1 := by
        dsimp [idx', j']
        rw [← hj_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      right
      refine ⟨φ idx', Finset.mem_image.mpr ⟨j', hj'mem, rfl⟩, ?_⟩
      have hadj' := hadj idx'
      rwa [show (⟨(idx'.1 + 1) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = i from Fin.ext hsucc] at hadj'
    · by_cases hjm : j.1 + 1 < m
      · let j' : Fin m := ⟨j.1 + 1, hjm⟩
        have hj'mem : j' ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j']; omega⟩
        let idx' : Fin m := ⟨(j'.1 + k.1) % m, Nat.mod_lt _ hmpos⟩
        have hsucc : (i.1 + 1) % m = idx'.1 := by
          dsimp [idx', j']
          rw [← hj_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        right
        refine ⟨φ idx', Finset.mem_image.mpr ⟨j', hj'mem, rfl⟩, ?_⟩
        have hadj' := (hadj i).symm
        rwa [show (⟨(i.1 + 1) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = idx' from Fin.ext hsucc] at hadj'
      · have hj_eq : j.1 + 1 = m := by have := j.2; omega
        let j' : Fin m := ⟨0, hmpos⟩
        have hj'mem : j' ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) % 3 = 0 from rfl⟩
        let idx' : Fin m := ⟨(j'.1 + k.1) % m, Nat.mod_lt _ hmpos⟩
        have hsucc : (i.1 + 1) % m = idx'.1 := by
          dsimp [idx', j']
          rw [← hj_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show j.1 + k.1 + 1 = (j.1 + 1) + k.1 by omega, hj_eq, Nat.add_mod_left, zero_add]
        right
        refine ⟨φ idx', Finset.mem_image.mpr ⟨j', hj'mem, rfl⟩, ?_⟩
        have hadj' := (hadj i).symm
        rwa [show (⟨(i.1 + 1) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = idx' from Fin.ext hsucc] at hadj'
  · intro v
    obtain ⟨i, rfl⟩ := hsurj v
    let g_inv : Fin m → Fin m := fun k => ⟨(i.1 + m - k.1) % m, Nat.mod_lt _ hmpos⟩
    have hiff : ∀ k : Fin m, φ i ∈ D k ↔ g_inv k ∈ S₀ := by
      intro k
      dsimp only [D]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hjeq⟩
        have heq : j.1 = (i.1 + m - k.1) % m :=
          (nat_add_mod_iff_sub_mod j.2 k.2 i.2).mp (congrArg Fin.val (hinj hjeq))
        rwa [show g_inv k = j from Fin.ext heq.symm]
      · intro hg
        refine ⟨g_inv k, hg, congrArg φ (Fin.ext ((nat_add_mod_iff_sub_mod (g_inv k).2 k.2 i.2).mpr rfl))⟩
    simp_rw [hiff]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hg_invol : ∀ x : Fin m, g_inv (g_inv x) = x := fun x =>
      Fin.ext ((nat_add_mod_iff_sub_mod x.2 (g_inv x).2 i.2).mp (by
        rw [Nat.add_comm]; exact (nat_add_mod_iff_sub_mod (g_inv x).2 x.2 i.2).mpr rfl)).symm
    have hcard_filt : (Finset.univ.filter (fun k : Fin m => g_inv k ∈ S₀)).card = S₀.card := by
      refine Finset.card_nbij' g_inv g_inv ?_ ?_ ?_ ?_
      · intro k hk; exact (Finset.mem_filter.mp hk).2
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [hg_invol j]
      · intro k _; exact hg_invol k
      · intro j _; exact hg_invol j
    rw [hcard_filt]
    have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hineq_real : (7 : ℝ) * (S₀.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hcard_ineq
    rw [mul_one_div, div_le_div_iff₀ hm_real (by norm_num : (0 : ℝ) < 7)]
    linarith

lemma good_of_two_regular {V : Type} [Fintype V] (G : SimpleGraph V) [Nonempty V]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) (hnc4 : ¬ IsC4 G) : Good G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdeg0 : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]; norm_num
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp hdeg0
  have hv₀₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁_mem
  have hnext : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj v w ∧ w ≠ u := by
    intro u v huv
    have hcard : ((G.neighborFinset v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
        G.card_neighborFinset_eq_degree, hreg v]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  let step : {p : V × V // G.Adj p.1 p.2} → {p : V × V // G.Adj p.1 p.2} := fun p =>
    ⟨(p.1.2, (hnext p.1.1 p.1.2 p.2).choose), (hnext p.1.1 p.1.2 p.2).choose_spec.1⟩
  let pair : ℕ → {p : V × V // G.Adj p.1 p.2} := Nat.rec ⟨(v₀, v₁), hv₀₁⟩ (fun _ p => step p)
  let f : ℕ → V := fun k => (pair k).1.1
  have hpair2 : ∀ k, (pair k).1.2 = f (k + 1) := fun _ => rfl
  have hadj_f : ∀ k, G.Adj (f k) (f (k + 1)) := fun k => (pair k).2
  have hne2_f : ∀ k, f (k + 2) ≠ f k := fun k =>
    (hnext (pair k).1.1 (pair k).1.2 (pair k).2).choose_spec.2
  have hnb_f : ∀ k w, G.Adj (f (k + 1)) w ↔ w = f k ∨ w = f (k + 2) := by
    intro k w
    have hsub : {f k, f (k + 2)} ⊆ G.neighborFinset (f (k + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact (hadj_f k).symm
      · exact hadj_f (k + 1)
    have hcard : (G.neighborFinset (f (k + 1))).card ≤ ({f k, f (k + 2)} : Finset V).card := by
      rw [Finset.card_pair (hne2_f k).symm, G.card_neighborFinset_eq_degree, hreg]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← G.mem_neighborFinset, ← heq, Finset.mem_insert, Finset.mem_singleton]
  have hex_rep : ∃ m : ℕ, 0 < m ∧ ∃ i < m, f i = f m := by
    let g : Fin (Fintype.card V + 1) → V := fun i => f i.1
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    have hne_val : a.1 ≠ b.1 := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact ⟨b.1, by omega, a.1, h, heq⟩
    · exact ⟨a.1, by omega, b.1, h, heq.symm⟩
  let m := Nat.find hex_rep
  have hm_spec : 0 < m ∧ ∃ i < m, f i = f m := Nat.find_spec hex_rep
  have hm_pos : 0 < m := hm_spec.1
  have hm_min : ∀ k < m, ¬ (0 < k ∧ ∃ i < k, f i = f k) := fun k hk => Nat.find_min hex_rep hk
  have hfm0 : f m = f 0 := by
    obtain ⟨i, him, hfim⟩ := hm_spec.2
    by_cases hi0 : i = 0
    · subst hi0; exact hfim.symm
    · exfalso
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hm2 : 2 ≤ m := by omega
      have hadj_mi : G.Adj (f i) (f (m - 1)) := by
        rw [hfim]
        have heq : (m - 1) + 1 = m := by omega
        exact (heq ▸ hadj_f (m - 1)).symm
      have heq_i : (i - 1) + 1 = i := by omega
      have hnb := (heq_i ▸ hnb_f (i - 1)) (f (m - 1)) |>.mp hadj_mi
      rw [show (i - 1) + 2 = i + 1 by omega] at hnb
      rcases hnb with h1 | h2
      · exact hm_min (m - 1) (by omega) ⟨by omega, i - 1, by omega, h1.symm⟩
      · rcases (by omega : i + 1 < m - 1 ∨ i + 1 = m - 1 ∨ i + 1 = m) with hlt | heq1 | heq2
        · exact hm_min (m - 1) (by omega) ⟨by omega, i + 1, hlt, h2.symm⟩
        · have heq_m : m = i + 2 := by omega
          rw [heq_m] at hfim
          exact hne2_f i hfim.symm
        · rw [← heq2] at hfim
          exact G.ne_of_adj (hadj_f i) hfim
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    rcases (by omega : m = 1 ∨ m = 2) with h1 | h2
    · rw [h1] at hfm0; exact G.ne_of_adj (hadj_f 0) hfm0.symm
    · rw [h2] at hfm0; exact hne2_f 0 hfm0
  have hinj_m : ∀ a b, a < m → b < m → f a = f b → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hm_min b hb ⟨by omega, a, h, hab⟩
    · exact hm_min a ha ⟨by omega, b, h, hab.symm⟩
  let S : Finset V := (Finset.range m).image f
  have hS_closed : ∀ u ∈ S, ∀ w : V, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hne_end : f 1 ≠ f (m - 1) := by
        intro e; have := hinj_m 1 (m - 1) (by omega) (by omega) e; omega
      have hsub : {f 1, f (m - 1)} ⊆ G.neighborFinset (f 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hadj_f 0
        · rw [← hfm0]
          have heq : (m - 1) + 1 = m := by omega
          exact (heq ▸ hadj_f (m - 1)).symm
      have hcard : (G.neighborFinset (f 0)).card ≤ ({f 1, f (m - 1)} : Finset V).card := by
        rw [Finset.card_pair hne_end, G.card_neighborFinset_eq_degree, hreg]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hwmem : w ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr huw
      rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have heq_k : (k - 1) + 1 = k := by omega
      have hnb := (heq_k ▸ hnb_f (k - 1)) w |>.mp huw
      rw [show (k - 1) + 2 = k + 1 by omega] at hnb
      rcases hnb with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkm : k + 1 < m
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkm, rfl⟩
        · have hkm_eq : k + 1 = m := by omega
          rw [hkm_eq, hfm0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
  have hS_univ : ∀ v : V, v ∈ S := by
    intro v
    obtain ⟨p⟩ := hconn (f 0) v
    have h0 : f 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩
    suffices hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S from hwalk p h0
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => intro hx; exact ih (hS_closed x hx y hxy)
  let φ : Fin m → V := fun i => f i.1
  have hinj : Function.Injective φ := fun a b h => Fin.ext (hinj_m a.1 b.1 a.2 b.2 h)
  have hsurj : Function.Surjective φ := fun v => by
    rcases Finset.mem_image.mp (hS_univ v) with ⟨k, hk, rfl⟩
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  have hadj_cyc : ∀ i : Fin m, G.Adj (φ i) (φ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩) := by
    intro i
    by_cases him : i.1 + 1 < m
    · rw [show (⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨i.1 + 1, him⟩ from
        Fin.ext (Nat.mod_eq_of_lt him)]
      exact hadj_f i.1
    · have him_eq : i.1 + 1 = m := by have := i.2; omega
      have hidx : (⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
        Fin.ext (by dsimp; rw [him_eq, Nat.mod_self])
      rw [hidx]
      have h_adj := hadj_f i.1
      rw [him_eq, hfm0] at h_adj
      exact h_adj
  have hne4 : m ≠ 4 := by
    intro hm4
    apply hnc4
    let φ₄ : Fin 4 → V := fun i => φ ⟨i.1, by omega⟩
    have hinj₄ : Function.Injective φ₄ := fun a b h => Fin.ext (by
      have := congrArg Fin.val (hinj h); dsimp at this; exact this)
    have hsurj₄ : Function.Surjective φ₄ := fun v => by
      obtain ⟨i, rfl⟩ := hsurj v
      exact ⟨⟨i.1, by omega⟩, congrArg φ (Fin.ext rfl)⟩
    have hadj₄ : ∀ i : Fin 4, G.Adj (φ₄ i) (φ₄ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩) := by
      intro i
      have h := hadj_cyc ⟨i.1, by omega⟩
      dsimp only [φ₄]
      convert h using 2
      exact Fin.ext (by dsimp; simp [hm4])
    refine ⟨φ₄ 0, φ₄ 1, φ₄ 2, φ₄ 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hinj₄.ne (by decide : (0 : Fin 4) ≠ 1)
    · exact hinj₄.ne (by decide : (0 : Fin 4) ≠ 2)
    · exact hinj₄.ne (by decide : (0 : Fin 4) ≠ 3)
    · exact hinj₄.ne (by decide : (1 : Fin 4) ≠ 2)
    · exact hinj₄.ne (by decide : (1 : Fin 4) ≠ 3)
    · exact hinj₄.ne (by decide : (2 : Fin 4) ≠ 3)
    · intro v
      obtain ⟨i, rfl⟩ := hsurj₄ v
      fin_cases i <;> simp
    · intro u v
      constructor
      · intro huv
        obtain ⟨i, rfl⟩ := hsurj₄ u
        have hsub : {φ₄ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩,
            φ₄ ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by norm_num)⟩} ⊆ G.neighborFinset (φ₄ i) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [G.mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact hadj₄ i
          · have hprev := (hadj₄ ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by norm_num)⟩).symm
            rwa [show (⟨((i.1 + 3) % 4 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = i from
              Fin.ext (by dsimp; omega)] at hprev
        have hne_nb : φ₄ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ ≠
            φ₄ ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by norm_num)⟩ := by
          intro e; have := congrArg Fin.val (hinj₄ e); dsimp at this; omega
        have hcard : (G.neighborFinset (φ₄ i)).card ≤
            ({φ₄ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩,
              φ₄ ⟨(i.1 + 3) % 4, Nat.mod_lt _ (by norm_num)⟩} : Finset V).card := by
          rw [Finset.card_pair hne_nb, G.card_neighborFinset_eq_degree, hreg]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard
        have hvmem : v ∈ G.neighborFinset (φ₄ i) := (G.mem_neighborFinset _ _).mpr huv
        rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hvmem
        rcases hvmem with rfl | rfl <;> fin_cases i <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hadj₄ 0
        · exact (hadj₄ 0).symm
        · exact hadj₄ 1
        · exact (hadj₄ 1).symm
        · exact hadj₄ 2
        · exact (hadj₄ 2).symm
        · exact hadj₄ 3
        · exact (hadj₄ 3).symm
  exact good_of_cycle G m (by omega) φ hinj hsurj hadj_cyc

private lemma isC4_ordered {W : Type} (H : SimpleGraph W) (hc4 : IsC4 H) (w₀ : W) :
    ∃ φ : Fin 4 → W, Function.Injective φ ∧ Function.Surjective φ ∧ φ 3 = w₀ ∧
      ∀ i j : Fin 4, stemAdj 0 i j → H.Adj (φ i) (φ j) := by
  rcases hc4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hadj⟩
  rcases hcov w₀ with hwa | hwb | hwc | hwd
  · refine ⟨![b, c, d, a], ?_, ?_, hwa.symm, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro w; rcases hcov w with rfl | rfl | rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;> rw [hadj] <;> simp
  · refine ⟨![c, d, a, b], ?_, ?_, hwb.symm, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro w; rcases hcov w with rfl | rfl | rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;> rw [hadj] <;> simp
  · refine ⟨![d, a, b, c], ?_, ?_, hwc.symm, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro w; rcases hcov w with rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;> rw [hadj] <;> simp
  · refine ⟨![a, b, c, d], ?_, ?_, hwd.symm, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro w; rcases hcov w with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;> rw [hadj] <;> simp

private lemma deleteEdge_two_components {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (u v : V) (_huv : G.Adj u v)
    (hnconn : ¬ (G.deleteEdges {s(u, v)}).Connected) :
    let G' := G.deleteEdges {s(u, v)}
    G'.connectedComponentMk u ≠ G'.connectedComponentMk v ∧
    ∀ w : V, G'.connectedComponentMk w = G'.connectedComponentMk u ∨
             G'.connectedComponentMk w = G'.connectedComponentMk v := by
  intro G'
  have hwalk : ∀ {a b : V} (_p : G.Walk a b),
      G'.connectedComponentMk a = G'.connectedComponentMk u ∨
      G'.connectedComponentMk a = G'.connectedComponentMk v →
      G'.connectedComponentMk b = G'.connectedComponentMk u ∨
      G'.connectedComponentMk b = G'.connectedComponentMk v := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hmem
      apply ih
      by_cases hdel : s(x, y) = s(u, v)
      · rw [Sym2.eq_iff] at hdel
        rcases hdel with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · right; rfl
        · left; rfl
      · have hadj' : G'.Adj x y := G.deleteEdges_adj.mpr ⟨hxy, hdel⟩
        have hcomp : G'.connectedComponentMk y = G'.connectedComponentMk x :=
          SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj'.symm .nil⟩
        rwa [hcomp]
  have hcov : ∀ w : V, G'.connectedComponentMk w = G'.connectedComponentMk u ∨
      G'.connectedComponentMk w = G'.connectedComponentMk v := by
    intro w
    obtain ⟨p⟩ := hconn u w
    exact hwalk p (Or.inl rfl)
  refine ⟨?_, hcov⟩
  intro heq
  apply hnconn
  refine { preconnected := ?_, nonempty := ⟨u⟩ }
  intro x y
  have hmk : G'.connectedComponentMk x = G'.connectedComponentMk y := by
    rcases hcov x with hx | hx <;> rcases hcov y with hy | hy <;> simp [hx, hy, heq]
  exact SimpleGraph.ConnectedComponent.eq.mp hmk

private lemma deg2_pair_neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
    {x a b : V} (hdeg : G.degree x = 2) (hne : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b) :
    ∀ y : V, G.Adj x y ↔ y = a ∨ y = b := by
  have hsub : {a, b} ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hcard : (G.neighborFinset x).card ≤ ({a, b} : Finset V).card := by
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro y
  rw [← G.mem_neighborFinset, ← heq, Finset.mem_insert, Finset.mem_singleton]

private lemma sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (y : α → ℝ) (ha : 0 ≤ y a) :
    ∑ z ∈ insert a s, y z ≤ y a + ∑ z ∈ s, y z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

private lemma good_of_subdiv3 {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x₁ x₂ x₃ x₄ w : V)
    (hnd : ([u, x₁, x₂, x₃, x₄, w] : List V).Nodup)
    (hx₁_deg : G.degree x₁ = 2) (hx₂_deg : G.degree x₂ = 2)
    (hx₃_deg : G.degree x₃ = 2) (hx₄_deg : G.degree x₄ = 2)
    (hux₁ : G.Adj u x₁) (hx₁x₂ : G.Adj x₁ x₂) (hx₂x₃ : G.Adj x₂ x₃)
    (hx₃x₄ : G.Adj x₃ x₄) (hx₄w : G.Adj x₄ w) :
    let V' := {z : V | z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄}
    let G' : SimpleGraph V' :=
      { Adj := fun a b => G.Adj a.1 b.1 ∨ (a.1 = x₁ ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = x₁)
        symm := ⟨fun a b h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun a h => by
          have hxw : x₁ ≠ w := by
            simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
              List.nodup_nil, and_true] at hnd
            tauto
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact G.ne_of_adj h rfl
          · exact hxw (h1.symm.trans h2)
          · exact hxw (h2.symm.trans h1)⟩ }
    (Good G' → Good G) ∧
    (G.Connected → G'.Connected) ∧
    (∀ z : V', G'.degree z = G.degree z.1) ∧
    Fintype.card V' + G'.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
  intro V' G'
  have hne : u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃ ∧ u ≠ x₄ ∧ u ≠ w ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₁ ≠ w ∧
      x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₂ ≠ w ∧
      x₃ ≠ x₄ ∧ x₃ ≠ w ∧ x₄ ≠ w := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  rcases hne with ⟨hux1, hux2, hux3, hux4, huw, hx1x2, hx1x3, hx1x4, hx1w,
    hx2x3, hx2x4, hx2w, hx3x4, hx3w, hx4w⟩
  have hnb1 := deg2_pair_neighbors G hx₁_deg hux2 hux₁.symm hx₁x₂
  have hnb2 := deg2_pair_neighbors G hx₂_deg hx1x3 hx₁x₂.symm hx₂x₃
  have hnb3 := deg2_pair_neighbors G hx₃_deg hx2x4 hx₂x₃.symm hx₃x₄
  have hnb4 := deg2_pair_neighbors G hx₄_deg hx3w hx₃x₄.symm hx₄w
  have hx1w_nadj : ¬ G.Adj x₁ w := by
    intro h; rcases (hnb1 w).mp h with h1 | h2
    · exact huw h1.symm
    · exact hx2w h2.symm
  have h_no_mid : ∀ a ∈ V', ∀ z : V, (z = x₂ ∨ z = x₃ ∨ z = x₄) →
      G.Adj a z → (a = x₁ ∧ z = x₂) ∨ (a = w ∧ z = x₄) := by
    intro a ha z hz haz
    rcases ha with ⟨ha2, ha3, ha4⟩
    rcases hz with rfl | rfl | rfl
    · rcases (hnb2 a).mp haz.symm with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact absurd h ha3
    · rcases (hnb3 a).mp haz.symm with h | h
      · exact absurd h ha2
      · exact absurd h ha4
    · rcases (hnb4 a).mp haz.symm with h | h
      · exact absurd h ha3
      · exact Or.inr ⟨h, rfl⟩
  let u' : V' := ⟨u, hux2, hux3, hux4⟩
  let x₁' : V' := ⟨x₁, hx1x2, hx1x3, hx1x4⟩
  let w' : V' := ⟨w, hx2w.symm, hx3w.symm, hx4w.symm⟩
  have hgood : Good G' → Good G := by
    intro hG' y hy
    let y' : V' → ℝ := fun z => y z.1 + (if z.1 = w then y x₂ else 0) +
      (if z.1 = u then y x₃ else 0) + (if z.1 = x₁ then y x₄ else 0)
    have hy' : ∀ z : V', 0 ≤ y' z := fun z => by
      dsimp [y']; split_ifs <;> linarith [hy z.1, hy x₂, hy x₃, hy x₄]
    obtain ⟨S', hS'dom, hS'sum⟩ := hG' y' hy'
    have hsum_V' : ∑ z : V', y' z = ∑ z : V, y z := by
      have hsplit : ∑ z : V', y' z = (∑ z : V', y z.1) + y x₂ + y x₃ + y x₄ := by
        have ht : ∀ z : V', y' z = y z.1 + (if z = w' then y x₂ else 0) +
            (if z = u' then y x₃ else 0) + (if z = x₁' then y x₄ else 0) := by
          intro z; dsimp [y']
          simp only [Subtype.ext_iff, w', u', x₁']
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hpart : ∑ z : V, y z = (∑ z : V', y z.1) + y x₂ + y x₃ + y x₄ := by
        have h1 : ∑ z : V', y z.1 = ∑ z ∈ Finset.univ.filter (fun z : V => z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄), y z := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun z : V => z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄))
            (by simp [V'])]
        rw [h1]
        have hf := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : V => z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄) y
        have hcomp : Finset.univ.filter (fun z : V => ¬(z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄)) = {x₂, x₃, x₄} := by
          ext z; simp; tauto
        rw [hcomp, Finset.sum_insert (by simp [hx2x3, hx2x4]), Finset.sum_pair hx3x4] at hf
        linarith
      linarith
    by_cases hwS : w' ∈ S'
    · let S : Finset V := insert x₂ (S'.map (Function.Embedding.subtype _))
      refine ⟨S, ?_, ?_⟩
      · intro z
        by_cases hz2 : z = x₂
        · subst hz2; left; exact Finset.mem_insert_self _ _
        · by_cases hz3 : z = x₃
          · subst hz3; right; exact ⟨x₂, Finset.mem_insert_self _ _, hx₂x₃⟩
          · by_cases hz4 : z = x₄
            · subst hz4; right
              exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w', hwS, rfl⟩), hx₄w.symm⟩
            · have hzV' : z ∈ V' := ⟨hz2, hz3, hz4⟩
              rcases hS'dom ⟨z, hzV'⟩ with hm | ⟨a, ha, hadj⟩
              · left; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hzV'⟩, hm, rfl⟩)
              · rcases hadj with hadjG | ⟨ha1, hzw⟩ | ⟨haw, hzx1⟩
                · right; exact ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩), hadjG⟩
                · left; have hzw' : (⟨z, hzV'⟩ : V') = w' := Subtype.ext hzw
                  rw [← hzw'] at hwS
                  exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hzV'⟩, hwS, rfl⟩)
                · right; dsimp at hzx1; rw [hzx1]
                  exact ⟨x₂, Finset.mem_insert_self _ _, hx₁x₂.symm⟩
      · have hle : ∑ z ∈ S, y z ≤ y x₂ + ∑ z ∈ S', y z.1 := by
          dsimp [S]
          calc ∑ z ∈ insert x₂ (S'.map (Function.Embedding.subtype _)), y z
              ≤ y x₂ + ∑ z ∈ S'.map (Function.Embedding.subtype _), y z :=
                sum_insert_le x₂ _ y (hy x₂)
            _ = y x₂ + ∑ z ∈ S', y z.1 := by rw [Finset.sum_map]; rfl
        have hsub : y x₂ + ∑ z ∈ S', y z.1 ≤ ∑ z ∈ S', y' z := by
          have hw_split : ∑ z ∈ S', (if z = w' then y x₂ else 0) = y x₂ := by
            rw [Finset.sum_ite_eq', if_pos hwS]
          have hterm : ∀ z ∈ S', y z.1 + (if z = w' then y x₂ else 0) ≤ y' z := by
            intro z _; dsimp [y']
            have hiff : z.1 = w ↔ z = w' := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
            rw [hiff]
            split_ifs <;> linarith [hy x₃, hy x₄]
          have hsum_le := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, hw_split] at hsum_le
          linarith
        linarith
    · by_cases hx1S : x₁' ∈ S'
      · let S : Finset V := insert x₄ (S'.map (Function.Embedding.subtype _))
        refine ⟨S, ?_, ?_⟩
        · intro z
          by_cases hz4 : z = x₄
          · subst hz4; left; exact Finset.mem_insert_self _ _
          · by_cases hz3 : z = x₃
            · subst hz3; right; exact ⟨x₄, Finset.mem_insert_self _ _, hx₃x₄.symm⟩
            · by_cases hz2 : z = x₂
              · subst hz2; right
                exact ⟨x₁, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x₁', hx1S, rfl⟩), hx₁x₂⟩
              · have hzV' : z ∈ V' := ⟨hz2, hz3, hz4⟩
                rcases hS'dom ⟨z, hzV'⟩ with hm | ⟨a, ha, hadj⟩
                · left; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hzV'⟩, hm, rfl⟩)
                · rcases hadj with hadjG | ⟨_, hzw⟩ | ⟨haw, _⟩
                  · right; exact ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩), hadjG⟩
                  · right; dsimp at hzw; rw [hzw]
                    exact ⟨x₄, Finset.mem_insert_self _ _, hx₄w⟩
                  · exact absurd ((Subtype.ext haw : a = w') ▸ ha) hwS
        · have hle : ∑ z ∈ S, y z ≤ y x₄ + ∑ z ∈ S', y z.1 := by
            dsimp [S]
            calc ∑ z ∈ insert x₄ (S'.map (Function.Embedding.subtype _)), y z
                ≤ y x₄ + ∑ z ∈ S'.map (Function.Embedding.subtype _), y z :=
                  sum_insert_le x₄ _ y (hy x₄)
              _ = y x₄ + ∑ z ∈ S', y z.1 := by rw [Finset.sum_map]; rfl
          have hsub : y x₄ + ∑ z ∈ S', y z.1 ≤ ∑ z ∈ S', y' z := by
            have hx_split : ∑ z ∈ S', (if z = x₁' then y x₄ else 0) = y x₄ := by
              rw [Finset.sum_ite_eq', if_pos hx1S]
            have hterm : ∀ z ∈ S', y z.1 + (if z = x₁' then y x₄ else 0) ≤ y' z := by
              intro z _; dsimp [y']
              have hiff : z.1 = x₁ ↔ z = x₁' := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
              rw [hiff]
              split_ifs <;> linarith [hy x₂, hy x₃]
            have hsum_le := Finset.sum_le_sum hterm
            rw [Finset.sum_add_distrib, hx_split] at hsum_le
            linarith
          linarith
      · have huS : u' ∈ S' := by
          rcases hS'dom x₁' with hm | ⟨a, ha, hadj⟩
          · exact absurd hm hx1S
          · rcases hadj with hadjG | ⟨ha1, hxw⟩ | ⟨haw, _⟩
            · rcases (hnb1 a.1).mp hadjG.symm with hau | hax2
              · exact (Subtype.ext hau : a = u') ▸ ha
              · exact absurd hax2 a.2.1
            · exact absurd hxw hx1w
            · exact absurd ((Subtype.ext haw : a = w') ▸ ha) hwS
        let S : Finset V := insert x₃ (S'.map (Function.Embedding.subtype _))
        refine ⟨S, ?_, ?_⟩
        · intro z
          by_cases hz3 : z = x₃
          · subst hz3; left; exact Finset.mem_insert_self _ _
          · by_cases hz2 : z = x₂
            · subst hz2; right; exact ⟨x₃, Finset.mem_insert_self _ _, hx₂x₃.symm⟩
            · by_cases hz4 : z = x₄
              · subst hz4; right; exact ⟨x₃, Finset.mem_insert_self _ _, hx₃x₄⟩
              · have hzV' : z ∈ V' := ⟨hz2, hz3, hz4⟩
                rcases hS'dom ⟨z, hzV'⟩ with hm | ⟨a, ha, hadj⟩
                · left; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hzV'⟩, hm, rfl⟩)
                · rcases hadj with hadjG | ⟨ha1, _⟩ | ⟨haw, _⟩
                  · right; exact ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩), hadjG⟩
                  · exact absurd ((Subtype.ext ha1 : a = x₁') ▸ ha) hx1S
                  · exact absurd ((Subtype.ext haw : a = w') ▸ ha) hwS
        · have hle : ∑ z ∈ S, y z ≤ y x₃ + ∑ z ∈ S', y z.1 := by
            dsimp [S]
            calc ∑ z ∈ insert x₃ (S'.map (Function.Embedding.subtype _)), y z
                ≤ y x₃ + ∑ z ∈ S'.map (Function.Embedding.subtype _), y z :=
                  sum_insert_le x₃ _ y (hy x₃)
              _ = y x₃ + ∑ z ∈ S', y z.1 := by rw [Finset.sum_map]; rfl
          have hsub : y x₃ + ∑ z ∈ S', y z.1 ≤ ∑ z ∈ S', y' z := by
            have hu_split : ∑ z ∈ S', (if z = u' then y x₃ else 0) = y x₃ := by
              rw [Finset.sum_ite_eq', if_pos huS]
            have hterm : ∀ z ∈ S', y z.1 + (if z = u' then y x₃ else 0) ≤ y' z := by
              intro z _; dsimp [y']
              have hiff : z.1 = u ↔ z = u' := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
              rw [hiff]
              split_ifs <;> linarith [hy x₂, hy x₄]
            have hsum_le := Finset.sum_le_sum hterm
            rw [Finset.sum_add_distrib, hu_split] at hsum_le
            linarith
          linarith
  have hconn' : G.Connected → G'.Connected := by
    intro hGconn
    refine { preconnected := ?_, nonempty := ⟨u'⟩ }
    intro a b
    obtain ⟨p⟩ := hGconn a.1 b.1
    suffices hwalk : ∀ {s t : V} (_q : G.Walk s t),
        (∃ c : V', G'.Reachable a c ∧ (c.1 = s ∨ ((s = x₂ ∨ s = x₃ ∨ s = x₄) ∧ (c = x₁' ∨ c = w')))) →
        (∃ c : V', G'.Reachable a c ∧ (c.1 = t ∨ ((t = x₂ ∨ t = x₃ ∨ t = x₄) ∧ (c = x₁' ∨ c = w')))) by
      obtain ⟨c, hrc, hct⟩ := hwalk p ⟨a, SimpleGraph.Reachable.refl a, Or.inl rfl⟩
      rcases hct with hc | ⟨hb, _⟩
      · exact (Subtype.ext hc : c = b) ▸ hrc
      · rcases hb with hb | hb | hb
        · exact absurd hb b.2.1
        · exact absurd hb b.2.2.1
        · exact absurd hb b.2.2.2
    intro s t q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      rintro ⟨c, hrc, hc⟩
      apply ih
      rcases hc with hcx | ⟨hxmid, hcw⟩
      · by_cases hyV' : y ≠ x₂ ∧ y ≠ x₃ ∧ y ≠ x₄
        · have hadjG' : G'.Adj c ⟨y, hyV'⟩ := Or.inl (hcx ▸ hxy)
          exact ⟨⟨y, hyV'⟩, hrc.trans hadjG'.reachable, Or.inl rfl⟩
        · have hymid : y = x₂ ∨ y = x₃ ∨ y = x₄ := by
            simp only [not_and_or, not_not] at hyV'; exact hyV'
          have hxy' : G.Adj c.1 y := hcx ▸ hxy
          rcases h_no_mid c.1 c.2 y hymid hxy' with ⟨hc1, _⟩ | ⟨hcw', _⟩
          · exact ⟨c, hrc, Or.inr ⟨hymid, Or.inl (Subtype.ext hc1)⟩⟩
          · exact ⟨c, hrc, Or.inr ⟨hymid, Or.inr (Subtype.ext hcw')⟩⟩
      · by_cases hyV' : y ≠ x₂ ∧ y ≠ x₃ ∧ y ≠ x₄
        · have hy_end : (y = x₁) ∨ (y = w) := by
            rcases h_no_mid y hyV' x hxmid hxy.symm with ⟨hy1, _⟩ | ⟨hyw, _⟩
            · exact Or.inl hy1
            · exact Or.inr hyw
          have hx1w' : G'.Adj x₁' w' := Or.inr (Or.inl ⟨rfl, rfl⟩)
          rcases hcw with rfl | rfl <;> rcases hy_end with hy1 | hyw
          · exact ⟨⟨y, hyV'⟩, (Subtype.ext hy1 : (⟨y, hyV'⟩ : V') = x₁') ▸ hrc, Or.inl rfl⟩
          · exact ⟨⟨y, hyV'⟩, (Subtype.ext hyw : (⟨y, hyV'⟩ : V') = w') ▸
              hrc.trans hx1w'.reachable, Or.inl rfl⟩
          · exact ⟨⟨y, hyV'⟩, (Subtype.ext hy1 : (⟨y, hyV'⟩ : V') = x₁') ▸
              hrc.trans hx1w'.symm.reachable, Or.inl rfl⟩
          · exact ⟨⟨y, hyV'⟩, (Subtype.ext hyw : (⟨y, hyV'⟩ : V') = w') ▸ hrc, Or.inl rfl⟩
        · have hymid : y = x₂ ∨ y = x₃ ∨ y = x₄ := by
            simp only [not_and_or, not_not] at hyV'; exact hyV'
          exact ⟨c, hrc, Or.inr ⟨hymid, hcw⟩⟩
  have hdeg' : ∀ z : V', G'.degree z = G.degree z.1 := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hzx1 : z.1 = x₁
    · refine Finset.card_nbij (fun b => if b = w' then x₂ else b.1) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, G'.mem_neighborFinset] at hb
        rw [Finset.mem_coe, G.mem_neighborFinset]
        dsimp
        split_ifs with hbw
        · exact hzx1 ▸ hx₁x₂
        · rcases hb with hbG | ⟨_, hbw'⟩ | ⟨hzw, _⟩
          · exact hbG
          · exact absurd (Subtype.ext hbw') hbw
          · exact absurd (hzx1.symm.trans hzw) hx1w
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe, G'.mem_neighborFinset] at hb₁ hb₂
        dsimp at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd heq.symm b₂.2.1
        · exact absurd heq b₁.2.1
        · exact Subtype.ext heq
      · intro y hy
        rw [Finset.mem_coe, G.mem_neighborFinset] at hy
        by_cases hy2 : y = x₂
        · refine ⟨w', ?_, by simp [hy2]⟩
          rw [Finset.mem_coe, G'.mem_neighborFinset]; right; left; exact ⟨hzx1, rfl⟩
        · have hyV' : y ≠ x₂ ∧ y ≠ x₃ ∧ y ≠ x₄ := by
            rcases (hnb1 y).mp (hzx1 ▸ hy) with rfl | rfl
            · exact ⟨hux2, hux3, hux4⟩
            · exact absurd rfl hy2
          refine ⟨⟨y, hyV'⟩, ?_, ?_⟩
          · rw [Finset.mem_coe, G'.mem_neighborFinset]; left; exact hy
          · have hnw : (⟨y, hyV'⟩ : V') ≠ w' := fun e => by
              have : y = w := congrArg Subtype.val e
              exact hx1w_nadj (this ▸ hzx1 ▸ hy)
            simp [hnw]
    · by_cases hzw : z.1 = w
      · refine Finset.card_nbij (fun b => if b = x₁' then x₄ else b.1) ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, G'.mem_neighborFinset] at hb
          rw [Finset.mem_coe, G.mem_neighborFinset]
          dsimp
          split_ifs with hbx
          · exact hzw ▸ hx₄w.symm
          · rcases hb with hbG | ⟨hzx, _⟩ | ⟨_, hbx'⟩
            · exact hbG
            · exact absurd (hzx.symm.trans hzw) hx1w
            · exact absurd (Subtype.ext hbx') hbx
        · intro b₁ _ b₂ _ heq
          dsimp at heq
          split_ifs at heq with h1 h2 h2
          · exact h1.trans h2.symm
          · exact absurd heq.symm b₂.2.2.2
          · exact absurd heq b₁.2.2.2
          · exact Subtype.ext heq
        · intro y hy
          rw [Finset.mem_coe, G.mem_neighborFinset] at hy
          by_cases hy4 : y = x₄
          · refine ⟨x₁', ?_, by simp [hy4]⟩
            rw [Finset.mem_coe, G'.mem_neighborFinset]; right; right; exact ⟨hzw, rfl⟩
          · have hyV' : y ≠ x₂ ∧ y ≠ x₃ ∧ y ≠ x₄ := by
              by_contra hyV'
              have hymid : y = x₂ ∨ y = x₃ ∨ y = x₄ := by
                simp only [not_and_or, not_not] at hyV'; exact hyV'
              rcases h_no_mid z.1 z.2 y hymid hy with ⟨hz1, _⟩ | ⟨_, hy4'⟩
              · exact hzx1 hz1
              · exact hy4 hy4'
            refine ⟨⟨y, hyV'⟩, ?_, ?_⟩
            · rw [Finset.mem_coe, G'.mem_neighborFinset]; left; exact hy
            · have hnx1 : (⟨y, hyV'⟩ : V') ≠ x₁' := fun e => by
                have : y = x₁ := congrArg Subtype.val e
                exact hx1w_nadj (this ▸ hzw ▸ hy.symm)
              simp [hnx1]
      · refine Finset.card_nbij Subtype.val ?_ ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, G'.mem_neighborFinset] at hb
          rw [Finset.mem_coe, G.mem_neighborFinset]
          rcases hb with hbG | ⟨hz1, _⟩ | ⟨hz2, _⟩
          · exact hbG
          · exact absurd hz1 hzx1
          · exact absurd hz2 hzw
        · intro b₁ _ b₂ _ h; exact Subtype.ext h
        · intro y hy
          rw [Finset.mem_coe, G.mem_neighborFinset] at hy
          have hyV' : y ≠ x₂ ∧ y ≠ x₃ ∧ y ≠ x₄ := by
            by_contra hyV'
            have hymid : y = x₂ ∨ y = x₃ ∨ y = x₄ := by
              simp only [not_and_or, not_not] at hyV'; exact hyV'
            rcases h_no_mid z.1 z.2 y hymid hy with ⟨hz1, _⟩ | ⟨hzw', _⟩
            · exact hzx1 hz1
            · exact hzw hzw'
          refine ⟨⟨y, hyV'⟩, ?_, rfl⟩
          rw [Finset.mem_coe, G'.mem_neighborFinset]; left; exact hy
  have hdec : Fintype.card V' + G'.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
    have hcardV : Fintype.card V' < Fintype.card V := by
      have hinj : Function.Injective (Subtype.val : V' → V) := Subtype.val_injective
      have hle : Fintype.card V' ≤ Fintype.card V :=
        @Fintype.card_le_of_injective V' V _ _ Subtype.val hinj
      have hne_card : Fintype.card V' ≠ Fintype.card V := by
        intro heq
        have hsurj := (@Fintype.bijective_iff_injective_and_card V' V _ _ Subtype.val).mpr
          ⟨hinj, heq⟩ |>.2
        obtain ⟨⟨y, hy⟩, hy2⟩ := hsurj x₂
        exact hy.1 hy2
      exact Nat.lt_of_le_of_ne hle hne_card
    have hsum_deg : ∑ z : V', G'.degree z ≤ ∑ v : V, G.degree v := by
      calc ∑ z : V', G'.degree z
          = ∑ z : V', G.degree z.1 := Finset.sum_congr rfl fun z _ => hdeg' z
        _ = ∑ v ∈ (Finset.univ : Finset V').image Subtype.val, G.degree v := by
            rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        _ ≤ ∑ v : V, G.degree v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have h2G' := G'.sum_degrees_eq_twice_card_edges
    have h2G := G.sum_degrees_eq_twice_card_edges
    omega
  exact ⟨hgood, hconn', hdeg', hdec⟩

private lemma good_K2d {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (hBcard : 3 ≤ (Finset.univ \ ({u, v} : Finset V)).card)
    (hadj : ∀ x ∈ (Finset.univ \ ({u, v} : Finset V)), G.Adj u x ∧ G.Adj v x) :
    Good G := by
  let B : Finset V := Finset.univ \ {u, v}
  have hmpos : 0 < B.card := by dsimp [B]; omega
  let Ω := B ⊕ B ⊕ Unit
  let μ : Ω → ℝ := fun
    | Sum.inl _ => 3 / (7 * (B.card : ℝ))
    | Sum.inr (Sum.inl _) => 3 / (7 * (B.card : ℝ))
    | Sum.inr (Sum.inr ()) => 1 / 7
  let D : Ω → Finset V := fun
    | Sum.inl x => {u, x.1}
    | Sum.inr (Sum.inl x) => {v, x.1}
    | Sum.inr (Sum.inr ()) => B
  have hB_real : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hmpos
  have hB3 : (3 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard
  apply good_of_finDist G μ D
  · rintro (x | x | ⟨⟩) <;> dsimp only [μ] <;> positivity
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_unit,
      nsmul_eq_mul]
    field_simp [hB_real.ne']
    ring
  · rintro (x | x | ⟨⟩) _ w
    · by_cases hwu : w = u
      · left; simp [D, hwu]
      · by_cases hwv : w = v
        · right; refine ⟨x.1, by simp [D], ?_⟩
          exact hwv ▸ (hadj x.1 x.2).2.symm
        · have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwu, hwv]⟩
          right; refine ⟨u, by simp [D], (hadj w hwB).1⟩
    · by_cases hwv : w = v
      · left; simp [D, hwv]
      · by_cases hwu : w = u
        · right; refine ⟨x.1, by simp [D], ?_⟩
          exact hwu ▸ (hadj x.1 x.2).1.symm
        · have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwu, hwv]⟩
          right; refine ⟨v, by simp [D], (hadj w hwB).2⟩
    · by_cases hwB : w ∈ B
      · left; exact hwB
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp hmpos
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_not] at hwB
        right; refine ⟨x, hx, ?_⟩
        rcases hwB with rfl | rfl
        · exact (hadj x hx).1.symm
        · exact (hadj x hx).2.symm
  · intro w
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hwu : w = u
    · subst hwu
      have h1 : ∀ x : B, w ∈ ({w, x.1} : Finset V) := fun x => by simp
      have h2 : ∀ x : B, w ∉ ({v, x.1} : Finset V) := fun x h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | hwx
        · exact huv rfl
        · have := (Finset.mem_sdiff.mp x.2).2; simp [hwx] at this
      have h3 : w ∉ B := by simp [B]
      simp [D, μ, h1, h2, h3, Finset.sum_const, nsmul_eq_mul]
      field_simp [hB_real.ne']
      linarith
    · by_cases hwv : w = v
      · subst hwv
        have h1 : ∀ x : B, w ∉ ({u, x.1} : Finset V) := fun x h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | hwx
          · exact huv rfl
          · have := (Finset.mem_sdiff.mp x.2).2; simp [hwx] at this
        have h2 : ∀ x : B, w ∈ ({w, x.1} : Finset V) := fun x => by simp
        have h3 : w ∉ B := by simp [B]
        simp [D, μ, h1, h2, h3, Finset.sum_const, nsmul_eq_mul]
        field_simp [hB_real.ne']
        linarith
      · have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwu, hwv]⟩
        let wB : B := ⟨w, hwB⟩
        have h1 : ∑ x : B, (if w ∈ ({u, x.1} : Finset V) then 3 / (7 * (B.card : ℝ)) else 0) =
            3 / (7 * (B.card : ℝ)) := by
          have hiff : ∀ x : B, w ∈ ({u, x.1} : Finset V) ↔ x = wB := fun x => by
            simp [hwu, Subtype.ext_iff, wB, eq_comm]
          simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have h2 : ∑ x : B, (if w ∈ ({v, x.1} : Finset V) then 3 / (7 * (B.card : ℝ)) else 0) =
            3 / (7 * (B.card : ℝ)) := by
          have hiff : ∀ x : B, w ∈ ({v, x.1} : Finset V) ↔ x = wB := fun x => by
            simp [hwv, Subtype.ext_iff, wB, eq_comm]
          simp_rw [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        dsimp only [D, μ]
        rw [h1, h2, Fintype.sum_unique, if_pos hwB]
        rw [show (3 / (7 * (B.card : ℝ)) + (3 / (7 * (B.card : ℝ)) + 1 / 7)) =
            (6 + (B.card : ℝ)) / (7 * (B.card : ℝ)) by field_simp [hB_real.ne']; ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 7)]
        nlinarith

private noncomputable def boolProdMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → Bool) : ℝ :=
  ∏ i : ι, if f i then p i else 1 - p i

private lemma boolProdMeasure_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (f : ι → Bool) : 0 ≤ boolProdMeasure p f := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith [hp i]

private lemma sum_boolProdMeasure {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    ∑ f : ι → Bool, boolProdMeasure p f = 1 := by
  let g : ι → Bool → ℝ := fun i b => if b then p i else 1 - p i
  change ∑ f : ι → Bool, ∏ i : ι, g i (f i) = 1
  rw [← Fintype.prod_sum g]
  refine Finset.prod_eq_one fun i _ => ?_
  dsimp [g]; simp

private lemma sum_boolProdMeasure_filter {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (K : Finset ι) (val : ι → Bool) :
    ∑ f : ι → Bool, (if ∀ i ∈ K, f i = val i then boolProdMeasure p f else 0) =
      ∏ i ∈ K, (if val i then p i else 1 - p i) := by
  let g : ι → Bool → ℝ := fun i b =>
    if i ∈ K then (if b = val i then (if b then p i else 1 - p i) else 0)
    else (if b then p i else 1 - p i)
  have hterm : ∀ f : ι → Bool,
      (if ∀ i ∈ K, f i = val i then boolProdMeasure p f else 0) = ∏ i : ι, g i (f i) := by
    intro f
    by_cases h : ∀ i ∈ K, f i = val i
    · rw [if_pos h]
      dsimp [boolProdMeasure]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ K
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i₀, hi₀, hfi₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      dsimp [g]
      rw [if_pos hi₀, if_neg hfi₀]
  simp_rw [hterm, ← Fintype.prod_sum g]
  have hpart : (Finset.univ : Finset ι) = K ∪ (Finset.univ \ K) := by
    ext i; by_cases h : i ∈ K <;> simp [h]
  have hdisj : Disjoint K (Finset.univ \ K) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp hi2).2 hi1
  rw [hpart, Finset.prod_union hdisj]
  have hK : ∏ i ∈ K, ∑ b : Bool, g i b = ∏ i ∈ K, (if val i then p i else 1 - p i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    dsimp [g]
    rw [Finset.sum_pair (by decide : true ≠ false), if_pos hi, if_pos hi]
    cases val i <;> simp
  have hKc : ∏ i ∈ Finset.univ \ K, ∑ b : Bool, g i b = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hni : i ∉ K := (Finset.mem_sdiff.mp hi).2
    dsimp [g]
    rw [Finset.sum_pair (by decide : true ≠ false), if_neg hni, if_neg hni]
    simp
  rw [hK, hKc, mul_one]

private lemma sum_boolProdMeasure_mono {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (P Q : (ι → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ f, P f → Q f) :
    ∑ f : ι → Bool, (if P f then boolProdMeasure p f else 0) ≤
      ∑ f : ι → Bool, (if Q f then boolProdMeasure p f else 0) := by
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hf : P f
  · rw [if_pos hf, if_pos (hPQ f hf)]
  · rw [if_neg hf]
    split_ifs
    · exact boolProdMeasure_nonneg p hp f
    · exact le_rfl

private lemma good_of_expectation {V Ω : Type} [Fintype V] [Fintype Ω] (G : SimpleGraph V)
    (y : V → ℝ) (μ : Ω → ℝ) (D : Ω → Finset V)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (hDdom : ∀ ω, 0 < μ ω → IsDominating G (D ω))
    (havg : ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) ≤ (3 / 7 : ℝ) * ∑ v : V, y v) :
    ∃ S : Finset V, IsDominating G S ∧ ∑ v ∈ S, y v ≤ (3 / 7 : ℝ) * ∑ v, y v := by
  by_contra hnone
  push Not at hnone
  have hpos_ex : ∃ ω₀ : Ω, 0 < μ ω₀ := by
    by_contra hle0
    push Not at hle0
    have h0 : ∑ ω : Ω, μ ω ≤ 0 := Finset.sum_nonpos fun ω _ => hle0 ω
    linarith
  obtain ⟨ω₀, hω₀⟩ := hpos_ex
  have hterm_ge : ∀ ω : Ω, μ ω * ((3 / 7 : ℝ) * ∑ v : V, y v) ≤ μ ω * (∑ v ∈ D ω, y v) := by
    intro ω
    rcases lt_or_eq_of_le (hμ0 ω) with hpos | heq
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone (D ω) (hDdom ω hpos))) (hμ0 ω)
    · rw [← heq]; simp
  have hterm_gt : μ ω₀ * ((3 / 7 : ℝ) * ∑ v : V, y v) < μ ω₀ * (∑ v ∈ D ω₀, y v) :=
    mul_lt_mul_of_pos_left (hnone (D ω₀) (hDdom ω₀ hω₀)) hω₀
  have hsum_lt : ∑ ω : Ω, μ ω * ((3 / 7 : ℝ) * ∑ v : V, y v) <
      ∑ ω : Ω, μ ω * (∑ v ∈ D ω, y v) :=
    Finset.sum_lt_sum (fun ω _ => hterm_ge ω) ⟨ω₀, Finset.mem_univ _, hterm_gt⟩
  rw [← Finset.sum_mul, hμ1, one_mul] at hsum_lt
  linarith

private lemma sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α)
    (y : α → ℝ) (hy : ∀ a, 0 ≤ y a) :
    ∑ a ∈ s ∪ t, y a ≤ ∑ a ∈ s, y a + ∑ a ∈ t, y a := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := y)
  have h0 : 0 ≤ ∑ a ∈ s ∩ t, y a := Finset.sum_nonneg fun a _ => hy a
  linarith

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (y : β → ℝ) (hy : ∀ b, 0 ≤ y b) :
    ∑ b ∈ s.biUnion f, y b ≤ ∑ a ∈ s, ∑ b ∈ f a, y b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h1 := sum_union_le (f a) (s.biUnion f) y hy
    linarith

private lemma min_mem_le_avg {α : Type*} (F : Finset α) (hF : F.Nonempty) (y : α → ℝ) :
    ∃ x ∈ F, (F.card : ℝ) * y x ≤ ∑ z ∈ F, y z := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image F y hF
  refine ⟨x, hx, ?_⟩
  calc (F.card : ℝ) * y x
      = ∑ _z ∈ F, y x := by simp
    _ ≤ ∑ z ∈ F, y z := Finset.sum_le_sum fun z hz => hmin z hz

private lemma prob_eq₁ {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (i₁ : ι) (b₁ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) := by
  have h := sum_boolProdMeasure_filter p {i₁} (fun _ => b₁)
  simpa using h

private lemma prob_eq₂ {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) (b₁ b₂ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ ∧ f i₂ = b₂ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) := by
  let val : ι → Bool := fun i => if i = i₁ then b₁ else b₂
  have hiff : ∀ f : ι → Bool, (f i₁ = b₁ ∧ f i₂ = b₂) ↔ ∀ i ∈ ({i₁, i₂} : Finset ι), f i = val i := by
    intro f; simp [val, h12.symm]
  simp_rw [hiff, sum_boolProdMeasure_filter]
  rw [Finset.prod_pair h12]
  simp [val, h12.symm]

private lemma prob_eq₃ {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (b₁ b₂ b₃ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) := by
  let val : ι → Bool := fun i => if i = i₁ then b₁ else if i = i₂ then b₂ else b₃
  have hiff : ∀ f : ι → Bool,
      (f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃) ↔ ∀ i ∈ ({i₁, i₂, i₃} : Finset ι), f i = val i := by
    intro f; simp [val, h12.symm, h13.symm, h23.symm]
  simp_rw [hiff, sum_boolProdMeasure_filter]
  rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23]
  simp [val, h12.symm, h13.symm, h23.symm, mul_assoc]

private lemma prob_eq₄ {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {i₁ i₂ i₃ i₄ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) (b₁ b₂ b₃ b₄ : Bool) :
    ∑ f : ι → Bool,
        (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) * (if b₄ then p i₄ else 1 - p i₄) := by
  let val : ι → Bool := fun i =>
    if i = i₁ then b₁ else if i = i₂ then b₂ else if i = i₃ then b₃ else b₄
  have hiff : ∀ f : ι → Bool,
      (f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄) ↔
        ∀ i ∈ ({i₁, i₂, i₃, i₄} : Finset ι), f i = val i := by
    intro f; simp [val, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
  simp_rw [hiff, sum_boolProdMeasure_filter]
  rw [Finset.prod_insert (by simp [h12, h13, h14]),
    Finset.prod_insert (by simp [h23, h24]), Finset.prod_pair h34]
  simp [val, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm, mul_assoc]

private lemma prob_eq₅ {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {i₁ i₂ i₃ i₄ i₅ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h15 : i₁ ≠ i₅)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h25 : i₂ ≠ i₅)
    (h34 : i₃ ≠ i₄) (h35 : i₃ ≠ i₅) (h45 : i₄ ≠ i₅) (b₁ b₂ b₃ b₄ b₅ : Bool) :
    ∑ f : ι → Bool,
        (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄ ∧ f i₅ = b₅ then
          boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) * (if b₄ then p i₄ else 1 - p i₄) *
        (if b₅ then p i₅ else 1 - p i₅) := by
  let val : ι → Bool := fun i =>
    if i = i₁ then b₁ else if i = i₂ then b₂ else if i = i₃ then b₃ else if i = i₄ then b₄ else b₅
  have hiff : ∀ f : ι → Bool,
      (f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄ ∧ f i₅ = b₅) ↔
        ∀ i ∈ ({i₁, i₂, i₃, i₄, i₅} : Finset ι), f i = val i := by
    intro f
    simp [val, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm,
      h34.symm, h35.symm, h45.symm]
  simp_rw [hiff, sum_boolProdMeasure_filter]
  rw [Finset.prod_insert (by simp [h12, h13, h14, h15]),
    Finset.prod_insert (by simp [h23, h24, h25]),
    Finset.prod_insert (by simp [h34, h35]), Finset.prod_pair h45]
  simp [val, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm,
    h34.symm, h35.symm, h45.symm, mul_assoc]

private inductive ThreadShape (V : Type)
  | c3 (u x₁ x₂ : V)
  | c5 (u x₁ x₂ x₃ x₄ : V)
  | t1 (u v x : V)
  | t2 (u v x₁ x₂ : V)
  | t3 (u v x₁ x₂ x₃ : V)

private def ThreadShape.isValid {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    ThreadShape V → Prop
  | .c3 u x₁ x₂ =>
      ([u, x₁, x₂] : List V).Nodup ∧ 3 ≤ G.degree u ∧ G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ u ∧ S = {x₁, x₂}
  | .c5 u x₁ x₂ x₃ x₄ =>
      ([u, x₁, x₂, x₃, x₄] : List V).Nodup ∧ 3 ≤ G.degree u ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧ G.degree x₄ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ u ∧
      S = {x₁, x₂, x₃, x₄}
  | .t1 u v x =>
      ([u, v, x] : List V).Nodup ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧ G.degree x = 2 ∧
      G.Adj u x ∧ G.Adj x v ∧ S = {x}
  | .t2 u v x₁ x₂ =>
      ([u, v, x₁, x₂] : List V).Nodup ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ v ∧ S = {x₁, x₂}
  | .t3 u v x₁ x₂ x₃ =>
      ([u, v, x₁, x₂, x₃] : List V).Nodup ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ v ∧ S = {x₁, x₂, x₃}

private lemma walk_exit_set {V : Type} (G : SimpleGraph V) (S : Set V) {s t : V}
    (hs : s ∈ S) (ht : t ∉ S) (p : G.Walk s t) :
    ∃ x ∈ S, ∃ u ∉ S, G.Adj x u := by
  induction p with
  | nil => exact absurd hs ht
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ih hy ht
    · exact ⟨x, hs, y, hy, hxy⟩

private lemma deg2_other_neighbor {V : Type} [Fintype V] (G : SimpleGraph V)
    {a x : V} (hx : G.degree x = 2) (hax : G.Adj a x) :
    ∃ y : V, G.Adj x y ∧ y ≠ a := by
  have hcard : ((G.neighborFinset x).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x a).mpr hax.symm),
      G.card_neighborFinset_eq_degree, hx]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase a).card)
  rw [Finset.mem_erase, G.mem_neighborFinset] at hy
  exact ⟨y, hy.2, hy.1⟩

private lemma classify_deg2_component {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (h3 : ∃ a : V, 3 ≤ G.degree a)
    (hno4 : ¬ ∃ u x₁ x₂ x₃ x₄ w : V, ([u, x₁, x₂, x₃, x₄, w] : List V).Nodup ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧ G.degree x₄ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ w)
    (hnoC4 : ¬ ∃ u x₁ x₂ x₃ : V, ([u, x₁, x₂, x₃] : List V).Nodup ∧ 3 ≤ G.degree u ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ u)
    (C : (G.induce {v : V | G.degree v = 2}).ConnectedComponent) :
    ∃ sh : ThreadShape V, sh.isValid G (Subtype.val '' C.supp) := by
  let V₂ := {v : V | G.degree v = 2}
  let H₂ : SimpleGraph V₂ := G.induce V₂
  let S : Set V := Subtype.val '' C.supp
  have hS_deg : ∀ z ∈ S, G.degree z = 2 := by
    rintro z ⟨w, _, rfl⟩; exact w.2
  have hS_out : C.out.1 ∈ S := ⟨C.out, C.out_eq, rfl⟩
  obtain ⟨a, ha⟩ := h3
  have ha_not : a ∉ S := fun h => by have := hS_deg a h; omega
  obtain ⟨p⟩ := hconn C.out.1 a
  obtain ⟨x₀, hx₀S, u, hu_not, hx₀u⟩ := walk_exit_set G S hS_out ha_not p
  have hx₀_deg : G.degree x₀ = 2 := hS_deg x₀ hx₀S
  have hu_deg3 : 3 ≤ G.degree u := by
    by_contra hlt
    have hu2 : G.degree u = 2 := by have := hmin u; omega
    rcases hx₀S with ⟨w₀, hw₀, rfl⟩
    have hadj_H : H₂.Adj w₀ ⟨u, hu2⟩ := hx₀u
    have huC : (⟨u, hu2⟩ : V₂) ∈ C.supp := by
      have heq : H₂.connectedComponentMk ⟨u, hu2⟩ = H₂.connectedComponentMk w₀ :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj_H.symm .nil⟩
      rw [C.mem_supp_iff, heq, ← C.mem_supp_iff]; exact hw₀
    exact hu_not ⟨⟨u, hu2⟩, huC, rfl⟩
  have hS_eq_of_closed : ∀ (T : Set V), x₀ ∈ T → T ⊆ S →
      (∀ x ∈ T, ∀ y : V, G.Adj x y → G.degree y = 2 → y ∈ T) → S = T := by
    intro T hx₀T hTS hcl
    refine Set.Subset.antisymm ?_ hTS
    rintro z ⟨wz, hwz, rfl⟩
    rcases hx₀S with ⟨w₀, hw₀, rfl⟩
    have hreach : H₂.Reachable w₀ wz := by
      apply SimpleGraph.ConnectedComponent.eq.mp
      rw [C.mem_supp_iff] at hw₀ hwz
      exact hw₀.trans hwz.symm
    obtain ⟨q⟩ := hreach
    suffices hwalk : ∀ {a b : V₂}, H₂.Walk a b → a.1 ∈ T → b.1 ∈ T from hwalk q hx₀T
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => intro hxT; exact ih (hcl x.1 hxT y.1 hxy y.2)
  have hS_deg2_mem : ∀ x ∈ S, ∀ y : V, G.Adj x y → G.degree y = 2 → y ∈ S := by
    rintro x ⟨wx, hwx, rfl⟩ y hxy hy2
    have hadj_H : H₂.Adj wx ⟨y, hy2⟩ := hxy
    have hyC : (⟨y, hy2⟩ : V₂) ∈ C.supp := by
      have heq : H₂.connectedComponentMk ⟨y, hy2⟩ = H₂.connectedComponentMk wx :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj_H.symm .nil⟩
      rw [C.mem_supp_iff, heq, ← C.mem_supp_iff]; exact hwx
    exact ⟨⟨y, hy2⟩, hyC, rfl⟩
  obtain ⟨y₀, hx₀y₀, hy₀_neu⟩ := deg2_other_neighbor G hx₀_deg hx₀u.symm
  have hnb_x₀ := deg2_pair_neighbors G hx₀_deg hy₀_neu.symm hx₀u hx₀y₀
  by_cases hy₀_3 : 3 ≤ G.degree y₀
  · have hT_sub : ({x₀} : Set V) ⊆ S := by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hx₀S
    have hS_eq : S = {x₀} := hS_eq_of_closed {x₀} rfl hT_sub fun x hx y hxy hy2 => by
      rw [Set.mem_singleton_iff.mp hx] at hxy
      rcases (hnb_x₀ y).mp hxy with rfl | rfl <;> omega
    refine ⟨.t1 u y₀ x₀, ?_, hu_deg3, hy₀_3, hx₀_deg, hx₀u.symm, hx₀y₀, hS_eq⟩
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hy₀_neu.symm, G.ne_of_adj hx₀u.symm⟩, G.ne_of_adj hx₀y₀.symm⟩
  · have hy₀_deg : G.degree y₀ = 2 := by have := hmin y₀; omega
    have hy₀S : y₀ ∈ S := hS_deg2_mem x₀ hx₀S y₀ hx₀y₀ hy₀_deg
    obtain ⟨y₁, hy₀y₁, hy₁_nex₀⟩ := deg2_other_neighbor G hy₀_deg hx₀y₀
    have hnb_y₀ := deg2_pair_neighbors G hy₀_deg hy₁_nex₀.symm hx₀y₀.symm hy₀y₁
    by_cases hy₁_3 : 3 ≤ G.degree y₁
    · by_cases hy₁u : y₁ = u
      · have hT_sub : ({x₀, y₀} : Set V) ⊆ S := by
          intro z hz; rcases hz with rfl | rfl <;> assumption
        have hS_eq : S = {x₀, y₀} := hS_eq_of_closed {x₀, y₀} (Or.inl rfl) hT_sub fun x hx y hxy hy2 => by
          rcases hx with rfl | rfl
          · rcases (hnb_x₀ y).mp hxy with rfl | rfl
            · omega
            · exact Or.inr rfl
          · rcases (hnb_y₀ y).mp hxy with rfl | rfl
            · exact Or.inl rfl
            · omega
        refine ⟨.c3 u x₀ y₀, ?_, hu_deg3, hx₀_deg, hy₀_deg, hx₀u.symm, hx₀y₀, hy₁u ▸ hy₀y₁, hS_eq⟩
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨G.ne_of_adj hx₀u.symm, hy₀_neu.symm⟩, G.ne_of_adj hx₀y₀⟩
      · have hT_sub : ({x₀, y₀} : Set V) ⊆ S := by
          intro z hz; rcases hz with rfl | rfl <;> assumption
        have hS_eq : S = {x₀, y₀} := hS_eq_of_closed {x₀, y₀} (Or.inl rfl) hT_sub fun x hx y hxy hy2 => by
          rcases hx with rfl | rfl
          · rcases (hnb_x₀ y).mp hxy with rfl | rfl
            · omega
            · exact Or.inr rfl
          · rcases (hnb_y₀ y).mp hxy with rfl | rfl
            · exact Or.inl rfl
            · omega
        refine ⟨.t2 u y₁ x₀ y₀, ?_, hu_deg3, hy₁_3, hx₀_deg, hy₀_deg, hx₀u.symm, hx₀y₀, hy₀y₁, hS_eq⟩
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨Ne.symm hy₁u, G.ne_of_adj hx₀u.symm, hy₀_neu.symm⟩,
          ⟨hy₁_nex₀, G.ne_of_adj hy₀y₁.symm⟩, G.ne_of_adj hx₀y₀⟩
    · have hy₁_deg : G.degree y₁ = 2 := by have := hmin y₁; omega
      have hy₁S : y₁ ∈ S := hS_deg2_mem y₀ hy₀S y₁ hy₀y₁ hy₁_deg
      obtain ⟨y₂, hy₁y₂, hy₂_ney₀⟩ := deg2_other_neighbor G hy₁_deg hy₀y₁
      have hnb_y₁ := deg2_pair_neighbors G hy₁_deg hy₂_ney₀.symm hy₀y₁.symm hy₁y₂
      have hy₂_nex₀ : y₂ ≠ x₀ := fun e => by
        have : G.Adj x₀ y₁ := e ▸ hy₁y₂.symm
        rcases (hnb_x₀ y₁).mp this with h | h
        · rw [h] at hy₁_deg; omega
        · exact G.ne_of_adj hy₀y₁ (h.symm)
      by_cases hy₂_3 : 3 ≤ G.degree y₂
      · by_cases hy₂u : y₂ = u
        · exfalso; apply hnoC4
          refine ⟨u, x₀, y₀, y₁, ?_, hu_deg3, hx₀_deg, hy₀_deg, hy₁_deg,
            hx₀u.symm, hx₀y₀, hy₀y₁, hy₂u ▸ hy₁y₂⟩
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          have hux₁ : u ≠ y₁ := fun e => by rw [← e] at hy₁_deg; omega
          exact ⟨⟨G.ne_of_adj hx₀u.symm, hy₀_neu.symm, hux₁⟩,
            ⟨G.ne_of_adj hx₀y₀, hy₁_nex₀.symm⟩, G.ne_of_adj hy₀y₁⟩
        · have hT_sub : ({x₀, y₀, y₁} : Set V) ⊆ S := by
            intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
          have hS_eq : S = {x₀, y₀, y₁} :=
              hS_eq_of_closed {x₀, y₀, y₁} (Or.inl rfl) hT_sub fun x hx y hxy hy2 => by
            rcases hx with rfl | rfl | rfl
            · rcases (hnb_x₀ y).mp hxy with rfl | rfl
              · omega
              · exact Or.inr (Or.inl rfl)
            · rcases (hnb_y₀ y).mp hxy with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            · rcases (hnb_y₁ y).mp hxy with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · omega
          refine ⟨.t3 u y₂ x₀ y₀ y₁, ?_, hu_deg3, hy₂_3, hx₀_deg, hy₀_deg, hy₁_deg,
            hx₀u.symm, hx₀y₀, hy₀y₁, hy₁y₂, hS_eq⟩
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          have hux₁ : u ≠ y₁ := fun e => by rw [← e] at hy₁_deg; omega
          have hy₂y₁ : y₂ ≠ y₁ := G.ne_of_adj hy₁y₂.symm
          exact ⟨⟨Ne.symm hy₂u, G.ne_of_adj hx₀u.symm, hy₀_neu.symm, hux₁⟩,
            ⟨hy₂_nex₀, hy₂_ney₀, hy₂y₁⟩,
            ⟨G.ne_of_adj hx₀y₀, hy₁_nex₀.symm⟩, G.ne_of_adj hy₀y₁⟩
      · have hy₂_deg : G.degree y₂ = 2 := by have := hmin y₂; omega
        have hy₂S : y₂ ∈ S := hS_deg2_mem y₁ hy₁S y₂ hy₁y₂ hy₂_deg
        obtain ⟨y₃, hy₂y₃, hy₃_ney₁⟩ := deg2_other_neighbor G hy₂_deg hy₁y₂
        have hnb_y₂ := deg2_pair_neighbors G hy₂_deg hy₃_ney₁.symm hy₁y₂.symm hy₂y₃
        have hy₃_nex₀ : y₃ ≠ x₀ := fun e => by
          have : G.Adj x₀ y₂ := e ▸ hy₂y₃.symm
          rcases (hnb_x₀ y₂).mp this with h | h
          · rw [h] at hy₂_deg; omega
          · exact hy₂_ney₀ h
        have hy₃_ney₀ : y₃ ≠ y₀ := fun e => by
          have : G.Adj y₀ y₂ := e ▸ hy₂y₃.symm
          rcases (hnb_y₀ y₂).mp this with h | h
          · exact hy₂_nex₀ h
          · exact G.ne_of_adj hy₁y₂ h.symm
        by_cases hy₃u : y₃ = u
        · have hT_sub : ({x₀, y₀, y₁, y₂} : Set V) ⊆ S := by
            intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hS_eq : S = {x₀, y₀, y₁, y₂} :=
              hS_eq_of_closed {x₀, y₀, y₁, y₂} (Or.inl rfl) hT_sub fun x hx y hxy hy2 => by
            rcases hx with rfl | rfl | rfl | rfl
            · rcases (hnb_x₀ y).mp hxy with rfl | rfl
              · omega
              · exact Or.inr (Or.inl rfl)
            · rcases (hnb_y₀ y).mp hxy with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
            · rcases (hnb_y₁ y).mp hxy with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rcases (hnb_y₂ y).mp hxy with rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · rw [hy₃u] at hy2; omega
          refine ⟨.c5 u x₀ y₀ y₁ y₂, ?_, hu_deg3, hx₀_deg, hy₀_deg, hy₁_deg, hy₂_deg,
            hx₀u.symm, hx₀y₀, hy₀y₁, hy₁y₂, hy₃u ▸ hy₂y₃, hS_eq⟩
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          have hux₁ : u ≠ y₁ := fun e => by rw [← e] at hy₁_deg; omega
          have hux₂ : u ≠ y₂ := fun e => by rw [← e] at hy₂_deg; omega
          exact ⟨⟨G.ne_of_adj hx₀u.symm, hy₀_neu.symm, hux₁, hux₂⟩,
            ⟨G.ne_of_adj hx₀y₀, hy₁_nex₀.symm, hy₂_nex₀.symm⟩,
            ⟨G.ne_of_adj hy₀y₁, hy₂_ney₀.symm⟩, G.ne_of_adj hy₁y₂⟩
        · exfalso; apply hno4
          refine ⟨u, x₀, y₀, y₁, y₂, y₃, ?_, hx₀_deg, hy₀_deg, hy₁_deg, hy₂_deg,
            hx₀u.symm, hx₀y₀, hy₀y₁, hy₁y₂, hy₂y₃⟩
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          have hux₁ : u ≠ y₁ := fun e => by rw [← e] at hy₁_deg; omega
          have hux₂ : u ≠ y₂ := fun e => by rw [← e] at hy₂_deg; omega
          exact ⟨⟨G.ne_of_adj hx₀u.symm, hy₀_neu.symm, hux₁, hux₂, Ne.symm hy₃u⟩,
            ⟨G.ne_of_adj hx₀y₀, hy₁_nex₀.symm, hy₂_nex₀.symm, hy₃_nex₀.symm⟩,
            ⟨G.ne_of_adj hy₀y₁, hy₂_ney₀.symm, hy₃_ney₀.symm⟩,
            ⟨G.ne_of_adj hy₁y₂, hy₃_ney₁.symm⟩, G.ne_of_adj hy₂y₃⟩

private lemma argmin2_le {V : Type} (y : V → ℝ) (A B : Finset V) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    ∑ z ∈ (if ∑ z ∈ A, y z ≤ ∑ z ∈ B, y z then A else B), y z ≤
      c₁ * ∑ z ∈ A, y z + c₂ * ∑ z ∈ B, y z := by
  set a := ∑ z ∈ A, y z
  set b := ∑ z ∈ B, y z
  split_ifs with h
  · change a ≤ c₁ * a + c₂ * b
    have h1 : c₁ * a + c₂ * a = a := by linear_combination a * hsum
    nlinarith [mul_le_mul_of_nonneg_left h hc₂]
  · change b ≤ c₁ * a + c₂ * b
    have h1 : c₁ * b + c₂ * b = b := by linear_combination b * hsum
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hc₁]

private lemma argmin3_le {V : Type} (y : V → ℝ) (A B C : Finset V) :
    ∑ z ∈ (if ∑ z ∈ A, y z ≤ ∑ z ∈ B, y z ∧ ∑ z ∈ A, y z ≤ ∑ z ∈ C, y z then A
           else if ∑ z ∈ B, y z ≤ ∑ z ∈ C, y z then B else C), y z ≤
      (1 / 2 : ℝ) * ∑ z ∈ A, y z + (1 / 4 : ℝ) * ∑ z ∈ B, y z + (1 / 4 : ℝ) * ∑ z ∈ C, y z := by
  set a := ∑ z ∈ A, y z
  set b := ∑ z ∈ B, y z
  set c := ∑ z ∈ C, y z
  split_ifs with h1 h2
  · linarith [h1.1, h1.2]
  · by_cases hba : b ≤ a
    · linarith
    · push Not at h1; linarith [h1 (le_of_lt (lt_of_not_ge hba))]
  · by_cases hca : c ≤ a
    · linarith [lt_of_not_ge h2]
    · push Not at h1; linarith [h1 (le_of_lt ((lt_of_not_ge hca).trans (lt_of_not_ge h2)))]

private lemma sum_boolProdMeasure' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ f : ι → Bool, boolProdMeasure p f = 1 := by
  convert sum_boolProdMeasure p

private lemma sum_boolProdMeasure_mono' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (P Q : (ι → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ f, P f → Q f) :
    ∑ f : ι → Bool, (if P f then boolProdMeasure p f else 0) ≤
      ∑ f : ι → Bool, (if Q f then boolProdMeasure p f else 0) := by
  convert sum_boolProdMeasure_mono p hp P Q hPQ

private lemma prob_eq₁' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (i₁ : ι) (b₁ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) := by
  convert prob_eq₁ p i₁ b₁

private lemma prob_eq₂' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) (b₁ b₂ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ ∧ f i₂ = b₂ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) := by
  convert prob_eq₂ p h12 b₁ b₂

private lemma prob_eq₃' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (b₁ b₂ b₃ : Bool) :
    ∑ f : ι → Bool, (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) := by
  convert prob_eq₃ p h12 h13 h23 b₁ b₂ b₃

private lemma prob_eq₄' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ i₃ i₄ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) (b₁ b₂ b₃ b₄ : Bool) :
    ∑ f : ι → Bool,
        (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄ then boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) * (if b₄ then p i₄ else 1 - p i₄) := by
  convert prob_eq₄ p h12 h13 h14 h23 h24 h34 b₁ b₂ b₃ b₄

private lemma prob_eq₅' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ i₃ i₄ i₅ : ι}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h15 : i₁ ≠ i₅)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h25 : i₂ ≠ i₅)
    (h34 : i₃ ≠ i₄) (h35 : i₃ ≠ i₅) (h45 : i₄ ≠ i₅) (b₁ b₂ b₃ b₄ b₅ : Bool) :
    ∑ f : ι → Bool,
        (if f i₁ = b₁ ∧ f i₂ = b₂ ∧ f i₃ = b₃ ∧ f i₄ = b₄ ∧ f i₅ = b₅ then
          boolProdMeasure p f else 0) =
      (if b₁ then p i₁ else 1 - p i₁) * (if b₂ then p i₂ else 1 - p i₂) *
        (if b₃ then p i₃ else 1 - p i₃) * (if b₄ then p i₄ else 1 - p i₄) *
        (if b₅ then p i₅ else 1 - p i₅) := by
  convert prob_eq₅ p h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 b₁ b₂ b₃ b₄ b₅

private lemma sum_bool_cases₁ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (i₁ : ι) (f : Bool → ℝ) :
    ∑ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) =
      p i₁ * f true + (1 - p i₁) * f false := by
  have hterm : ∀ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) =
      (if ω i₁ = true then boolProdMeasure p ω else 0) * f true +
      (if ω i₁ = false then boolProdMeasure p ω else 0) * f false := by
    intro ω; cases h : ω i₁ <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, prob_eq₁']
  simp

private lemma sum_bool_cases₂ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) (f : Bool → Bool → ℝ) :
    ∑ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) (ω i₂) =
      p i₁ * p i₂ * f true true +
      p i₁ * (1 - p i₂) * f true false +
      (1 - p i₁) * p i₂ * f false true +
      (1 - p i₁) * (1 - p i₂) * f false false := by
  have hterm : ∀ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) (ω i₂) =
      (if ω i₁ = true ∧ ω i₂ = true then boolProdMeasure p ω else 0) * f true true +
      (if ω i₁ = true ∧ ω i₂ = false then boolProdMeasure p ω else 0) * f true false +
      (if ω i₁ = false ∧ ω i₂ = true then boolProdMeasure p ω else 0) * f false true +
      (if ω i₁ = false ∧ ω i₂ = false then boolProdMeasure p ω else 0) * f false false := by
    intro ω; cases h1 : ω i₁ <;> cases h2 : ω i₂ <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, prob_eq₂' p h12]
  simp

private lemma sum_bool_cases₃ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (f : Bool → Bool → Bool → ℝ) :
    ∑ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) (ω i₂) (ω i₃) =
      p i₁ * p i₂ * p i₃ * f true true true +
      p i₁ * p i₂ * (1 - p i₃) * f true true false +
      p i₁ * (1 - p i₂) * p i₃ * f true false true +
      p i₁ * (1 - p i₂) * (1 - p i₃) * f true false false +
      (1 - p i₁) * p i₂ * p i₃ * f false true true +
      (1 - p i₁) * p i₂ * (1 - p i₃) * f false true false +
      (1 - p i₁) * (1 - p i₂) * p i₃ * f false false true +
      (1 - p i₁) * (1 - p i₂) * (1 - p i₃) * f false false false := by
  have hterm : ∀ ω : ι → Bool, boolProdMeasure p ω * f (ω i₁) (ω i₂) (ω i₃) =
      (if ω i₁ = true ∧ ω i₂ = true ∧ ω i₃ = true then boolProdMeasure p ω else 0) * f true true true +
      (if ω i₁ = true ∧ ω i₂ = true ∧ ω i₃ = false then boolProdMeasure p ω else 0) * f true true false +
      (if ω i₁ = true ∧ ω i₂ = false ∧ ω i₃ = true then boolProdMeasure p ω else 0) * f true false true +
      (if ω i₁ = true ∧ ω i₂ = false ∧ ω i₃ = false then boolProdMeasure p ω else 0) * f true false false +
      (if ω i₁ = false ∧ ω i₂ = true ∧ ω i₃ = true then boolProdMeasure p ω else 0) * f false true true +
      (if ω i₁ = false ∧ ω i₂ = true ∧ ω i₃ = false then boolProdMeasure p ω else 0) * f false true false +
      (if ω i₁ = false ∧ ω i₂ = false ∧ ω i₃ = true then boolProdMeasure p ω else 0) * f false false true +
      (if ω i₁ = false ∧ ω i₂ = false ∧ ω i₃ = false then boolProdMeasure p ω else 0) * f false false false := by
    intro ω; cases h1 : ω i₁ <;> cases h2 : ω i₂ <;> cases h3 : ω i₃ <;> simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, prob_eq₃' p h12 h13 h23]
  simp

private lemma exp_ite_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (P : (ι → Bool) → Prop) [DecidablePred P] (c : ℝ) :
    ∑ ω : ι → Bool, boolProdMeasure p ω * (if P ω then c else 0) =
      (∑ ω : ι → Bool, if P ω then boolProdMeasure p ω else 0) * c := by
  have hterm : ∀ ω : ι → Bool, boolProdMeasure p ω * (if P ω then c else 0) =
      (if P ω then boolProdMeasure p ω else 0) * c := by
    intro ω; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_mul]

private def IsLobe {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : Prop :=
  3 ≤ G.degree u ∧ ∃ v : V, 3 ≤ G.degree v ∧ v ≠ u ∧
    ∀ x : V, G.Adj u x → G.degree x = 2 ∧ G.Adj x v

private lemma isLobe_base_unique {V : Type} [Fintype V] (G : SimpleGraph V) {u v₁ v₂ : V}
    (hdeg : 3 ≤ G.degree u) (hv₁_ne : v₁ ≠ u) (hv₂_ne : v₂ ≠ u)
    (hv₁ : ∀ x : V, G.Adj u x → G.degree x = 2 ∧ G.Adj x v₁)
    (hv₂ : ∀ x : V, G.Adj u x → G.degree x = 2 ∧ G.Adj x v₂) : v₁ = v₂ := by
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
  obtain ⟨hx2, hxv₁⟩ := hv₁ x hux
  obtain ⟨_, hxv₂⟩ := hv₂ x hux
  have hnb := deg2_pair_neighbors G hx2 hv₁_ne.symm hux.symm hxv₁
  rcases (hnb v₂).mp hxv₂ with rfl | rfl
  · exact absurd rfl hv₂_ne
  · rfl

private lemma isLobe_base_not_lobe {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected)
    (hnotK2d : ¬ ∃ u v : V, u ≠ v ∧
      (∀ w : V, w = u ∨ w = v ∨ (G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w)))
    {u v : V} (hu_deg : 3 ≤ G.degree u) (hv_deg : 3 ≤ G.degree v) (hvu : v ≠ u)
    (hu_adj : ∀ x : V, G.Adj u x → G.degree x = 2 ∧ G.Adj x v)
    (hv : IsLobe G v) : False := by
  rcases hv with ⟨_, v', _, hv'v, hv'_adj⟩
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
  obtain ⟨hx2, hxv⟩ := hu_adj x hux
  obtain ⟨_, hxv'⟩ := hv'_adj x hxv.symm
  have hnb := deg2_pair_neighbors G hx2 hvu.symm hux.symm hxv
  have hv'u : v' = u := by
    rcases (hnb v').mp hxv' with h | h
    · exact h
    · exact absurd h hv'v
  rw [hv'u] at hv'_adj
  apply hnotK2d
  refine ⟨u, v, hvu.symm, fun w => ?_⟩
  obtain ⟨p⟩ := hconn u w
  suffices hwalk : ∀ {a b : V}, G.Walk a b →
      (a = u ∨ a = v ∨ (G.degree a = 2 ∧ G.Adj u a ∧ G.Adj v a)) →
      (b = u ∨ b = v ∨ (G.degree b = 2 ∧ G.Adj u b ∧ G.Adj v b)) from
    hwalk p (Or.inl rfl)
  intro a b q
  induction q with
  | nil => exact id
  | @cons a y b hay _ ih =>
    intro ha
    apply ih
    rcases ha with rfl | rfl | ⟨ha2, hau, hav⟩
    · obtain ⟨hy2, hyv⟩ := hu_adj y hay
      exact Or.inr (Or.inr ⟨hy2, hay, hyv.symm⟩)
    · obtain ⟨hy2, hyu⟩ := hv'_adj y hay
      exact Or.inr (Or.inr ⟨hy2, hyu.symm, hay⟩)
    · rcases (deg2_pair_neighbors G ha2 hvu.symm hau.symm hav.symm y).mp hay with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

private noncomputable def D_comp_of_shape {V : Type}
    (y : V → ℝ) (ωV : V → Bool) (bC : Bool) : ThreadShape V → Finset V
  | .c3 u x₁ x₂ =>
      if ωV u then ∅ else if y x₁ ≤ y x₂ then {x₁} else {x₂}
  | .c5 u x₁ x₂ x₃ x₄ =>
      if ωV u then (if y x₂ ≤ y x₃ then {x₂} else {x₃})
      else
        let A : Finset V := {x₁, x₄}
        let B : Finset V := {x₁, x₃}
        let C : Finset V := {x₂, x₄}
        if ∑ z ∈ A, y z ≤ ∑ z ∈ B, y z ∧ ∑ z ∈ A, y z ≤ ∑ z ∈ C, y z then A
        else if ∑ z ∈ B, y z ≤ ∑ z ∈ C, y z then B else C
  | .t1 u v x =>
      if ωV u = false ∧ ωV v = false then {x} else ∅
  | .t2 u v x₁ x₂ =>
      match ωV u, ωV v with
      | true, true => ∅
      | true, false => {x₂}
      | false, true => {x₁}
      | false, false => if bC = false then {x₁} else {x₂}
  | .t3 u v x₁ x₂ x₃ =>
      match ωV u, ωV v with
      | true, true => {x₂}
      | true, false => {x₃}
      | false, true => {x₁}
      | false, false => if bC = true then {x₁, x₃} else {x₂}

private noncomputable def shapeSlack {V : Type} (y : V → ℝ) : ThreadShape V → ℝ
  | .c3 _ _ _ => 0
  | .c5 _ _ _ _ _ => 0
  | .t1 _ _ x => (5 / 49 : ℝ) * y x
  | .t2 _ _ x₁ x₂ => (1 / 49 : ℝ) * y x₁ + (1 / 49 : ℝ) * y x₂
  | .t3 _ _ x₁ _ x₃ => (1 / 49 : ℝ) * y x₁ + (1 / 49 : ℝ) * y x₃

private lemma D_comp_of_shape_exp_c3 {V Θ : Type} [Fintype V] [Fintype Θ]
    (p : (V ⊕ Θ) → ℝ) (hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ))
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) (c : Θ)
    (u x₁ x₂ : V) (hx12 : x₁ ≠ x₂) :
    ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c3 u x₁ x₂), y z) ≤
      (3 / 7 : ℝ) * (y x₁ + y x₂) := by
  have h1 : ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
      (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c3 u x₁ x₂), y z) =
      (4 / 7 : ℝ) * ∑ z ∈ (if y x₁ ≤ y x₂ then ({x₁} : Finset V) else {x₂}), y z := by
    have hcongr : ∀ ω : (V ⊕ Θ) → Bool,
        boolProdMeasure p ω *
          (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c3 u x₁ x₂), y z) =
        boolProdMeasure p ω *
          (fun b => if b then (0 : ℝ) else
            ∑ z ∈ (if y x₁ ≤ y x₂ then ({x₁} : Finset V) else {x₂}), y z) (ω (Sum.inl u)) := by
      intro ω
      cases h : ω (Sum.inl u) <;> simp [D_comp_of_shape, h]
    rw [Finset.sum_congr rfl (fun ω _ => hcongr ω),
      sum_bool_cases₁ p (Sum.inl u)
        (fun b => if b then (0 : ℝ) else ∑ z ∈ (if y x₁ ≤ y x₂ then ({x₁} : Finset V) else {x₂}), y z),
      hp_inl u]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have harg := argmin2_le y ({x₁} : Finset V) ({x₂} : Finset V)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Finset.sum_singleton] at harg
  rw [h1]
  linarith [hy x₁, hy x₂]

private lemma D_comp_of_shape_exp_c5 {V Θ : Type} [Fintype V] [Fintype Θ]
    (p : (V ⊕ Θ) → ℝ) (hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ))
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) (c : Θ)
    (u x₁ x₂ x₃ x₄ : V) (hnd : ([u, x₁, x₂, x₃, x₄] : List V).Nodup) :
    ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c5 u x₁ x₂ x₃ x₄), y z) ≤
      (3 / 7 : ℝ) * (y x₁ + y x₂ + y x₃ + y x₄) := by
  have hne : x₁ ≠ x₄ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₄ := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  let T : Finset V := if y x₂ ≤ y x₃ then {x₂} else {x₃}
  let A : Finset V := {x₁, x₄}
  let B : Finset V := {x₁, x₃}
  let C : Finset V := {x₂, x₄}
  let M : Finset V :=
    if ∑ z ∈ A, y z ≤ ∑ z ∈ B, y z ∧ ∑ z ∈ A, y z ≤ ∑ z ∈ C, y z then A
    else if ∑ z ∈ B, y z ≤ ∑ z ∈ C, y z then B else C
  have h1 : ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
      (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c5 u x₁ x₂ x₃ x₄), y z) =
      (3 / 7 : ℝ) * (∑ z ∈ T, y z) + (4 / 7 : ℝ) * (∑ z ∈ M, y z) := by
    have hcongr : ∀ ω : (V ⊕ Θ) → Bool,
        boolProdMeasure p ω *
          (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.c5 u x₁ x₂ x₃ x₄), y z) =
        boolProdMeasure p ω *
          (fun b => if b then ∑ z ∈ T, y z else ∑ z ∈ M, y z) (ω (Sum.inl u)) := by
      intro ω
      cases h : ω (Sum.inl u) <;> simp [D_comp_of_shape, T, M, A, B, C, h]
    rw [Finset.sum_congr rfl (fun ω _ => hcongr ω),
      sum_bool_cases₁ p (Sum.inl u) (fun b => if b then ∑ z ∈ T, y z else ∑ z ∈ M, y z),
      hp_inl u]
    simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  have hT := argmin2_le y ({x₂} : Finset V) ({x₃} : Finset V)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Finset.sum_singleton] at hT
  have hM := argmin3_le y A B C
  change ∑ z ∈ M, y z ≤ (1 / 2 : ℝ) * ∑ z ∈ A, y z + (1 / 4 : ℝ) * ∑ z ∈ B, y z +
    (1 / 4 : ℝ) * ∑ z ∈ C, y z at hM
  have hA : ∑ z ∈ A, y z = y x₁ + y x₄ := Finset.sum_pair hne.1
  have hB : ∑ z ∈ B, y z = y x₁ + y x₃ := Finset.sum_pair hne.2.1
  have hC : ∑ z ∈ C, y z = y x₂ + y x₄ := Finset.sum_pair hne.2.2
  rw [hA, hB, hC] at hM
  rw [h1]
  linarith [hy x₁, hy x₂, hy x₃, hy x₄]

private lemma D_comp_of_shape_exp_t1 {V Θ : Type} [Fintype V] [Fintype Θ]
    (p : (V ⊕ Θ) → ℝ) (hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ))
    (y : V → ℝ) (c : Θ) (u v x : V) (huv : u ≠ v) :
    ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t1 u v x), y z) +
      (5 / 49 : ℝ) * y x = (3 / 7 : ℝ) * y x := by
  have hcongr : ∀ ω : (V ⊕ Θ) → Bool,
      boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t1 u v x), y z) =
      boolProdMeasure p ω *
        (fun b₁ b₂ => if b₁ = false ∧ b₂ = false then y x else 0) (ω (Sum.inl u)) (ω (Sum.inl v)) := by
    intro ω
    cases h1 : ω (Sum.inl u) <;> cases h2 : ω (Sum.inl v) <;> simp [D_comp_of_shape, h1, h2]
  rw [Finset.sum_congr rfl (fun ω _ => hcongr ω)]
  rw [sum_bool_cases₂ p (Sum.inl_injective.ne huv)
    (fun b₁ b₂ => if b₁ = false ∧ b₂ = false then y x else 0), hp_inl u, hp_inl v]
  norm_num; ring

private lemma D_comp_of_shape_exp_t2 {V Θ : Type} [Fintype V] [Fintype Θ]
    (p : (V ⊕ Θ) → ℝ) (hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ))
    (hp_inr : ∀ c : Θ, p (Sum.inr c) = (1 / 2 : ℝ))
    (y : V → ℝ) (c : Θ) (u v x₁ x₂ : V) (huv : u ≠ v) :
    ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t2 u v x₁ x₂), y z) +
      ((1 / 49 : ℝ) * y x₁ + (1 / 49 : ℝ) * y x₂) = (3 / 7 : ℝ) * (y x₁ + y x₂) := by
  have h12 : (Sum.inl u : V ⊕ Θ) ≠ Sum.inl v := Sum.inl_injective.ne huv
  have h13 : (Sum.inl u : V ⊕ Θ) ≠ Sum.inr c := by simp
  have h23 : (Sum.inl v : V ⊕ Θ) ≠ Sum.inr c := by simp
  have hcongr : ∀ ω : (V ⊕ Θ) → Bool,
      boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t2 u v x₁ x₂), y z) =
      boolProdMeasure p ω *
        (fun b₁ b₂ b₃ => match b₁, b₂ with
          | true, true => 0
          | true, false => y x₂
          | false, true => y x₁
          | false, false => if b₃ = false then y x₁ else y x₂)
        (ω (Sum.inl u)) (ω (Sum.inl v)) (ω (Sum.inr c)) := by
    intro ω
    cases h1 : ω (Sum.inl u) <;> cases h2 : ω (Sum.inl v) <;> cases h3 : ω (Sum.inr c) <;>
      simp [D_comp_of_shape, h1, h2]
  rw [Finset.sum_congr rfl (fun ω _ => hcongr ω)]
  rw [sum_bool_cases₃ p h12 h13 h23 (fun b₁ b₂ b₃ => match b₁, b₂ with
    | true, true => 0
    | true, false => y x₂
    | false, true => y x₁
    | false, false => if b₃ = false then y x₁ else y x₂), hp_inl u, hp_inl v, hp_inr c]
  norm_num; ring

private lemma D_comp_of_shape_exp_t3 {V Θ : Type} [Fintype V] [Fintype Θ]
    (p : (V ⊕ Θ) → ℝ) (hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ))
    (hp_inr : ∀ c : Θ, p (Sum.inr c) = (1 / 2 : ℝ))
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) (c : Θ) (u v x₁ x₂ x₃ : V)
    (huv : u ≠ v) (hx13 : x₁ ≠ x₃) :
    ∑ ω : (V ⊕ Θ) → Bool, boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t3 u v x₁ x₂ x₃), y z) +
      ((1 / 49 : ℝ) * y x₁ + (1 / 49 : ℝ) * y x₃) ≤ (3 / 7 : ℝ) * (y x₁ + y x₂ + y x₃) := by
  have h12 : (Sum.inl u : V ⊕ Θ) ≠ Sum.inl v := Sum.inl_injective.ne huv
  have h13 : (Sum.inl u : V ⊕ Θ) ≠ Sum.inr c := by simp
  have h23 : (Sum.inl v : V ⊕ Θ) ≠ Sum.inr c := by simp
  have hcongr : ∀ ω : (V ⊕ Θ) → Bool,
      boolProdMeasure p ω *
        (∑ z ∈ D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr c)) (.t3 u v x₁ x₂ x₃), y z) =
      boolProdMeasure p ω *
        (fun b₁ b₂ b₃ => match b₁, b₂ with
          | true, true => y x₂
          | true, false => y x₃
          | false, true => y x₁
          | false, false => if b₃ = true then y x₁ + y x₃ else y x₂)
        (ω (Sum.inl u)) (ω (Sum.inl v)) (ω (Sum.inr c)) := by
    intro ω
    cases h1 : ω (Sum.inl u) <;> cases h2 : ω (Sum.inl v) <;> cases h3 : ω (Sum.inr c) <;>
      simp [D_comp_of_shape, h1, h2, Finset.sum_pair hx13]
  rw [Finset.sum_congr rfl (fun ω _ => hcongr ω)]
  rw [sum_bool_cases₃ p h12 h13 h23 (fun b₁ b₂ b₃ => match b₁, b₂ with
    | true, true => y x₂
    | true, false => y x₃
    | false, true => y x₁
    | false, false => if b₃ = true then y x₁ + y x₃ else y x₂), hp_inl u, hp_inl v, hp_inr c]
  norm_num
  linarith [hy x₁, hy x₂, hy x₃]

private lemma D_comp_of_shape_subset {V : Type} [Fintype V] (G : SimpleGraph V)
    (y : V → ℝ) (ωV : V → Bool) (bC : Bool) (sh : ThreadShape V) (S : Set V)
    (hval : sh.isValid G S) :
    ∀ z ∈ D_comp_of_shape y ωV bC sh, z ∈ S := by
  cases sh with
  | c3 u x₁ x₂ =>
    rcases hval with ⟨_, _, _, _, _, _, _, rfl⟩
    intro z hz
    dsimp [D_comp_of_shape] at hz
    split_ifs at hz <;> simp_all
  | c5 u x₁ x₂ x₃ x₄ =>
    rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
    intro z hz
    dsimp [D_comp_of_shape] at hz
    split_ifs at hz <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz ⊢ <;> tauto
  | t1 u v x =>
    rcases hval with ⟨_, _, _, _, _, _, rfl⟩
    intro z hz
    dsimp [D_comp_of_shape] at hz
    split_ifs at hz <;> simp_all
  | t2 u v x₁ x₂ =>
    rcases hval with ⟨_, _, _, _, _, _, _, _, rfl⟩
    intro z hz
    cases h1 : ωV u <;> cases h2 : ωV v <;> simp [D_comp_of_shape, h1, h2] at hz <;>
      (try split_ifs at hz) <;> simp_all
  | t3 u v x₁ x₂ x₃ =>
    rcases hval with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    intro z hz
    cases h1 : ωV u <;> cases h2 : ωV v <;> simp [D_comp_of_shape, h1, h2] at hz
    · split_ifs at hz <;> simp_all <;> tauto
    · simp_all
    · simp_all
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma D_comp_of_shape_dom {V : Type} [Fintype V] (G : SimpleGraph V)
    (y : V → ℝ) (ωV : V → Bool) (bC : Bool) (sh : ThreadShape V) (S : Set V)
    (hval : sh.isValid G S) :
    (∀ z ∈ S, (∃ u : V, 3 ≤ G.degree u ∧ ωV u = true ∧ G.Adj u z) ∨
      (z ∈ D_comp_of_shape y ωV bC sh ∨ ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w z)) ∧
    (∀ u x₁ x₂, sh = .c3 u x₁ x₂ → ωV u = false →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w u) ∧
    (∀ u x₁ x₂ x₃ x₄, sh = .c5 u x₁ x₂ x₃ x₄ → ωV u = false →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w u) ∧
    (∀ u v x, sh = .t1 u v x → ωV u = false → ωV v = false →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w u) ∧
    (∀ u v x₁ x₂, sh = .t2 u v x₁ x₂ → ωV u = false → ¬ (ωV v = false ∧ bC = true) →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w u) ∧
    (∀ u v x₁ x₂, sh = .t2 u v x₁ x₂ → ωV v = false → ¬ (ωV u = false ∧ bC = false) →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w v) ∧
    (∀ u v x₁ x₂ x₃, sh = .t3 u v x₁ x₂ x₃ → ωV u = false → ¬ (ωV v = false ∧ bC = false) →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w u) ∧
    (∀ u v x₁ x₂ x₃, sh = .t3 u v x₁ x₂ x₃ → ωV v = false → ¬ (ωV u = false ∧ bC = false) →
      ∃ w ∈ D_comp_of_shape y ωV bC sh, G.Adj w v) := by
  cases sh with
  | c3 u x₁ x₂ =>
    rcases hval with ⟨_, hu3, _, _, hux1, hx12, hx2u, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      cases hu : ωV u
      · right
        dsimp [D_comp_of_shape]; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hz with rfl | rfl
        · split_ifs
          · left; simp
          · right; exact ⟨x₂, by simp, hx12.symm⟩
        · split_ifs
          · right; exact ⟨x₁, by simp, hx12⟩
          · left; simp
      · left
        rcases hz with rfl | rfl
        · exact ⟨u, hu3, hu, hux1⟩
        · exact ⟨u, hu3, hu, hx2u.symm⟩
    · rintro u' x₁' x₂' h_eq hu
      cases h_eq
      dsimp [D_comp_of_shape]; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ⟨x₁, by simp, hux1.symm⟩
      · exact ⟨x₂, by simp, hx2u⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | c5 u x₁ x₂ x₃ x₄ =>
    rcases hval with ⟨_, hu3, _, _, _, _, hux1, hx12, hx23, hx34, hx4u, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      cases hu : ωV u
      · right
        dsimp [D_comp_of_shape]; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hz with rfl | rfl | rfl | rfl <;> split_ifs
        · left; simp
        · left; simp
        · right; exact ⟨x₂, by simp, hx12.symm⟩
        · right; exact ⟨x₁, by simp, hx12⟩
        · right; exact ⟨x₃, by simp, hx23.symm⟩
        · left; simp
        · right; exact ⟨x₄, by simp, hx34.symm⟩
        · left; simp
        · right; exact ⟨x₂, by simp, hx23⟩
        · left; simp
        · right; exact ⟨x₃, by simp, hx34⟩
        · left; simp
      · dsimp [D_comp_of_shape]; rw [hu]; simp only [↓reduceIte]
        rcases hz with rfl | rfl | rfl | rfl
        · left; exact ⟨u, hu3, hu, hux1⟩
        · right; split_ifs
          · left; simp
          · right; exact ⟨x₃, by simp, hx23.symm⟩
        · right; split_ifs
          · right; exact ⟨x₂, by simp, hx23⟩
          · left; simp
        · left; exact ⟨u, hu3, hu, hx4u.symm⟩
    · intro; simp only [reduceCtorEq, false_implies, implies_true]
    · rintro u' x₁' x₂' x₃' x₄' h_eq hu
      cases h_eq
      dsimp [D_comp_of_shape]; rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ⟨x₁, by simp, hux1.symm⟩
      · exact ⟨x₁, by simp, hux1.symm⟩
      · exact ⟨x₄, by simp, hx4u⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | t1 u v x =>
    rcases hval with ⟨_, hu3, hv3, _, hux, hxv, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; rw [Set.mem_singleton_iff.mp hz]
      cases hu : ωV u <;> cases hv : ωV v
      · right; left; simp [D_comp_of_shape, hu, hv]
      · left; exact ⟨v, hv3, hv, hxv.symm⟩
      · left; exact ⟨u, hu3, hu, hux⟩
      · left; exact ⟨u, hu3, hu, hux⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro u' v' x' h_eq hu hv; cases h_eq
      exact ⟨x, by simp [D_comp_of_shape, hu, hv], hux.symm⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | t2 u v x₁ x₂ =>
    rcases hval with ⟨_, hu3, hv3, _, _, hux1, hx12, hx2v, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      cases hu : ωV u <;> cases hv : ωV v
      · right; dsimp [D_comp_of_shape]; rw [hu, hv]; simp only
        rcases hz with rfl | rfl
        · split_ifs
          · left; simp
          · right; exact ⟨x₂, by simp, hx12.symm⟩
        · split_ifs
          · right; exact ⟨x₁, by simp, hx12⟩
          · left; simp
      · right; dsimp [D_comp_of_shape]; rw [hu, hv]; simp only
        rcases hz with rfl | rfl
        · left; simp
        · right; exact ⟨x₁, by simp, hx12⟩
      · rcases hz with rfl | rfl
        · left; exact ⟨u, hu3, hu, hux1⟩
        · right; left; simp [D_comp_of_shape, hu, hv]
      · left; rcases hz with rfl | rfl
        · exact ⟨u, hu3, hu, hux1⟩
        · exact ⟨v, hv3, hv, hx2v.symm⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro u' v' x₁' x₂' h_eq hu hnot; cases h_eq
      cases hv : ωV v
      · have hb : bC = false := by cases hb' : bC <;> simp_all
        exact ⟨x₁, by simp [D_comp_of_shape, hu, hv, hb], hux1.symm⟩
      · exact ⟨x₁, by simp [D_comp_of_shape, hu, hv], hux1.symm⟩
    · rintro u' v' x₁' x₂' h_eq hv hnot; cases h_eq
      cases hu : ωV u
      · have hb : bC = true := by cases hb' : bC <;> simp_all
        exact ⟨x₂, by simp [D_comp_of_shape, hu, hv, hb], hx2v⟩
      · exact ⟨x₂, by simp [D_comp_of_shape, hu, hv], hx2v⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | t3 u v x₁ x₂ x₃ =>
    rcases hval with ⟨_, hu3, hv3, _, _, _, hux1, hx12, hx23, hx3v, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      cases hu : ωV u <;> cases hv : ωV v
      · right; dsimp [D_comp_of_shape]; rw [hu, hv]; simp only
        rcases hz with rfl | rfl | rfl
        · split_ifs
          · left; simp
          · right; exact ⟨x₂, by simp, hx12.symm⟩
        · split_ifs
          · right; exact ⟨x₁, by simp, hx12⟩
          · left; simp
        · split_ifs
          · left; simp
          · right; exact ⟨x₂, by simp, hx23⟩
      · dsimp [D_comp_of_shape]; rw [hu, hv]; simp only
        rcases hz with rfl | rfl | rfl
        · right; left; simp
        · right; right; exact ⟨x₁, by simp, hx12⟩
        · left; exact ⟨v, hv3, hv, hx3v.symm⟩
      · rcases hz with rfl | rfl | rfl
        · left; exact ⟨u, hu3, hu, hux1⟩
        · right; right; exact ⟨x₃, by simp [D_comp_of_shape, hu, hv], hx23.symm⟩
        · right; left; simp [D_comp_of_shape, hu, hv]
      · rcases hz with rfl | rfl | rfl
        · left; exact ⟨u, hu3, hu, hux1⟩
        · right; left; simp [D_comp_of_shape, hu, hv]
        · left; exact ⟨v, hv3, hv, hx3v.symm⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro u' v' x₁' x₂' x₃' h_eq hu hnot; cases h_eq
      cases hv : ωV v
      · have hb : bC = true := by cases hb' : bC <;> simp_all
        exact ⟨x₁, by simp [D_comp_of_shape, hu, hv, hb], hux1.symm⟩
      · exact ⟨x₁, by simp [D_comp_of_shape, hu, hv], hux1.symm⟩
    · rintro u' v' x₁' x₂' x₃' h_eq hv hnot; cases h_eq
      cases hu : ωV u
      · have hb : bC = true := by cases hb' : bC <;> simp_all
        exact ⟨x₃, by simp [D_comp_of_shape, hu, hv, hb], hx3v⟩
      · exact ⟨x₃, by simp [D_comp_of_shape, hu, hv], hx3v⟩

private lemma thread_adj_deg3 {V : Type} [Fintype V] (G : SimpleGraph V)
    (sh : ThreadShape V) (S : Set V) (hval : sh.isValid G S)
    {u z : V} (hz : z ∈ S) (hu3 : 3 ≤ G.degree u) (huz : G.Adj u z) :
    (∀ a x₁ x₂, sh = .c3 a x₁ x₂ → u = a ∧ (z = x₁ ∨ z = x₂)) ∧
    (∀ a x₁ x₂ x₃ x₄, sh = .c5 a x₁ x₂ x₃ x₄ → u = a ∧ (z = x₁ ∨ z = x₄)) ∧
    (∀ a b x, sh = .t1 a b x → z = x ∧ (u = a ∨ u = b)) ∧
    (∀ a b x₁ x₂, sh = .t2 a b x₁ x₂ → (u = a ∧ z = x₁) ∨ (u = b ∧ z = x₂)) ∧
    (∀ a b x₁ x₂ x₃, sh = .t3 a b x₁ x₂ x₃ → (u = a ∧ z = x₁) ∨ (u = b ∧ z = x₃)) := by
  cases sh with
  | c3 a x₁ x₂ =>
    rcases hval with ⟨hnd, _, hx1_deg, hx2_deg, hax1, hx12, hx2a, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro a' x₁' x₂' heq; cases heq
      have hne1 : a ≠ x₂ := G.ne_of_adj hx2a.symm
      have hne2 : x₁ ≠ a := G.ne_of_adj hax1.symm
      rcases hz with rfl | rfl
      · have hnb := deg2_pair_neighbors G hx1_deg hne1 hax1.symm hx12
        rcases (hnb u).mp huz.symm with rfl | rfl
        · exact ⟨rfl, Or.inl rfl⟩
        · omega
      · have hnb := deg2_pair_neighbors G hx2_deg hne2 hx12.symm hx2a
        rcases (hnb u).mp huz.symm with rfl | rfl
        · omega
        · exact ⟨rfl, Or.inr rfl⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | c5 a x₁ x₂ x₃ x₄ =>
    rcases hval with ⟨hnd, _, hx1d, hx2d, hx3d, hx4d, hax1, hx12, hx23, hx34, hx4a, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro a' x₁' x₂' x₃' x₄' heq; cases heq
      have hnd' : a ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ a := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      rcases hz with rfl | rfl | rfl | rfl
      · rcases (deg2_pair_neighbors G hx1d hnd'.1 hax1.symm hx12 u).mp huz.symm with rfl | rfl
        · exact ⟨rfl, Or.inl rfl⟩
        · omega
      · rcases (deg2_pair_neighbors G hx2d hnd'.2.1 hx12.symm hx23 u).mp huz.symm with rfl | rfl <;> omega
      · rcases (deg2_pair_neighbors G hx3d hnd'.2.2.1 hx23.symm hx34 u).mp huz.symm with rfl | rfl <;> omega
      · rcases (deg2_pair_neighbors G hx4d hnd'.2.2.2 hx34.symm hx4a u).mp huz.symm with rfl | rfl
        · omega
        · exact ⟨rfl, Or.inr rfl⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | t1 a b x =>
    rcases hval with ⟨hnd, _, _, hxd, hax, hxb, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro a' b' x' heq; cases heq
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨rfl, (deg2_pair_neighbors G hxd hab hax.symm hxb u).mp huz.symm⟩
    all_goals simp only [reduceCtorEq, false_implies, implies_true]
  | t2 a b x₁ x₂ =>
    rcases hval with ⟨hnd, _, _, hx1d, hx2d, hax1, hx12, hx2b, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro a' b' x₁' x₂' heq; cases heq
      have hne : a ≠ x₂ ∧ x₁ ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      rcases hz with rfl | rfl
      · rcases (deg2_pair_neighbors G hx1d hne.1 hax1.symm hx12 u).mp huz.symm with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · omega
      · rcases (deg2_pair_neighbors G hx2d hne.2 hx12.symm hx2b u).mp huz.symm with rfl | rfl
        · omega
        · exact Or.inr ⟨rfl, rfl⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
  | t3 a b x₁ x₂ x₃ =>
    rcases hval with ⟨hnd, _, _, hx1d, hx2d, hx3d, hax1, hx12, hx23, hx3b, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · simp only [reduceCtorEq, false_implies, implies_true]
    · rintro a' b' x₁' x₂' x₃' heq; cases heq
      have hne : a ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      rcases hz with rfl | rfl | rfl
      · rcases (deg2_pair_neighbors G hx1d hne.1 hax1.symm hx12 u).mp huz.symm with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · omega
      · rcases (deg2_pair_neighbors G hx2d hne.2.1 hx12.symm hx23 u).mp huz.symm with rfl | rfl <;> omega
      · rcases (deg2_pair_neighbors G hx3d hne.2.2 hx23.symm hx3b u).mp huz.symm with rfl | rfl
        · omega
        · exact Or.inr ⟨rfl, rfl⟩

private lemma good_of_indep_ge3_reduced {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (h3 : ∃ a : V, 3 ≤ G.degree a)
    (hindep : ∀ u v : V, G.Adj u v → G.degree u = 2 ∨ G.degree v = 2)
    (hno4 : ¬ ∃ u x₁ x₂ x₃ x₄ w : V, ([u, x₁, x₂, x₃, x₄, w] : List V).Nodup ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧ G.degree x₄ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ w)
    (hnoC4 : ¬ ∃ u x₁ x₂ x₃ : V, ([u, x₁, x₂, x₃] : List V).Nodup ∧ 3 ≤ G.degree u ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ u)
    (hnotK2d : ¬ ∃ u v : V, u ≠ v ∧
      (∀ w : V, w = u ∨ w = v ∨ (G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w))) :
    Good G := by
  intro y hy
  let V₂ := {v : V | G.degree v = 2}
  let H₂ : SimpleGraph V₂ := G.induce V₂
  let S_comp : H₂.ConnectedComponent → Finset V :=
    fun C => Finset.univ.filter (fun z => z ∈ Subtype.val '' C.supp)
  let sh : H₂.ConnectedComponent → ThreadShape V :=
    fun C => (classify_deg2_component G hconn hmin h3 hno4 hnoC4 C).choose
  have hsh : ∀ C, (sh C).isValid G (Subtype.val '' C.supp) :=
    fun C => (classify_deg2_component G hconn hmin h3 hno4 hnoC4 C).choose_spec
  have hS_comp_mem : ∀ C z, z ∈ S_comp C ↔ z ∈ Subtype.val '' C.supp := by
    intro C z; simp [S_comp]
  have hS_comp_deg2 : ∀ C, ∀ z ∈ S_comp C, G.degree z = 2 := by
    intro C z hz
    rw [hS_comp_mem] at hz
    rcases hz with ⟨w, _, rfl⟩; exact w.2
  have hS_comp_mk : ∀ C z (hz2 : G.degree z = 2),
      z ∈ S_comp C ↔ H₂.connectedComponentMk ⟨z, hz2⟩ = C := by
    intro C z hz2
    rw [hS_comp_mem]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hweq : w = ⟨z, hz2⟩ := Subtype.ext hwz
      rw [hweq] at hw
      exact (C.mem_supp_iff ⟨z, hz2⟩).mp hw
    · intro heq
      exact ⟨⟨z, hz2⟩, (C.mem_supp_iff ⟨z, hz2⟩).mpr heq, rfl⟩
  let A_lobe : Finset V := Finset.univ.filter (IsLobe G)
  let A_main : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v ∧ ¬ IsLobe G v)
  let lobeBase : V → V := fun u => if h : IsLobe G u then h.2.choose else u
  have hlobe_spec : ∀ u ∈ A_lobe,
      3 ≤ G.degree u ∧ 3 ≤ G.degree (lobeBase u) ∧ lobeBase u ≠ u ∧
      (∀ x : V, G.Adj u x → G.degree x = 2 ∧ G.Adj x (lobeBase u)) ∧ lobeBase u ∈ A_main := by
    intro u hu
    have hlu : IsLobe G u := (Finset.mem_filter.mp hu).2
    have hlube : lobeBase u = hlu.2.choose := dif_pos hlu
    obtain ⟨hv_deg, hv_ne, hv_adj⟩ := hlu.2.choose_spec
    rw [← hlube] at hv_deg hv_ne hv_adj
    refine ⟨hlu.1, hv_deg, hv_ne, hv_adj, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_deg, ?_⟩
    exact isLobe_base_not_lobe G hconn hnotK2d hlu.1 hv_deg hv_ne hv_adj
  let L : V → Finset V := fun u => insert u (G.neighborFinset u)
  have hL_disj : ∀ u₁ ∈ A_lobe, ∀ u₂ ∈ A_lobe, u₁ ≠ u₂ → Disjoint (L u₁) (L u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨h1deg, _, hv1ne, h1adj, hv1main⟩ := hlobe_spec u₁ hu₁
    obtain ⟨h2deg, _, hv2ne, h2adj, hv2main⟩ := hlobe_spec u₂ hu₂
    simp only [L, Finset.mem_insert, G.mem_neighborFinset] at hz₁ hz₂
    rcases hz₁ with rfl | h1z <;> rcases hz₂ with rfl | h2z
    · exact hne rfl
    · have := (h2adj z h2z).1; omega
    · have := (h1adj z h1z).1; omega
    · obtain ⟨hz_deg, hzv1⟩ := h1adj z h1z
      obtain ⟨_, hzv2⟩ := h2adj z h2z
      have hnb := deg2_pair_neighbors G hz_deg hv1ne.symm h1z.symm hzv1
      rcases (hnb u₂).mp h2z.symm with rfl | heq
      · exact hne rfl
      · have hnot : IsLobe G (lobeBase u₁) := heq ▸ (Finset.mem_filter.mp hu₂).2
        exact (Finset.mem_filter.mp hv1main).2.2 hnot
  have hL_disj_main : ∀ u ∈ A_lobe, Disjoint (L u) A_main := by
    intro u hu
    rw [Finset.disjoint_left]
    intro z hzL hzM
    obtain ⟨_, _, _, hadj, _⟩ := hlobe_spec u hu
    have huLobe : IsLobe G u := (Finset.mem_filter.mp hu).2
    have hzM' := (Finset.mem_filter.mp hzM).2
    simp only [L, Finset.mem_insert, G.mem_neighborFinset] at hzL
    rcases hzL with rfl | huz
    · exact hzM'.2 huLobe
    · have := (hadj z huz).1; omega
  let isLobeComp : H₂.ConnectedComponent → Prop :=
    fun C => ∃ u ∈ A_lobe, ∃ x ∈ S_comp C, G.Adj u x
  let CompMain : Finset H₂.ConnectedComponent := Finset.univ.filter (fun C => ¬ isLobeComp C)
  have hisLobeComp_eq : ∀ C u x₀, u ∈ A_lobe → x₀ ∈ S_comp C → G.Adj u x₀ →
      ∀ z ∈ S_comp C, z = x₀ := by
    intro C u x₀ hu hx₀ hux₀ z hz
    obtain ⟨_, hv_deg, hv_ne, hadj, _⟩ := hlobe_spec u hu
    have hu_deg : 3 ≤ G.degree u := (hlobe_spec u hu).1
    obtain ⟨hx₀_deg, hx₀_base⟩ := hadj x₀ hux₀
    have hz_deg : G.degree z = 2 := hS_comp_deg2 C z hz
    have hreach : H₂.Reachable ⟨x₀, hx₀_deg⟩ ⟨z, hz_deg⟩ := by
      apply SimpleGraph.ConnectedComponent.eq.mp
      exact ((hS_comp_mk C x₀ hx₀_deg).mp hx₀).trans ((hS_comp_mk C z hz_deg).mp hz).symm
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | @cons _ w _ hxw _ =>
      have hnb := deg2_pair_neighbors G hx₀_deg hv_ne.symm hux₀.symm hx₀_base
      have hwd : G.degree w.1 = 2 := w.2
      rcases (hnb w.1).mp hxw with heq | heq
      · rw [heq] at hwd; omega
      · rw [heq] at hwd; omega
  have hS_disj : ∀ C₁ C₂, C₁ ≠ C₂ → Disjoint (S_comp C₁) (S_comp C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hz_deg := hS_comp_deg2 C₁ z hz₁
    exact hne (((hS_comp_mk C₁ z hz_deg).mp hz₁).symm.trans ((hS_comp_mk C₂ z hz_deg).mp hz₂))
  have hS_disj_main : ∀ C, Disjoint (S_comp C) A_main := by
    intro C
    rw [Finset.disjoint_left]
    intro z hzS hzM
    have := hS_comp_deg2 C z hzS
    have := (Finset.mem_filter.mp hzM).2.1
    omega
  have hS_disj_L : ∀ C ∈ CompMain, ∀ u ∈ A_lobe, Disjoint (S_comp C) (L u) := by
    intro C hC u hu
    rw [Finset.disjoint_left]
    intro z hzS hzL
    have hz_deg := hS_comp_deg2 C z hzS
    simp only [L, Finset.mem_insert, G.mem_neighborFinset] at hzL
    rcases hzL with hzu | huz
    · have := (hlobe_spec u hu).1; rw [hzu] at hz_deg; omega
    · exact (Finset.mem_filter.mp hC).2 ⟨u, hu, z, hzS, huz⟩
  have hcompMain_deg3_mem : ∀ C ∈ CompMain, ∀ z ∈ S_comp C, ∀ a, 3 ≤ G.degree a → G.Adj a z →
      a ∈ A_main := by
    intro C hC z hzS a ha3 haz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3, ?_⟩
    intro halobe
    exact (Finset.mem_filter.mp hC).2 ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halobe⟩, z, hzS, haz⟩
  have hpart_sum : ∑ v : V, y v =
      (∑ v ∈ A_main, y v) + (∑ u ∈ A_lobe, ∑ w ∈ L u, y w) +
      (∑ C ∈ CompMain, ∑ w ∈ S_comp C, y w) := by
    let P_L : Finset V := A_lobe.biUnion L
    let P_C : Finset V := CompMain.biUnion S_comp
    have hcov : Finset.univ = A_main ∪ P_L ∪ P_C := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      by_cases hv3 : 3 ≤ G.degree v
      · by_cases hvl : IsLobe G v
        · left; right
          exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩,
            Finset.mem_insert_self _ _⟩
        · left; left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3, hvl⟩
      · have hv2 : G.degree v = 2 := by have := hmin v; omega
        let C := H₂.connectedComponentMk ⟨v, hv2⟩
        have hvC : v ∈ S_comp C := (hS_comp_mk C v hv2).mpr rfl
        by_cases hC : isLobeComp C
        · rcases hC with ⟨u, hu, x₀, hx₀, hux₀⟩
          have hvx₀ := hisLobeComp_eq C u x₀ hu hx₀ hux₀ v hvC
          subst hvx₀
          left; right
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem ((G.mem_neighborFinset u v).mpr hux₀)⟩
        · right
          exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩, hvC⟩
    have hd1 : Disjoint A_main P_L := by
      rw [Finset.disjoint_left]
      intro z hzM hzL
      rcases Finset.mem_biUnion.mp hzL with ⟨u, hu, hzu⟩
      exact (Finset.disjoint_left.mp (hL_disj_main u hu)) hzu hzM
    have hd2 : Disjoint (A_main ∪ P_L) P_C := by
      rw [Finset.disjoint_left]
      intro z hz12 hzC
      rcases Finset.mem_biUnion.mp hzC with ⟨C, hC, hzS⟩
      rcases Finset.mem_union.mp hz12 with hzM | hzL
      · exact (Finset.disjoint_left.mp (hS_disj_main C)) hzS hzM
      · rcases Finset.mem_biUnion.mp hzL with ⟨u, hu, hzu⟩
        exact (Finset.disjoint_left.mp (hS_disj_L C hC u hu)) hzS hzu
    have hsum_L : ∑ w ∈ P_L, y w = ∑ u ∈ A_lobe, ∑ w ∈ L u, y w :=
      Finset.sum_biUnion fun u₁ hu₁ u₂ hu₂ hne => hL_disj u₁ hu₁ u₂ hu₂ hne
    have hsum_C : ∑ w ∈ P_C, y w = ∑ C ∈ CompMain, ∑ w ∈ S_comp C, y w :=
      Finset.sum_biUnion fun C₁ _ C₂ _ hne => hS_disj C₁ C₂ hne
    calc ∑ v : V, y v
        = ∑ v ∈ A_main ∪ P_L ∪ P_C, y v := by rw [← hcov]
      _ = ∑ v ∈ A_main ∪ P_L, y v + ∑ v ∈ P_C, y v := Finset.sum_union hd2
      _ = (∑ v ∈ A_main, y v + ∑ v ∈ P_L, y v) + ∑ v ∈ P_C, y v := by rw [Finset.sum_union hd1]
      _ = _ := by rw [hsum_L, hsum_C]
  let ι := V ⊕ H₂.ConnectedComponent
  let p : ι → ℝ := fun
    | Sum.inl _ => (3 / 7 : ℝ)
    | Sum.inr _ => (1 / 2 : ℝ)
  have hp_range : ∀ i : ι, 0 ≤ p i ∧ p i ≤ 1 := by
    rintro (v | C) <;> dsimp [p] <;> norm_num
  let Ω := ι → Bool
  let μ : Ω → ℝ := boolProdMeasure p
  have hμ0 : ∀ ω, 0 ≤ μ ω := boolProdMeasure_nonneg p hp_range
  have hμ1 : ∑ ω : Ω, μ ω = 1 := sum_boolProdMeasure' p
  let xstar_choice : ∀ u : V, u ∈ A_lobe →
      {x : V // x ∈ G.neighborFinset u ∧ ((G.neighborFinset u).card : ℝ) * y x ≤ ∑ z ∈ G.neighborFinset u, y z} := by
    intro u hu
    have hne : (G.neighborFinset u).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
      have := (hlobe_spec u hu).1; omega
    have hex := min_mem_le_avg (G.neighborFinset u) hne y
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
  let xstar : V → V := fun u => if hu : u ∈ A_lobe then (xstar_choice u hu).1 else u
  have hxstar_spec : ∀ u ∈ A_lobe,
      xstar u ∈ G.neighborFinset u ∧ ((G.neighborFinset u).card : ℝ) * y (xstar u) ≤ ∑ z ∈ G.neighborFinset u, y z := by
    intro u hu
    simp only [xstar, dif_pos hu]
    exact (xstar_choice u hu).2
  let D_main : Ω → Finset V := fun ω => A_main.filter (fun v => ω (Sum.inl v) = true)
  let D_lobe : V → Ω → Finset V := fun u ω =>
    if ω (Sum.inl (lobeBase u)) = true then {xstar u}
    else if y u + y (xstar u) ≤ ∑ x ∈ G.neighborFinset u, y x
         then {u, xstar u} else G.neighborFinset u
  let D_comp : H₂.ConnectedComponent → Ω → Finset V := fun C ω =>
    D_comp_of_shape y (fun v => ω (Sum.inl v)) (ω (Sum.inr C)) (sh C)
  let D_base : Ω → Finset V := fun ω =>
    D_main ω ∪ (A_lobe.biUnion fun u => D_lobe u ω) ∪ (CompMain.biUnion fun C => D_comp C ω)
  let isT1 : ThreadShape V → Bool
    | .t1 _ _ _ => true
    | _ => false
  let isT23 : ThreadShape V → Bool
    | .t2 _ _ _ _ | .t3 _ _ _ _ _ => true
    | _ => false
  let isThread : ThreadShape V → Bool
    | .t1 _ _ _ | .t2 _ _ _ _ | .t3 _ _ _ _ _ => true
    | _ => false
  let A_rescue : Finset V := A_main.filter (fun u =>
    (∀ w ∈ A_lobe, lobeBase w ≠ u) ∧
    (∀ C ∈ CompMain, ∀ x ∈ S_comp C, G.Adj u x → isThread (sh C) = true))
  let N1 : V → Finset V := fun u =>
    (G.neighborFinset u).filter (fun z => ∃ hz : G.degree z = 2,
      isT1 (sh (H₂.connectedComponentMk ⟨z, hz⟩)) = true)
  let N23 : V → Finset V := fun u =>
    (G.neighborFinset u).filter (fun z => ∃ hz : G.degree z = 2,
      isT23 (sh (H₂.connectedComponentMk ⟨z, hz⟩)) = true)
  let R : V → Finset V := fun u =>
    if 2 ≤ (N23 u).card then G.neighborFinset u else N1 u
  have hR_sub : ∀ u, R u ⊆ G.neighborFinset u := by
    intro u; dsimp [R]; split_ifs
    · exact Finset.Subset.rfl
    · exact Finset.filter_subset _ _
  have hrescue_deg2 : ∀ u ∈ A_rescue, ∀ z ∈ G.neighborFinset u,
      ∃ hz : G.degree z = 2, H₂.connectedComponentMk ⟨z, hz⟩ ∈ CompMain ∧
        isThread (sh (H₂.connectedComponentMk ⟨z, hz⟩)) = true := by
    intro u hu z hz
    have huM : u ∈ A_main := (Finset.mem_filter.mp hu).1
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp huM).2.1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
    have hz2 : G.degree z = 2 := by
      rcases hindep u z huz with h | h
      · omega
      · exact h
    let C := H₂.connectedComponentMk ⟨z, hz2⟩
    have hzS : z ∈ S_comp C := (hS_comp_mk C z hz2).mpr rfl
    have hCmain : C ∈ CompMain := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨w, hw, x₀, hx₀, hwx₀⟩
      have hzx₀ := hisLobeComp_eq C w x₀ hw hx₀ hwx₀ z hzS
      subst hzx₀
      have hnb := deg2_pair_neighbors G hz2 (hlobe_spec w hw).2.2.1.symm hwx₀.symm
        ((hlobe_spec w hw).2.2.2.1 z hwx₀).2
      rcases (hnb u).mp huz.symm with rfl | rfl
      · exact (Finset.mem_filter.mp huM).2.2 (Finset.mem_filter.mp hw).2
      · exact (Finset.mem_filter.mp hu).2.1 w hw rfl
    exact ⟨hz2, hCmain, (Finset.mem_filter.mp hu).2.2 C hCmain z hzS huz⟩
  have hN_part : ∀ u ∈ A_rescue, (N1 u).card + (N23 u).card = G.degree u ∧ Disjoint (N1 u) (N23 u) := by
    intro u hu
    have hunion : N1 u ∪ N23 u = G.neighborFinset u := by
      ext z
      simp only [Finset.mem_union, N1, N23, Finset.mem_filter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        obtain ⟨hz2, _, hth⟩ := hrescue_deg2 u hu z hz
        cases hsh_eq : sh (H₂.connectedComponentMk ⟨z, hz2⟩) <;>
          simp [isThread, hsh_eq] at hth
        · left; exact ⟨hz, hz2, by simp [isT1, hsh_eq]⟩
        · right; exact ⟨hz, hz2, by simp [isT23, hsh_eq]⟩
        · right; exact ⟨hz, hz2, by simp [isT23, hsh_eq]⟩
    have hdisj : Disjoint (N1 u) (N23 u) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨_, hz2_a, ht1⟩ := Finset.mem_filter.mp hz1
      obtain ⟨_, hz2_b, ht23⟩ := Finset.mem_filter.mp hz2
      cases hsh_eq : sh (H₂.connectedComponentMk ⟨z, hz2_a⟩) <;> simp [isT1, isT23, hsh_eq] at ht1 ht23
    rw [← G.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj]
    exact ⟨rfl, hdisj⟩
  have hR_card : ∀ u ∈ A_rescue,
      (2 ≤ (N23 u).card → 3 ≤ (R u).card) ∧
      ((N23 u).card = 1 → 2 ≤ (R u).card) ∧
      ((N23 u).card = 0 → 3 ≤ (R u).card) := by
    intro u hu
    have huM : u ∈ A_main := (Finset.mem_filter.mp hu).1
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp huM).2.1
    have hsum := (hN_part u hu).1
    refine ⟨?_, ?_, ?_⟩
    · intro h2; dsimp [R]; rw [if_pos h2, G.card_neighborFinset_eq_degree]; exact hu3
    · intro h1; dsimp [R]; rw [if_neg (by omega)]; omega
    · intro h0; dsimp [R]; rw [if_neg (by omega)]; omega
  have hR_ne : ∀ u ∈ A_rescue, (R u).Nonempty := by
    intro u hu
    rw [← Finset.card_pos]
    rcases Nat.lt_trichotomy (N23 u).card 1 with h0 | h1 | h2
    · have h0' : (N23 u).card = 0 := by omega
      have := (hR_card u hu).2.2 h0'; omega
    · have := (hR_card u hu).2.1 h1; omega
    · have := (hR_card u hu).1 (by omega); omega
  let r_choice : ∀ u : V, u ∈ A_rescue →
      {z : V // z ∈ R u ∧ ((R u).card : ℝ) * y z ≤ ∑ w ∈ R u, y w} := by
    intro u hu
    have hex := min_mem_le_avg (R u) (hR_ne u hu) y
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
  let r : V → V := fun u => if hu : u ∈ A_rescue then (r_choice u hu).1 else u
  have hr_spec : ∀ u ∈ A_rescue,
      r u ∈ R u ∧ ((R u).card : ℝ) * y (r u) ≤ ∑ w ∈ R u, y w := by
    intro u hu; simp only [r, dif_pos hu]; exact (r_choice u hu).2
  let Undom : V → Ω → Prop := fun u ω => ¬ (u ∈ D_base ω ∨ ∃ z ∈ D_base ω, G.Adj z u)
  let D_rescue : Ω → Finset V := fun ω =>
    A_rescue.biUnion (fun u => if Undom u ω then {r u} else ∅)
  let D : Ω → Finset V := fun ω => D_base ω ∪ D_rescue ω
  have hDdom : ∀ ω : Ω, 0 < μ ω → IsDominating G (D ω) := by
    intro ω _ v
    have mem_base_main : ∀ {w}, w ∈ D_main ω → w ∈ D_base ω := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ h)
    have mem_base_lobe : ∀ {u w}, u ∈ A_lobe → w ∈ D_lobe u ω → w ∈ D_base ω := fun hu hw =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hu, hw⟩))
    have mem_base_comp : ∀ {C w}, C ∈ CompMain → w ∈ D_comp C ω → w ∈ D_base ω := fun hC hw =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hC, hw⟩)
    have mem_D_base : ∀ {w}, w ∈ D_base ω → w ∈ D ω := fun h => Finset.mem_union_left _ h
    have mem_D_rescue : ∀ {w}, w ∈ D_rescue ω → w ∈ D ω := fun h => Finset.mem_union_right _ h
    by_cases hv3 : 3 ≤ G.degree v
    · by_cases hvl : IsLobe G v
      · have hv_lobe : v ∈ A_lobe := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩
        by_cases hbase : ω (Sum.inl (lobeBase v)) = true
        · right; refine ⟨xstar v, mem_D_base (mem_base_lobe hv_lobe ?_), ?_⟩
          · simp [D_lobe, hbase]
          · exact ((G.mem_neighborFinset v (xstar v)).mp (hxstar_spec v hv_lobe).1).symm
        · have hne_b : ω (Sum.inl (lobeBase v)) = false := Bool.eq_false_iff.mpr hbase
          by_cases hcond : y v + y (xstar v) ≤ ∑ x ∈ G.neighborFinset v, y x
          · left; exact mem_D_base (mem_base_lobe hv_lobe (by simp [D_lobe, hne_b, hcond]))
          · right; refine ⟨xstar v, mem_D_base (mem_base_lobe hv_lobe ?_), ?_⟩
            · simp [D_lobe, hne_b, hcond, (hxstar_spec v hv_lobe).1]
            · exact ((G.mem_neighborFinset v (xstar v)).mp (hxstar_spec v hv_lobe).1).symm
      · have hv_main : v ∈ A_main := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3, hvl⟩
        by_cases hv_dom : v ∈ D_base ω ∨ ∃ z ∈ D_base ω, G.Adj z v
        · rcases hv_dom with h | ⟨z, hz, hadj⟩
          · left; exact mem_D_base h
          · right; exact ⟨z, mem_D_base hz, hadj⟩
        · have hvf : ω (Sum.inl v) = false := by
            by_contra hnt
            have hvt : ω (Sum.inl v) = true := Bool.eq_true_of_not_eq_false hnt
            exact hv_dom (Or.inl (mem_base_main (Finset.mem_filter.mpr ⟨hv_main, hvt⟩)))
          have hv_not_lobe : ∀ w ∈ A_lobe, lobeBase w ≠ v := by
            intro w hw hwb
            apply hv_dom; right
            have hne_b : ω (Sum.inl (lobeBase w)) = false := by rw [hwb]; exact hvf
            have hx_mem : xstar w ∈ G.neighborFinset w := (hxstar_spec w hw).1
            have hx_adj : G.Adj (xstar w) v := by
              rw [← hwb]
              exact ((hlobe_spec w hw).2.2.2.1 (xstar w) ((G.mem_neighborFinset w (xstar w)).mp hx_mem)).2
            by_cases hcond : y w + y (xstar w) ≤ ∑ x ∈ G.neighborFinset w, y x
            · exact ⟨xstar w, mem_base_lobe hw (by simp [D_lobe, hne_b, hcond]), hx_adj⟩
            · exact ⟨xstar w, mem_base_lobe hw (by simp [D_lobe, hne_b, hcond, hx_mem]), hx_adj⟩
          have hv_thread : ∀ C ∈ CompMain, ∀ x ∈ S_comp C, G.Adj v x → isThread (sh C) = true := by
            intro C hC x hx hvx
            have hval := hsh C
            have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) hval
              ((hS_comp_mem C x).mp hx) hv3 hvx
            cases hsh_eq : sh C with
            | c3 a x₁ x₂ =>
              exfalso; apply hv_dom; right
              obtain ⟨rfl, _⟩ := hadj3.1 a x₁ x₂ hsh_eq
              obtain ⟨w, hw, hwu⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
                (sh C) (Subtype.val '' C.supp) hval).2.1 v x₁ x₂ hsh_eq hvf
              exact ⟨w, mem_base_comp hC hw, hwu⟩
            | c5 a x₁ x₂ x₃ x₄ =>
              exfalso; apply hv_dom; right
              obtain ⟨rfl, _⟩ := hadj3.2.1 a x₁ x₂ x₃ x₄ hsh_eq
              obtain ⟨w, hw, hwu⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
                (sh C) (Subtype.val '' C.supp) hval).2.2.1 v x₁ x₂ x₃ x₄ hsh_eq hvf
              exact ⟨w, mem_base_comp hC hw, hwu⟩
            | t1 _ _ _ => rfl
            | t2 _ _ _ _ => rfl
            | t3 _ _ _ _ _ => rfl
          have hv_res : v ∈ A_rescue := Finset.mem_filter.mpr ⟨hv_main, hv_not_lobe, hv_thread⟩
          right
          refine ⟨r v, mem_D_rescue (Finset.mem_biUnion.mpr ⟨v, hv_res, ?_⟩), ?_⟩
          · simp only [Undom, if_pos hv_dom, Finset.mem_singleton]
          · exact ((G.mem_neighborFinset v (r v)).mp (hR_sub v (hr_spec v hv_res).1)).symm
    · have hv2 : G.degree v = 2 := by have := hmin v; omega
      let C := H₂.connectedComponentMk ⟨v, hv2⟩
      have hvC : v ∈ S_comp C := (hS_comp_mk C v hv2).mpr rfl
      by_cases hC : isLobeComp C
      · rcases hC with ⟨u, hu, x₀, hx₀, hux₀⟩
        have hvx₀ := hisLobeComp_eq C u x₀ hu hx₀ hux₀ v hvC
        subst hvx₀
        by_cases hbase : ω (Sum.inl (lobeBase u)) = true
        · right; refine ⟨lobeBase u, mem_D_base (mem_base_main ?_), ?_⟩
          · exact Finset.mem_filter.mpr ⟨(hlobe_spec u hu).2.2.2.2, hbase⟩
          · exact ((hlobe_spec u hu).2.2.2.1 v hux₀).2.symm
        · have hne_b : ω (Sum.inl (lobeBase u)) = false := Bool.eq_false_iff.mpr hbase
          by_cases hcond : y u + y (xstar u) ≤ ∑ x ∈ G.neighborFinset u, y x
          · right; refine ⟨u, mem_D_base (mem_base_lobe hu ?_), hux₀⟩
            simp [D_lobe, hne_b, hcond]
          · left; exact mem_D_base (mem_base_lobe hu
              (by simp [D_lobe, hne_b, hcond, (G.mem_neighborFinset u v).mpr hux₀]))
      · have hCmain : C ∈ CompMain := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
        have hval := hsh C
        have hdom_C := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) hval).1 v ((hS_comp_mem C v).mp hvC)
        rcases hdom_C with ⟨u, hu3, hu_true, huv⟩ | hdom_loc
        · right; refine ⟨u, mem_D_base (mem_base_main ?_), huv⟩
          exact Finset.mem_filter.mpr ⟨hcompMain_deg3_mem C hCmain v hvC u hu3 huv, hu_true⟩
        · rcases hdom_loc with hvD | ⟨w, hwD, hwv⟩
          · left; exact mem_D_base (mem_base_comp hCmain hvD)
          · right; exact ⟨w, mem_D_base (mem_base_comp hCmain hwD), hwv⟩
  -- Expected weight of D_main, D_lobe, D_comp
  have hexp_main : ∑ ω : Ω, μ ω * ∑ v ∈ D_main ω, y v = (3 / 7 : ℝ) * ∑ v ∈ A_main, y v := by
    have hterm : ∀ ω : Ω, μ ω * ∑ v ∈ D_main ω, y v =
        ∑ v ∈ A_main, (if ω (Sum.inl v) = true then μ ω * y v else 0) := by
      intro ω
      rw [Finset.mul_sum]
      dsimp [D_main]
      rw [Finset.sum_filter]
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm2 : ∀ ω : Ω, (if ω (Sum.inl v) = true then μ ω * y v else 0) =
        (if ω (Sum.inl v) = true then μ ω else 0) * y v := by
      intro ω; split_ifs <;> ring
    simp_rw [hterm2, ← Finset.sum_mul]
    dsimp [μ]
    rw [prob_eq₁' p (Sum.inl v) true]
    simp [p]
  have hexp_lobe : ∀ u ∈ A_lobe,
      ∑ ω : Ω, μ ω * ∑ z ∈ D_lobe u ω, y z ≤ (3 / 7 : ℝ) * ∑ z ∈ L u, y z := by
    intro u hu
    obtain ⟨hu3, _, _, hadj, _⟩ := hlobe_spec u hu
    obtain ⟨hx_mem, hx_avg⟩ := hxstar_spec u hu
    have hcard3 : (3 : ℝ) ≤ ((G.neighborFinset u).card : ℝ) := by
      rw [G.card_neighborFinset_eq_degree]; exact_mod_cast hu3
    have hyx : y (xstar u) ≤ (1 / 3 : ℝ) * ∑ z ∈ G.neighborFinset u, y z := by
      have h0 : 0 ≤ y (xstar u) := hy _
      nlinarith
    have hu_nmem : u ∉ G.neighborFinset u := by
      rw [G.mem_neighborFinset]; exact G.loopless.irrefl u
    have hsumL : ∑ z ∈ L u, y z = y u + ∑ z ∈ G.neighborFinset u, y z := by
      dsimp [L]; exact Finset.sum_insert hu_nmem
    have hne_ux : u ≠ xstar u := fun e => by
      rw [← e] at hx_mem; exact hu_nmem hx_mem
    let T : Finset V :=
      if y u + y (xstar u) ≤ ∑ x ∈ G.neighborFinset u, y x then {u, xstar u} else G.neighborFinset u
    have hT_le : ∑ z ∈ T, y z ≤
        (3 / 4 : ℝ) * (y u + y (xstar u)) + (1 / 4 : ℝ) * ∑ z ∈ G.neighborFinset u, y z := by
      have harg := argmin2_le y ({u, xstar u} : Finset V) (G.neighborFinset u)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      rw [Finset.sum_pair hne_ux] at harg
      exact harg
    have hcongr : ∀ ω : Ω, μ ω * ∑ z ∈ D_lobe u ω, y z =
        μ ω * (fun b => if b then y (xstar u) else ∑ z ∈ T, y z) (ω (Sum.inl (lobeBase u))) := by
      intro ω
      cases h : ω (Sum.inl (lobeBase u)) <;> simp [D_lobe, T, h]
    rw [Finset.sum_congr rfl (fun ω _ => hcongr ω),
      sum_bool_cases₁ p (Sum.inl (lobeBase u)) (fun b => if b then y (xstar u) else ∑ z ∈ T, y z)]
    dsimp [p]
    rw [hsumL]
    linarith
  have hexp_comp : ∀ C ∈ CompMain,
      ∑ ω : Ω, μ ω * ∑ z ∈ D_comp C ω, y z + shapeSlack y (sh C) ≤
        (3 / 7 : ℝ) * ∑ z ∈ S_comp C, y z := by
    intro C _
    have hval := hsh C
    have hp_inl : ∀ v : V, p (Sum.inl v) = (3 / 7 : ℝ) := fun _ => rfl
    have hp_inr : ∀ c : H₂.ConnectedComponent, p (Sum.inr c) = (1 / 2 : ℝ) := fun _ => rfl
    cases hsh_eq : sh C with
    | c3 u x₁ x₂ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _, _, _, _, _, _, hS⟩
      have hx12 : x₁ ≠ x₂ := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.2.1
      have hSfin : S_comp C = {x₁, x₂} := by
        ext z; simp [hS_comp_mem, hS]
      rw [hSfin, Finset.sum_pair hx12]
      dsimp [D_comp, shapeSlack]; rw [hsh_eq, add_zero]
      exact D_comp_of_shape_exp_c3 p hp_inl y hy C u x₁ x₂ hx12
    | c5 u x₁ x₂ x₃ x₄ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _, _, _, _, _, _, _, _, _, _, hS⟩
      have hne : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      have hSfin : S_comp C = {x₁, x₂, x₃, x₄} := by
        ext z; simp [hS_comp_mem, hS]
      rw [hSfin, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
        Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2]
      dsimp [D_comp, shapeSlack]; rw [hsh_eq, add_zero]
      have hbound := D_comp_of_shape_exp_c5 p hp_inl y hy C u x₁ x₂ x₃ x₄ hnd
      linarith
    | t1 u v x =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _, _, _, _, _, hS⟩
      have huv : u ≠ v := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      have hSfin : S_comp C = {x} := by
        ext z; simp [hS_comp_mem, hS]
      rw [hSfin, Finset.sum_singleton]
      dsimp [D_comp, shapeSlack]; rw [hsh_eq]
      exact le_of_eq (D_comp_of_shape_exp_t1 p hp_inl y C u v x huv)
    | t2 u v x₁ x₂ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _, _, _, _, _, _, _, hS⟩
      have hne : u ≠ v ∧ x₁ ≠ x₂ := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      have hSfin : S_comp C = {x₁, x₂} := by
        ext z; simp [hS_comp_mem, hS]
      rw [hSfin, Finset.sum_pair hne.2]
      dsimp [D_comp, shapeSlack]; rw [hsh_eq]
      exact le_of_eq (D_comp_of_shape_exp_t2 p hp_inl hp_inr y C u v x₁ x₂ hne.1)
    | t3 u v x₁ x₂ x₃ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _, _, _, _, _, _, _, _, _, hS⟩
      have hne : u ≠ v ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      have hSfin : S_comp C = {x₁, x₂, x₃} := by
        ext z; simp [hS_comp_mem, hS]
      rw [hSfin, Finset.sum_insert (by simp [hne.2.1, hne.2.2.1]), Finset.sum_pair hne.2.2.2]
      dsimp [D_comp, shapeSlack]; rw [hsh_eq]
      have hbound := D_comp_of_shape_exp_t3 p hp_inl hp_inr y hy C u v x₁ x₂ x₃ hne.1 hne.2.2.1
      linarith
  -- Rescue bounds
  let P_fail : V → ℝ := fun u => ∑ ω : Ω, if Undom u ω then μ ω else 0
  have hP_fail_nonneg : ∀ u, 0 ≤ P_fail u := fun u =>
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ0 ω; exact le_rfl]
  have hexp_rescue : ∑ ω : Ω, μ ω * ∑ z ∈ D_rescue ω, y z ≤ ∑ u ∈ A_rescue, P_fail u * y (r u) := by
    have hstep : ∀ ω : Ω, ∑ z ∈ D_rescue ω, y z ≤
        ∑ u ∈ A_rescue, (if Undom u ω then y (r u) else 0) := by
      intro ω
      have hle := sum_biUnion_le A_rescue (fun u => if Undom u ω then ({r u} : Finset V) else ∅) y hy
      refine hle.trans_eq ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    have hsum1 : ∑ ω : Ω, μ ω * ∑ z ∈ D_rescue ω, y z ≤
        ∑ ω : Ω, μ ω * ∑ u ∈ A_rescue, (if Undom u ω then y (r u) else 0) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hstep ω) (hμ0 ω)
    refine hsum1.trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    convert exp_ite_const p (Undom u) (y (r u))
  have hUndom_inl : ∀ u ∈ A_rescue, ∀ ω, Undom u ω → ω (Sum.inl u) = false := by
    intro u hu ω hU
    by_contra hnt
    have ht : ω (Sum.inl u) = true := Bool.eq_true_of_not_eq_false hnt
    apply hU; left
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, ht⟩))
  have ht1_fail : ∀ u ∈ A_rescue, ∀ z ∈ N1 u,
      ∃ v : V, 3 ≤ G.degree v ∧ v ≠ u ∧ G.Adj z v ∧ (∀ ω, Undom u ω → ω (Sum.inl v) = true) := by
    intro u hu z hz
    obtain ⟨hz_nbr, hz2, ht1⟩ := Finset.mem_filter.mp hz
    let C := H₂.connectedComponentMk ⟨z, hz2⟩
    change isT1 (sh C) = true at ht1
    have hzS : z ∈ S_comp C := (hS_comp_mk C z hz2).mpr rfl
    have hCmain : C ∈ CompMain := (hrescue_deg2 u hu z hz_nbr).2.1
    have huM : u ∈ A_main := (Finset.mem_filter.mp hu).1
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp huM).2.1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
    have hval := hsh C
    have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) hval
      ((hS_comp_mem C z).mp hzS) hu3 huz
    cases hsh_eq : sh C with
    | t1 a b x =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, ha3, hb3, _, hax, hxb, hS⟩
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      obtain ⟨hzx, hua | hub⟩ := hadj3.2.2.1 a b x hsh_eq
      · refine ⟨b, hb3, hua ▸ hab.symm, hzx ▸ hxb, fun ω hU => ?_⟩
        by_contra hnt
        have hbf : ω (Sum.inl b) = false := Bool.eq_false_iff.mpr hnt
        have huf : ω (Sum.inl a) = false := hua ▸ hUndom_inl u hu ω hU
        obtain ⟨w, hw, hwa⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.1 a b x hsh_eq huf hbf
        apply hU; right
        exact ⟨w, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), hua ▸ hwa⟩
      · refine ⟨a, ha3, hub ▸ hab, hzx ▸ hax.symm, fun ω hU => ?_⟩
        by_contra hnt
        have haf : ω (Sum.inl a) = false := Bool.eq_false_iff.mpr hnt
        have hbf : ω (Sum.inl b) = false := hub ▸ hUndom_inl u hu ω hU
        obtain ⟨w, hw, hwa⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.1 a b x hsh_eq haf hbf
        have hwx : w = x := by
          have hwS := D_comp_of_shape_subset G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
            (sh C) (Subtype.val '' C.supp) (hsh C) w hw
          rw [hS] at hwS; exact Set.mem_singleton_iff.mp hwS
        apply hU; right
        refine ⟨w, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), ?_⟩
        rw [hwx, hub]; exact hxb
    | c3 _ _ _ | c5 _ _ _ _ _ | t2 _ _ _ _ | t3 _ _ _ _ _ => simp [isT1, hsh_eq] at ht1
  have ht23_inj : ∀ u ∈ A_rescue, ∀ z₁ ∈ N23 u, ∀ z₂ ∈ N23 u, z₁ ≠ z₂ →
      ∀ (hz₁ : G.degree z₁ = 2) (hz₂ : G.degree z₂ = 2),
        H₂.connectedComponentMk ⟨z₁, hz₁⟩ ≠ H₂.connectedComponentMk ⟨z₂, hz₂⟩ := by
    intro u hu z₁ hz₁ z₂ hz₂ hne hz₁2 hz₂2 hCeq
    obtain ⟨hz₁_nbr, hz₁_2, ht23_1⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hz₂_nbr, _, _⟩ := Finset.mem_filter.mp hz₂
    let C := H₂.connectedComponentMk ⟨z₁, hz₁2⟩
    have hz₁S : z₁ ∈ S_comp C := (hS_comp_mk C z₁ hz₁2).mpr rfl
    have hz₂S : z₂ ∈ S_comp C := (hS_comp_mk C z₂ hz₂2).mpr hCeq.symm
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    have huz₁ : G.Adj u z₁ := (G.mem_neighborFinset u z₁).mp hz₁_nbr
    have huz₂ : G.Adj u z₂ := (G.mem_neighborFinset u z₂).mp hz₂_nbr
    have hval := hsh C
    have hadj₁ := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) hval ((hS_comp_mem C z₁).mp hz₁S) hu3 huz₁
    have hadj₂ := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) hval ((hS_comp_mem C z₂).mp hz₂S) hu3 huz₂
    have hCeq' : H₂.connectedComponentMk ⟨z₁, hz₁_2⟩ = C := by rfl
    rw [hCeq'] at ht23_1
    cases hsh_eq : sh C with
    | t2 a b x₁ x₂ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _⟩
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      rcases hadj₁.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨hua, hz1⟩ | ⟨hub, hz1⟩ <;>
        rcases hadj₂.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨hua2, hz2⟩ | ⟨hub2, hz2⟩
      · exact hne (hz1.trans hz2.symm)
      · exact hab (hua.symm.trans hub2)
      · exact hab (hua2.symm.trans hub)
      · exact hne (hz1.trans hz2.symm)
    | t3 a b x₁ x₂ x₃ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _⟩
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      rcases hadj₁.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨hua, hz1⟩ | ⟨hub, hz1⟩ <;>
        rcases hadj₂.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨hua2, hz2⟩ | ⟨hub2, hz2⟩
      · exact hne (hz1.trans hz2.symm)
      · exact hab (hua.symm.trans hub2)
      · exact hab (hua2.symm.trans hub)
      · exact hne (hz1.trans hz2.symm)
    | c3 _ _ _ | c5 _ _ _ _ _ | t1 _ _ _ => simp [isT23, hsh_eq] at ht23_1
  have ht23_fail : ∀ u ∈ A_rescue, ∀ z ∈ N23 u, ∀ (hz2 : G.degree z = 2),
      ∃ (v : V) (bC : Bool), v ≠ u ∧
        (∀ ω, Undom u ω → ω (Sum.inl v) = false ∧
          ω (Sum.inr (H₂.connectedComponentMk ⟨z, hz2⟩)) = bC) := by
    intro u hu z hz hz2
    obtain ⟨hz_nbr, hz2', ht23⟩ := Finset.mem_filter.mp hz
    let C := H₂.connectedComponentMk ⟨z, hz2⟩
    have hCeq' : H₂.connectedComponentMk ⟨z, hz2'⟩ = C := by rfl
    rw [hCeq'] at ht23
    have hzS : z ∈ S_comp C := (hS_comp_mk C z hz2).mpr rfl
    have hCmain : C ∈ CompMain := (hrescue_deg2 u hu z hz_nbr).2.1
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
    have hval := hsh C
    have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) hval ((hS_comp_mem C z).mp hzS) hu3 huz
    cases hsh_eq : sh C with
    | t2 a b x₁ x₂ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _⟩
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      rcases hadj3.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨hua, _⟩ | ⟨hub, _⟩
      · refine ⟨b, true, hua ▸ hab.symm, fun ω hU => ?_⟩
        by_contra hnot
        obtain ⟨w, hw, hwa⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.2.1 a b x₁ x₂ hsh_eq
          (hua ▸ hUndom_inl u hu ω hU) hnot
        exact hU (Or.inr ⟨w, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), hua ▸ hwa⟩)
      · refine ⟨a, false, hub ▸ hab, fun ω hU => ?_⟩
        by_contra hnot
        obtain ⟨w, hw, hwb⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.2.2.1 a b x₁ x₂ hsh_eq
          (hub ▸ hUndom_inl u hu ω hU) hnot
        exact hU (Or.inr ⟨w, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), hub ▸ hwb⟩)
    | t3 a b x₁ x₂ x₃ =>
      rw [hsh_eq] at hval
      rcases hval with ⟨hnd, _⟩
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        exact hnd.1.1
      rcases hadj3.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨hua, _⟩ | ⟨hub, _⟩
      · refine ⟨b, false, hua ▸ hab.symm, fun ω hU => ?_⟩
        by_contra hnot
        obtain ⟨w, hw, hwa⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.2.2.2.1 a b x₁ x₂ x₃ hsh_eq
          (hua ▸ hUndom_inl u hu ω hU) hnot
        exact hU (Or.inr ⟨w, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), hua ▸ hwa⟩)
      · refine ⟨a, false, hub ▸ hab, fun ω hU => ?_⟩
        by_contra hnot
        obtain ⟨w, hw, hwb⟩ := (D_comp_of_shape_dom G y (fun v => ω (Sum.inl v)) (ω (Sum.inr C))
          (sh C) (Subtype.val '' C.supp) (hsh C)).2.2.2.2.2.2.2 a b x₁ x₂ x₃ hsh_eq
          (hub ▸ hUndom_inl u hu ω hU) hnot
        exact hU (Or.inr ⟨w, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, hCmain, hw⟩), hub ▸ hwb⟩)
    | c3 _ _ _ | c5 _ _ _ _ _ | t1 _ _ _ => simp [isT23, hsh_eq] at ht23
  have hP_fail_rule1 : ∀ u ∈ A_rescue, 2 ≤ (N23 u).card → P_fail u ≤ (2 / 49 : ℝ) := by
    intro u hu h23
    by_cases h3_23 : 3 ≤ (N23 u).card
    · obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < (N23 u).card)
      have hcard1 : 2 ≤ ((N23 u).erase z₁).card := by rw [Finset.card_erase_of_mem hz₁]; omega
      obtain ⟨z₂, hz₂e⟩ := Finset.card_pos.mp (by omega : 0 < ((N23 u).erase z₁).card)
      have hz₂ := (Finset.mem_erase.mp hz₂e).2
      have hz₂₁ : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂e).1
      have hcard2 : 1 ≤ (((N23 u).erase z₁).erase z₂).card := by rw [Finset.card_erase_of_mem hz₂e]; omega
      obtain ⟨z₃, hz₃e⟩ := Finset.card_pos.mp (by omega : 0 < (((N23 u).erase z₁).erase z₂).card)
      have hz₃₂ : z₃ ≠ z₂ := (Finset.mem_erase.mp hz₃e).1
      have hz₃e1 := (Finset.mem_erase.mp hz₃e).2
      have hz₃₁ : z₃ ≠ z₁ := (Finset.mem_erase.mp hz₃e1).1
      have hz₃ := (Finset.mem_erase.mp hz₃e1).2
      have hz₁_2 : G.degree z₁ = 2 := (Finset.mem_filter.mp hz₁).2.choose
      have hz₂_2 : G.degree z₂ = 2 := (Finset.mem_filter.mp hz₂).2.choose
      have hz₃_2 : G.degree z₃ = 2 := (Finset.mem_filter.mp hz₃).2.choose
      let C₁ := H₂.connectedComponentMk ⟨z₁, hz₁_2⟩
      let C₂ := H₂.connectedComponentMk ⟨z₂, hz₂_2⟩
      let C₃ := H₂.connectedComponentMk ⟨z₃, hz₃_2⟩
      have hC12 : C₁ ≠ C₂ := ht23_inj u hu z₁ hz₁ z₂ hz₂ hz₂₁.symm hz₁_2 hz₂_2
      have hC13 : C₁ ≠ C₃ := ht23_inj u hu z₁ hz₁ z₃ hz₃ hz₃₁.symm hz₁_2 hz₃_2
      have hC23 : C₂ ≠ C₃ := ht23_inj u hu z₂ hz₂ z₃ hz₃ hz₃₂.symm hz₂_2 hz₃_2
      obtain ⟨v₁, b₁, hv₁u, hfail₁⟩ := ht23_fail u hu z₁ hz₁ hz₁_2
      obtain ⟨_, b₂, _, hfail₂⟩ := ht23_fail u hu z₂ hz₂ hz₂_2
      obtain ⟨_, b₃, _, hfail₃⟩ := ht23_fail u hu z₃ hz₃ hz₃_2
      have hle := sum_boolProdMeasure_mono' p hp_range (Undom u)
        (fun ω => ω (Sum.inl u) = false ∧ ω (Sum.inl v₁) = false ∧
          ω (Sum.inr C₁) = b₁ ∧ ω (Sum.inr C₂) = b₂ ∧ ω (Sum.inr C₃) = b₃)
        (fun ω hU => ⟨hUndom_inl u hu ω hU, (hfail₁ ω hU).1, (hfail₁ ω hU).2,
          (hfail₂ ω hU).2, (hfail₃ ω hU).2⟩)
      have heq := prob_eq₅' p (Sum.inl_injective.ne hv₁u.symm) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (Sum.inr_injective.ne hC12) (Sum.inr_injective.ne hC13)
        (Sum.inr_injective.ne hC23) false false b₁ b₂ b₃
      have hprod : (if false then p (Sum.inl u) else 1 - p (Sum.inl u)) *
          (if false then p (Sum.inl v₁) else 1 - p (Sum.inl v₁)) *
          (if b₁ then p (Sum.inr C₁) else 1 - p (Sum.inr C₁)) *
          (if b₂ then p (Sum.inr C₂) else 1 - p (Sum.inr C₂)) *
          (if b₃ then p (Sum.inr C₃) else 1 - p (Sum.inr C₃)) = (2 / 49 : ℝ) := by
        dsimp [p]; cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num
      exact hle.trans_eq (by convert heq.trans hprod)
    · have h23_eq : (N23 u).card = 2 := by omega
      have hN1_pos : 0 < (N1 u).card := by
        have hsum := (hN_part u hu).1
        have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
        omega
      obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < (N23 u).card)
      have hcard1 : 1 ≤ ((N23 u).erase z₁).card := by rw [Finset.card_erase_of_mem hz₁]; omega
      obtain ⟨z₂, hz₂e⟩ := Finset.card_pos.mp (by omega : 0 < ((N23 u).erase z₁).card)
      have hz₂ := (Finset.mem_erase.mp hz₂e).2
      have hz₂₁ : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂e).1
      obtain ⟨z₃, hz₃⟩ := Finset.card_pos.mp hN1_pos
      have hz₁_2 : G.degree z₁ = 2 := (Finset.mem_filter.mp hz₁).2.choose
      have hz₂_2 : G.degree z₂ = 2 := (Finset.mem_filter.mp hz₂).2.choose
      let C₁ := H₂.connectedComponentMk ⟨z₁, hz₁_2⟩
      let C₂ := H₂.connectedComponentMk ⟨z₂, hz₂_2⟩
      have hC12 : C₁ ≠ C₂ := ht23_inj u hu z₁ hz₁ z₂ hz₂ hz₂₁.symm hz₁_2 hz₂_2
      obtain ⟨v₁, b₁, hv₁u, hfail₁⟩ := ht23_fail u hu z₁ hz₁ hz₁_2
      obtain ⟨_, b₂, _, hfail₂⟩ := ht23_fail u hu z₂ hz₂ hz₂_2
      obtain ⟨v₃, _, hv₃u, _, hfail₃⟩ := ht1_fail u hu z₃ hz₃
      by_cases hv31 : v₃ = v₁
      · have hzero : P_fail u = 0 := Finset.sum_eq_zero fun ω _ => by
          by_cases hU : Undom u ω
          · exfalso
            have hf1 := (hfail₁ ω hU).1
            have ht3 := hfail₃ ω hU
            rw [hv31, hf1] at ht3; cases ht3
          · exact if_neg hU
        linarith
      · have hle := sum_boolProdMeasure_mono' p hp_range (Undom u)
          (fun ω => ω (Sum.inl u) = false ∧ ω (Sum.inl v₁) = false ∧
            ω (Sum.inl v₃) = true ∧ ω (Sum.inr C₁) = b₁ ∧ ω (Sum.inr C₂) = b₂)
          (fun ω hU => ⟨hUndom_inl u hu ω hU, (hfail₁ ω hU).1, hfail₃ ω hU,
            (hfail₁ ω hU).2, (hfail₂ ω hU).2⟩)
        have heq := prob_eq₅' p (Sum.inl_injective.ne hv₁u.symm) (Sum.inl_injective.ne hv₃u.symm)
          (by simp) (by simp) (Sum.inl_injective.ne (Ne.symm hv31)) (by simp) (by simp)
          (by simp) (by simp) (Sum.inr_injective.ne hC12) false false true b₁ b₂
        have hprod : (if false then p (Sum.inl u) else 1 - p (Sum.inl u)) *
            (if false then p (Sum.inl v₁) else 1 - p (Sum.inl v₁)) *
            (if true then p (Sum.inl v₃) else 1 - p (Sum.inl v₃)) *
            (if b₁ then p (Sum.inr C₁) else 1 - p (Sum.inr C₁)) *
            (if b₂ then p (Sum.inr C₂) else 1 - p (Sum.inr C₂)) = (12 / 343 : ℝ) := by
          dsimp [p]; cases b₁ <;> cases b₂ <;> norm_num
        exact (hle.trans_eq (by convert heq.trans hprod)).trans (by norm_num)
  have hP_fail_rule2 : ∀ u ∈ A_rescue, (N23 u).card = 1 → P_fail u ≤ (24 / 343 : ℝ) := by
    intro u hu h23
    have hN1_pos : 0 < (N1 u).card := by
      have hsum := (hN_part u hu).1
      have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
      omega
    obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < (N23 u).card)
    obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp hN1_pos
    have hz₁_2 : G.degree z₁ = 2 := (Finset.mem_filter.mp hz₁).2.choose
    let C₁ := H₂.connectedComponentMk ⟨z₁, hz₁_2⟩
    obtain ⟨v₁, b₁, hv₁u, hfail₁⟩ := ht23_fail u hu z₁ hz₁ hz₁_2
    obtain ⟨v₂, _, hv₂u, _, hfail₂⟩ := ht1_fail u hu z₂ hz₂
    by_cases hv21 : v₂ = v₁
    · have hzero : P_fail u = 0 := Finset.sum_eq_zero fun ω _ => by
        by_cases hU : Undom u ω
        · exfalso
          have hf1 := (hfail₁ ω hU).1
          have ht2 := hfail₂ ω hU
          rw [hv21, hf1] at ht2; cases ht2
        · exact if_neg hU
      linarith
    · have hle := sum_boolProdMeasure_mono' p hp_range (Undom u)
        (fun ω => ω (Sum.inl u) = false ∧ ω (Sum.inl v₁) = false ∧
          ω (Sum.inl v₂) = true ∧ ω (Sum.inr C₁) = b₁)
        (fun ω hU => ⟨hUndom_inl u hu ω hU, (hfail₁ ω hU).1, hfail₂ ω hU, (hfail₁ ω hU).2⟩)
      have heq := prob_eq₄' p (Sum.inl_injective.ne hv₁u.symm) (Sum.inl_injective.ne hv₂u.symm)
        (by simp : (Sum.inl u : ι) ≠ Sum.inr C₁) (Sum.inl_injective.ne (Ne.symm hv21))
        (by simp : (Sum.inl v₁ : ι) ≠ Sum.inr C₁) (by simp : (Sum.inl v₂ : ι) ≠ Sum.inr C₁)
        false false true b₁
      have hprod : (if false then p (Sum.inl u) else 1 - p (Sum.inl u)) *
          (if false then p (Sum.inl v₁) else 1 - p (Sum.inl v₁)) *
          (if true then p (Sum.inl v₂) else 1 - p (Sum.inl v₂)) *
          (if b₁ then p (Sum.inr C₁) else 1 - p (Sum.inr C₁)) = (24 / 343 : ℝ) := by
        dsimp [p]; cases b₁ <;> norm_num
      exact hle.trans_eq (by convert heq.trans hprod)
  have hP_fail_rule3 : ∀ u ∈ A_rescue, (N23 u).card = 0 → P_fail u ≤ (36 / 343 : ℝ) := by
    intro u hu h23
    have hN1_eq : N1 u = G.neighborFinset u := by
      have hsum := (hN_part u hu).1
      rw [h23, add_zero, ← G.card_neighborFinset_eq_degree] at hsum
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hsum.symm)
    have hN1_pos : 0 < (N1 u).card := by
      rw [hN1_eq, G.card_neighborFinset_eq_degree]
      have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
      omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hN1_pos
    obtain ⟨v₀, hv₀_deg, hv₀_ne, _, hfail₀⟩ := ht1_fail u hu z₀ hz₀
    have hex_diff : ∃ z₁ ∈ N1 u, ∃ v₁, v₁ ≠ u ∧ v₁ ≠ v₀ ∧ (∀ ω, Undom u ω → ω (Sum.inl v₁) = true) := by
      by_contra hsame
      push Not at hsame
      have hu_lobe : IsLobe G u := by
        refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1, v₀, hv₀_deg, hv₀_ne, fun x hux => ?_⟩
        have hxN1 : x ∈ N1 u := hN1_eq ▸ (G.mem_neighborFinset u x).mpr hux
        obtain ⟨vx, _, hvx_ne, hzx, hfailx⟩ := ht1_fail u hu x hxN1
        have hvx_eq : vx = v₀ := by
          by_contra hne
          obtain ⟨ω, hU, hω⟩ := hsame x hxN1 vx hvx_ne hne
          exact hω (hfailx ω hU)
        rw [hvx_eq] at hzx
        exact ⟨(hrescue_deg2 u hu x ((G.mem_neighborFinset u x).mpr hux)).1, hzx⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2 hu_lobe
    obtain ⟨z₁, _, v₁, hv₁u, hv₁₀, hfail₁⟩ := hex_diff
    have hle := sum_boolProdMeasure_mono' p hp_range (Undom u)
      (fun ω => ω (Sum.inl u) = false ∧ ω (Sum.inl v₀) = true ∧ ω (Sum.inl v₁) = true)
      (fun ω hU => ⟨hUndom_inl u hu ω hU, hfail₀ ω hU, hfail₁ ω hU⟩)
    have heq := prob_eq₃' p (Sum.inl_injective.ne hv₀_ne.symm) (Sum.inl_injective.ne hv₁u.symm)
      (Sum.inl_injective.ne hv₁₀.symm) false true true
    have hprod : (if false then p (Sum.inl u) else 1 - p (Sum.inl u)) *
        (if true then p (Sum.inl v₀) else 1 - p (Sum.inl v₀)) *
        (if true then p (Sum.inl v₁) else 1 - p (Sum.inl v₁)) = (36 / 343 : ℝ) := by
      dsimp [p]; norm_num
    exact hle.trans_eq (by convert heq.trans hprod)
  let isT1Node : V → Prop := fun z => ∃ C ∈ CompMain, ∃ a b x, sh C = .t1 a b x ∧ z = x
  let isT23End : V → Prop := fun z => ∃ C ∈ CompMain,
    (∃ a b x₁ x₂, sh C = .t2 a b x₁ x₂ ∧ (z = x₁ ∨ z = x₂)) ∨
    (∃ a b x₁ x₂ x₃, sh C = .t3 a b x₁ x₂ x₃ ∧ (z = x₁ ∨ z = x₃))
  let nodeSlack : V → ℝ := fun z =>
    if isT1Node z then (5 / 98 : ℝ)
    else if isT23End z then (1 / 49 : ℝ)
    else 0
  have hN1_isT1Node : ∀ u ∈ A_rescue, ∀ z ∈ N1 u, isT1Node z := by
    intro u hu z hz
    obtain ⟨hz_nbr, hz2, ht1⟩ := Finset.mem_filter.mp hz
    let C := H₂.connectedComponentMk ⟨z, hz2⟩
    change isT1 (sh C) = true at ht1
    have hCmain : C ∈ CompMain := (hrescue_deg2 u hu z hz_nbr).2.1
    have hzS : z ∈ S_comp C := (hS_comp_mk C z hz2).mpr rfl
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
    have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
      ((hS_comp_mem C z).mp hzS) hu3 huz
    cases hsh_eq : sh C with
    | t1 a b x =>
      exact ⟨C, hCmain, a, b, x, hsh_eq, (hadj3.2.2.1 a b x hsh_eq).1⟩
    | c3 _ _ _ | c5 _ _ _ _ _ | t2 _ _ _ _ | t3 _ _ _ _ _ => simp [isT1, hsh_eq] at ht1
  have hN23_isT23End : ∀ u ∈ A_rescue, ∀ z ∈ N23 u, isT23End z := by
    intro u hu z hz
    obtain ⟨hz_nbr, hz2, ht23⟩ := Finset.mem_filter.mp hz
    let C := H₂.connectedComponentMk ⟨z, hz2⟩
    change isT23 (sh C) = true at ht23
    have hCmain : C ∈ CompMain := (hrescue_deg2 u hu z hz_nbr).2.1
    have hzS : z ∈ S_comp C := (hS_comp_mk C z hz2).mpr rfl
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz_nbr
    have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
      ((hS_comp_mem C z).mp hzS) hu3 huz
    cases hsh_eq : sh C with
    | t2 a b x₁ x₂ =>
      refine ⟨C, hCmain, Or.inl ⟨a, b, x₁, x₂, hsh_eq, ?_⟩⟩
      rcases hadj3.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    | t3 a b x₁ x₂ x₃ =>
      refine ⟨C, hCmain, Or.inr ⟨a, b, x₁, x₂, x₃, hsh_eq, ?_⟩⟩
      rcases hadj3.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    | c3 _ _ _ | c5 _ _ _ _ _ | t1 _ _ _ => simp [isT23, hsh_eq] at ht23
  have hP_fail_node : ∀ u ∈ A_rescue, P_fail u * y (r u) ≤ ∑ z ∈ R u, nodeSlack z * y z := by
    intro u hu
    have hr_avg := (hr_spec u hu).2
    have hPu0 : 0 ≤ P_fail u := hP_fail_nonneg u
    have h_mul_le : ∀ (c : ℝ), 0 ≤ c → P_fail u ≤ c * ((R u).card : ℝ) →
        (∀ z ∈ R u, c ≤ nodeSlack z) → P_fail u * y (r u) ≤ ∑ z ∈ R u, nodeSlack z * y z := by
      intro c hc0 hPc hc_node
      have hcard_pos : (0 : ℝ) < ((R u).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hR_ne u hu)
      have h1 : P_fail u * y (r u) ≤ (c * ((R u).card : ℝ)) * y (r u) :=
        mul_le_mul_of_nonneg_right hPc (hy _)
      have h2 : (c * ((R u).card : ℝ)) * y (r u) ≤ c * ∑ z ∈ R u, y z := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr_avg hc0
      have h3 : c * ∑ z ∈ R u, y z = ∑ z ∈ R u, c * y z := Finset.mul_sum _ _ _
      have h4 : ∑ z ∈ R u, c * y z ≤ ∑ z ∈ R u, nodeSlack z * y z :=
        Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hc_node z hz) (hy z)
      linarith
    rcases Nat.lt_trichotomy (N23 u).card 1 with h0 | h1 | h2
    · have h0' : (N23 u).card = 0 := by omega
      have hP := hP_fail_rule3 u hu h0'
      have hcard : (3 : ℝ) ≤ ((R u).card : ℝ) := by exact_mod_cast (hR_card u hu).2.2 h0'
      apply h_mul_le (12 / 343 : ℝ) (by norm_num) (by linarith)
      intro z hz
      have hzN1 : z ∈ N1 u := by dsimp [R] at hz; rw [if_neg (by omega)] at hz; exact hz
      have ht1 : isT1Node z := hN1_isT1Node u hu z hzN1
      dsimp [nodeSlack]; rw [if_pos ht1]; norm_num
    · have hP := hP_fail_rule2 u hu h1
      have hcard : (2 : ℝ) ≤ ((R u).card : ℝ) := by exact_mod_cast (hR_card u hu).2.1 h1
      apply h_mul_le (12 / 343 : ℝ) (by norm_num) (by linarith)
      intro z hz
      have hzN1 : z ∈ N1 u := by dsimp [R] at hz; rw [if_neg (by omega)] at hz; exact hz
      have ht1 : isT1Node z := hN1_isT1Node u hu z hzN1
      dsimp [nodeSlack]; rw [if_pos ht1]; norm_num
    · have h2' : 2 ≤ (N23 u).card := by omega
      have hP := hP_fail_rule1 u hu h2'
      have hcard : (3 : ℝ) ≤ ((R u).card : ℝ) := by exact_mod_cast (hR_card u hu).1 h2'
      apply h_mul_le (2 / 147 : ℝ) (by norm_num) (by linarith)
      intro z hz
      have hzu : z ∈ G.neighborFinset u := hR_sub u hz
      have hz_part : z ∈ N1 u ∨ z ∈ N23 u := by
        obtain ⟨hz2, _, hth⟩ := hrescue_deg2 u hu z hzu
        cases hsh_eq : sh (H₂.connectedComponentMk ⟨z, hz2⟩) <;> simp [isThread, hsh_eq] at hth
        · left; exact Finset.mem_filter.mpr ⟨hzu, hz2, by simp [isT1, hsh_eq]⟩
        · right; exact Finset.mem_filter.mpr ⟨hzu, hz2, by simp [isT23, hsh_eq]⟩
        · right; exact Finset.mem_filter.mpr ⟨hzu, hz2, by simp [isT23, hsh_eq]⟩
      rcases hz_part with hzN1 | hzN23
      · have ht1 : isT1Node z := hN1_isT1Node u hu z hzN1
        dsimp [nodeSlack]; rw [if_pos ht1]; norm_num
      · have ht23 : isT23End z := hN23_isT23End u hu z hzN23
        dsimp [nodeSlack]
        split_ifs <;> norm_num
  have hrescue_slack : ∑ u ∈ A_rescue, P_fail u * y (r u) ≤ ∑ C ∈ CompMain, shapeSlack y (sh C) := by
    have h1 : ∑ u ∈ A_rescue, P_fail u * y (r u) ≤ ∑ u ∈ A_rescue, ∑ z ∈ R u, nodeSlack z * y z :=
      Finset.sum_le_sum fun u hu => hP_fail_node u hu
    have h2 : ∑ u ∈ A_rescue, ∑ z ∈ R u, nodeSlack z * y z =
        ∑ z : V, ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) := by
      have hrew : ∀ u : V, ∑ z ∈ R u, nodeSlack z * y z =
          ∑ z : V, (if z ∈ R u then nodeSlack z * y z else 0) := by
        intro u
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp_rw [hrew]
      exact Finset.sum_comm
    have hnode_le : ∀ z : V,
        ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) ≤
          if z ∈ CompMain.biUnion S_comp then
            ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0)
          else 0 := by
      intro z
      split_ifs with hzC
      · exact le_rfl
      · refine Finset.sum_nonpos fun u hu => ?_
        split_ifs with hzu
        · exfalso; apply hzC
          obtain ⟨hz2, hCmain, _⟩ := hrescue_deg2 u hu z (hR_sub u hzu)
          exact Finset.mem_biUnion.mpr ⟨_, hCmain, (hS_comp_mk _ z hz2).mpr rfl⟩
        · exact le_rfl
    have h3 : ∑ z : V, ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) ≤
        ∑ C ∈ CompMain, ∑ z ∈ S_comp C,
          ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) := by
      calc ∑ z : V, ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0)
          ≤ ∑ z : V, (if z ∈ CompMain.biUnion S_comp then
              ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) else 0) :=
            Finset.sum_le_sum fun z _ => hnode_le z
        _ = ∑ z ∈ CompMain.biUnion S_comp,
              ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ C ∈ CompMain, ∑ z ∈ S_comp C,
              ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) :=
            Finset.sum_biUnion fun C₁ _ C₂ _ hne => hS_disj C₁ C₂ hne
    have h4 : ∀ C ∈ CompMain,
        ∑ z ∈ S_comp C, ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) ≤
          shapeSlack y (sh C) := by
      intro C hC
      have hval := hsh C
      have hdeg2_mem : ∀ z ∈ S_comp C, ∀ C', C' ∈ CompMain → z ∈ Subtype.val '' C'.supp → C' = C := by
        intro z hz C' _ hz'
        have hz2 := hS_comp_deg2 C z hz
        have h1' := (hS_comp_mk C z hz2).mp hz
        have h2' := (hS_comp_mk C' z hz2).mp ((hS_comp_mem C' z).mpr hz')
        exact h2'.symm.trans h1'
      have hcard_mul : ∀ (z : V) (K : Finset V),
          (∀ u ∈ A_rescue, z ∈ R u → u ∈ K) →
          ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) ≤
            (K.card : ℝ) * (nodeSlack z * y z) := by
        intro z K hsub
        have hns0 : 0 ≤ nodeSlack z * y z := by
          refine mul_nonneg ?_ (hy z)
          dsimp [nodeSlack]; split_ifs <;> norm_num
        have hfilt : ∑ u ∈ A_rescue, (if z ∈ R u then nodeSlack z * y z else 0) =
            ((A_rescue.filter (fun u => z ∈ R u)).card : ℝ) * (nodeSlack z * y z) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hfilt]
        refine mul_le_mul_of_nonneg_right ?_ hns0
        exact_mod_cast Finset.card_le_card (fun u hu => hsub u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2)
      cases hsh_eq : sh C with
      | c3 u x₁ x₂ =>
        dsimp [shapeSlack]
        refine Finset.sum_nonpos fun z hz => ?_
        have hnt1 : ¬ isT1Node z := by
          rintro ⟨C', hC', a, b, x, heq', rfl⟩
          have hCeq : C' = C := by
            have hxS : z ∈ Subtype.val '' C'.supp := by
              have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, hS'⟩; rw [hS']; rfl
            exact hdeg2_mem z hz C' hC' hxS
          rw [hCeq, hsh_eq] at heq'; cases heq'
        have hnt23 : ¬ isT23End z := by
          rintro ⟨C', hC', (⟨a, b, x₁', x₂', heq', hmem⟩ | ⟨a, b, x₁', x₂', x₃', heq', hmem⟩)⟩
          · have hCeq : C' = C := by
              have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, hS'⟩
              have hz' : z ∈ Subtype.val '' C'.supp := by rw [hS']; rcases hmem with rfl | rfl <;> simp
              exact hdeg2_mem z hz C' hC' hz'
            rw [hCeq, hsh_eq] at heq'; cases heq'
          · have hCeq : C' = C := by
              have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, _, _, hS'⟩
              have hz' : z ∈ Subtype.val '' C'.supp := by rw [hS']; rcases hmem with rfl | rfl <;> simp
              exact hdeg2_mem z hz C' hC' hz'
            rw [hCeq, hsh_eq] at heq'; cases heq'
        have hns0 : nodeSlack z = 0 := by dsimp [nodeSlack]; rw [if_neg hnt1, if_neg hnt23]
        simp [hns0]
      | c5 u x₁ x₂ x₃ x₄ =>
        dsimp [shapeSlack]
        refine Finset.sum_nonpos fun z hz => ?_
        have hnt1 : ¬ isT1Node z := by
          rintro ⟨C', hC', a, b, x, heq', rfl⟩
          have hCeq : C' = C := by
            have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, hS'⟩
            exact hdeg2_mem z hz C' hC' (by rw [hS']; rfl)
          rw [hCeq, hsh_eq] at heq'; cases heq'
        have hnt23 : ¬ isT23End z := by
          rintro ⟨C', hC', (⟨a, b, x₁', x₂', heq', hmem⟩ | ⟨a, b, x₁', x₂', x₃', heq', hmem⟩)⟩
          · have hCeq : C' = C := by
              have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, hS'⟩
              exact hdeg2_mem z hz C' hC' (by rw [hS']; rcases hmem with rfl | rfl <;> simp)
            rw [hCeq, hsh_eq] at heq'; cases heq'
          · have hCeq : C' = C := by
              have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, _, _, hS'⟩
              exact hdeg2_mem z hz C' hC' (by rw [hS']; rcases hmem with rfl | rfl <;> simp)
            rw [hCeq, hsh_eq] at heq'; cases heq'
        have hns0 : nodeSlack z = 0 := by dsimp [nodeSlack]; rw [if_neg hnt1, if_neg hnt23]
        simp [hns0]
      | t1 a b x =>
        rw [hsh_eq] at hval
        rcases hval with ⟨hnd, _, _, _, _, _, hS⟩
        have hSfin : S_comp C = {x} := by ext z; simp [hS_comp_mem, hS]
        rw [hSfin, Finset.sum_singleton]
        dsimp [shapeSlack]
        have hxT1 : isT1Node x := ⟨C, hC, a, b, x, hsh_eq, rfl⟩
        have hns : nodeSlack x = (5 / 98 : ℝ) := by dsimp [nodeSlack]; rw [if_pos hxT1]
        have hsub : ∀ u ∈ A_rescue, x ∈ R u → u ∈ ({a, b} : Finset V) := by
          intro u hu hxu
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
          have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (hR_sub u hxu)
          have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
            (by rw [hsh_eq] at *; exact (hS_comp_mem C x).mp (by rw [hSfin]; exact Finset.mem_singleton_self x)) hu3 hux
          rcases (hadj3.2.2.1 a b x hsh_eq).2 with rfl | rfl <;> simp
        have hle := hcard_mul x {a, b} hsub
        rw [hns] at hle ⊢
        have hcard2 : (({a, b} : Finset V).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
        have h0 : 0 ≤ (5 / 98 : ℝ) * y x := mul_nonneg (by norm_num) (hy x)
        nlinarith
      | t2 a b x₁ x₂ =>
        rw [hsh_eq] at hval
        rcases hval with ⟨hnd, _, _, _, _, _, _, _, hS⟩
        have hne12 : x₁ ≠ x₂ := by
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            List.nodup_nil, and_true] at hnd
          tauto
        have hSfin : S_comp C = {x₁, x₂} := by ext z; simp [hS_comp_mem, hS]
        rw [hSfin, Finset.sum_pair hne12]
        dsimp [shapeSlack]
        have hnt1_of : ∀ z ∈ S_comp C, ¬ isT1Node z := by
          rintro z hz ⟨C', hC', a', b', x', heq', rfl⟩
          have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, hS'⟩
          have hCeq := hdeg2_mem z hz C' hC' (by rw [hS']; rfl)
          rw [hCeq, hsh_eq] at heq'; cases heq'
        have hx1_end : isT23End x₁ := ⟨C, hC, Or.inl ⟨a, b, x₁, x₂, hsh_eq, Or.inl rfl⟩⟩
        have hx2_end : isT23End x₂ := ⟨C, hC, Or.inl ⟨a, b, x₁, x₂, hsh_eq, Or.inr rfl⟩⟩
        have hns1 : nodeSlack x₁ = (1 / 49 : ℝ) := by
          dsimp [nodeSlack]; rw [if_neg (hnt1_of x₁ (by rw [hSfin]; simp)), if_pos hx1_end]
        have hns2 : nodeSlack x₂ = (1 / 49 : ℝ) := by
          dsimp [nodeSlack]; rw [if_neg (hnt1_of x₂ (by rw [hSfin]; simp)), if_pos hx2_end]
        have hsub1 : ∀ u ∈ A_rescue, x₁ ∈ R u → u ∈ ({a} : Finset V) := by
          intro u hu hxu
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
          have hux : G.Adj u x₁ := (G.mem_neighborFinset u x₁).mp (hR_sub u hxu)
          have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
            ((hS_comp_mem C x₁).mp (by rw [hSfin]; simp)) hu3 hux
          rcases hadj3.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨rfl, _⟩ | ⟨_, heq⟩
          · exact Finset.mem_singleton_self _
          · exact absurd heq hne12
        have hsub2 : ∀ u ∈ A_rescue, x₂ ∈ R u → u ∈ ({b} : Finset V) := by
          intro u hu hxu
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
          have hux : G.Adj u x₂ := (G.mem_neighborFinset u x₂).mp (hR_sub u hxu)
          have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
            ((hS_comp_mem C x₂).mp (by rw [hSfin]; simp)) hu3 hux
          rcases hadj3.2.2.2.1 a b x₁ x₂ hsh_eq with ⟨_, heq⟩ | ⟨rfl, _⟩
          · exact absurd heq.symm hne12
          · exact Finset.mem_singleton_self _
        have hle1 := hcard_mul x₁ {a} hsub1; rw [hns1, Finset.card_singleton] at hle1
        have hle2 := hcard_mul x₂ {b} hsub2; rw [hns2, Finset.card_singleton] at hle2
        rw [hns1, hns2]
        linarith
      | t3 a b x₁ x₂ x₃ =>
        rw [hsh_eq] at hval
        rcases hval with ⟨hnd, _, _, _, _, _, _, _, _, _, hS⟩
        have hne : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
            List.nodup_nil, and_true] at hnd
          tauto
        have hSfin : S_comp C = {x₁, x₂, x₃} := by ext z; simp [hS_comp_mem, hS]
        rw [hSfin, Finset.sum_insert (by simp [hne.1, hne.2.1]), Finset.sum_pair hne.2.2]
        dsimp [shapeSlack]
        have hnt1_of : ∀ z ∈ S_comp C, ¬ isT1Node z := by
          rintro z hz ⟨C', hC', a', b', x', heq', rfl⟩
          have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, hS'⟩
          have hCeq := hdeg2_mem z hz C' hC' (by rw [hS']; rfl)
          rw [hCeq, hsh_eq] at heq'; cases heq'
        have hx2_nt23 : ¬ isT23End x₂ := by
          rintro ⟨C', hC', (⟨a', b', x₁', x₂', heq', hmem⟩ | ⟨a', b', x₁', x₂', x₃', heq', hmem⟩)⟩
          · have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, hS'⟩
            have hCeq := hdeg2_mem x₂ (by rw [hSfin]; simp) C' hC' (by rw [hS']; rcases hmem with rfl | rfl <;> simp)
            rw [hCeq, hsh_eq] at heq'; cases heq'
          · have hv' := hsh C'; rw [heq'] at hv'; rcases hv' with ⟨_, _, _, _, _, _, _, _, _, _, hS'⟩
            have hCeq := hdeg2_mem x₂ (by rw [hSfin]; simp) C' hC' (by rw [hS']; rcases hmem with rfl | rfl <;> simp)
            rw [hCeq, hsh_eq] at heq'
            cases heq'
            rcases hmem with h1 | h3'
            · exact hne.1 h1.symm
            · exact hne.2.2 h3'
        have hx1_end : isT23End x₁ := ⟨C, hC, Or.inr ⟨a, b, x₁, x₂, x₃, hsh_eq, Or.inl rfl⟩⟩
        have hx3_end : isT23End x₃ := ⟨C, hC, Or.inr ⟨a, b, x₁, x₂, x₃, hsh_eq, Or.inr rfl⟩⟩
        have hns1 : nodeSlack x₁ = (1 / 49 : ℝ) := by
          dsimp [nodeSlack]; rw [if_neg (hnt1_of x₁ (by rw [hSfin]; simp)), if_pos hx1_end]
        have hns2 : nodeSlack x₂ = 0 := by
          dsimp [nodeSlack]; rw [if_neg (hnt1_of x₂ (by rw [hSfin]; simp)), if_neg hx2_nt23]
        have hns3 : nodeSlack x₃ = (1 / 49 : ℝ) := by
          dsimp [nodeSlack]; rw [if_neg (hnt1_of x₃ (by rw [hSfin]; simp)), if_pos hx3_end]
        have hsub1 : ∀ u ∈ A_rescue, x₁ ∈ R u → u ∈ ({a} : Finset V) := by
          intro u hu hxu
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
          have hux : G.Adj u x₁ := (G.mem_neighborFinset u x₁).mp (hR_sub u hxu)
          have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
            ((hS_comp_mem C x₁).mp (by rw [hSfin]; simp)) hu3 hux
          rcases hadj3.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨rfl, _⟩ | ⟨_, heq⟩
          · exact Finset.mem_singleton_self _
          · exact absurd heq hne.2.1
        have hsub3 : ∀ u ∈ A_rescue, x₃ ∈ R u → u ∈ ({b} : Finset V) := by
          intro u hu hxu
          have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
          have hux : G.Adj u x₃ := (G.mem_neighborFinset u x₃).mp (hR_sub u hxu)
          have hadj3 := thread_adj_deg3 G (sh C) (Subtype.val '' C.supp) (hsh C)
            ((hS_comp_mem C x₃).mp (by rw [hSfin]; simp)) hu3 hux
          rcases hadj3.2.2.2.2 a b x₁ x₂ x₃ hsh_eq with ⟨_, heq⟩ | ⟨rfl, _⟩
          · exact absurd heq.symm hne.2.1
          · exact Finset.mem_singleton_self _
        have hle1 := hcard_mul x₁ {a} hsub1; rw [hns1, Finset.card_singleton] at hle1
        have hle3 := hcard_mul x₃ {b} hsub3; rw [hns3, Finset.card_singleton] at hle3
        simp only [hns1, hns2, hns3, zero_mul, ite_self, Finset.sum_const_zero] at hle1 hle3 ⊢
        linarith
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 (Finset.sum_le_sum h4)))
  -- Final expectation assembly
  have havg_D : ∑ ω : Ω, μ ω * ∑ v ∈ D ω, y v ≤ (3 / 7 : ℝ) * ∑ v : V, y v := by
    have hD_le : ∀ ω : Ω, ∑ v ∈ D ω, y v ≤
        (∑ v ∈ D_main ω, y v) + (∑ u ∈ A_lobe, ∑ z ∈ D_lobe u ω, y z) +
        (∑ C ∈ CompMain, ∑ z ∈ D_comp C ω, y z) + (∑ z ∈ D_rescue ω, y z) := by
      intro ω
      have h1 := sum_union_le (D_base ω) (D_rescue ω) y hy
      have h2 := sum_union_le (D_main ω ∪ (A_lobe.biUnion fun u => D_lobe u ω))
        (CompMain.biUnion fun C => D_comp C ω) y hy
      have h3 := sum_union_le (D_main ω) (A_lobe.biUnion fun u => D_lobe u ω) y hy
      have h4 := sum_biUnion_le A_lobe (fun u => D_lobe u ω) y hy
      have h5 := sum_biUnion_le CompMain (fun C => D_comp C ω) y hy
      dsimp [D, D_base] at h1 ⊢
      linarith
    have havg1 : ∑ ω : Ω, μ ω * ∑ v ∈ D ω, y v ≤
        (∑ ω : Ω, μ ω * ∑ v ∈ D_main ω, y v) +
        (∑ u ∈ A_lobe, ∑ ω : Ω, μ ω * ∑ z ∈ D_lobe u ω, y z) +
        (∑ C ∈ CompMain, ∑ ω : Ω, μ ω * ∑ z ∈ D_comp C ω, y z) +
        (∑ ω : Ω, μ ω * ∑ z ∈ D_rescue ω, y z) := by
      calc ∑ ω : Ω, μ ω * ∑ v ∈ D ω, y v
          ≤ ∑ ω : Ω, μ ω * ((∑ v ∈ D_main ω, y v) +
              (∑ u ∈ A_lobe, ∑ z ∈ D_lobe u ω, y z) +
              (∑ C ∈ CompMain, ∑ z ∈ D_comp C ω, y z) +
              (∑ z ∈ D_rescue ω, y z)) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hD_le ω) (hμ0 ω)
        _ = (∑ ω : Ω, μ ω * ∑ v ∈ D_main ω, y v) +
            (∑ ω : Ω, μ ω * ∑ u ∈ A_lobe, ∑ z ∈ D_lobe u ω, y z) +
            (∑ ω : Ω, μ ω * ∑ C ∈ CompMain, ∑ z ∈ D_comp C ω, y z) +
            (∑ ω : Ω, μ ω * ∑ z ∈ D_rescue ω, y z) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = _ := by
            have hl : ∑ ω : Ω, μ ω * ∑ u ∈ A_lobe, ∑ z ∈ D_lobe u ω, y z =
                ∑ u ∈ A_lobe, ∑ ω : Ω, μ ω * ∑ z ∈ D_lobe u ω, y z := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            have hc : ∑ ω : Ω, μ ω * ∑ C ∈ CompMain, ∑ z ∈ D_comp C ω, y z =
                ∑ C ∈ CompMain, ∑ ω : Ω, μ ω * ∑ z ∈ D_comp C ω, y z := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            rw [hl, hc]
    have hlobe_sum : ∑ u ∈ A_lobe, ∑ ω : Ω, μ ω * ∑ z ∈ D_lobe u ω, y z ≤
        (3 / 7 : ℝ) * ∑ u ∈ A_lobe, ∑ z ∈ L u, y z := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hexp_lobe
    have hcomp_sum : (∑ C ∈ CompMain, ∑ ω : Ω, μ ω * ∑ z ∈ D_comp C ω, y z) +
        (∑ C ∈ CompMain, shapeSlack y (sh C)) ≤
        (3 / 7 : ℝ) * ∑ C ∈ CompMain, ∑ z ∈ S_comp C, y z := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum hexp_comp
    rw [hpart_sum]
    linarith [hexp_main, hlobe_sum, hcomp_sum, hexp_rescue, hrescue_slack]
  exact good_of_expectation G y μ D hμ0 hμ1 hDdom havg_D

private lemma deg_eq_two_of_isC4 {V : Type} [Fintype V] (G : SimpleGraph V) (hc4 : IsC4 G) :
    ∀ v : V, G.degree v = 2 := by
  rcases hc4 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcov, hadj⟩
  have hnb_eq : ∀ u x y : V, x ≠ y → (∀ w, G.Adj u w ↔ w = x ∨ w = y) → G.degree u = 2 := by
    intro u x y hne hiff
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
    congr 1; ext w; rw [G.mem_neighborFinset, hiff w, Finset.mem_insert, Finset.mem_singleton]
  intro v
  rcases hcov v with rfl | rfl | rfl | rfl
  · exact hnb_eq v b d hbd fun w => by
      rw [hadj]; rcases hcov w with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] <;> tauto
  · exact hnb_eq v a c hac fun w => by
      rw [hadj]; rcases hcov w with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] <;> tauto
  · exact hnb_eq v b d hbd fun w => by
      rw [hadj]; rcases hcov w with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] <;> tauto
  · exact hnb_eq v a c hac fun w => by
      rw [hadj]; rcases hcov w with rfl | rfl | rfl | rfl <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] <;> tauto

private lemma connected_induce_cut {V : Type} (G : SimpleGraph V) (hconn : G.Connected)
    (S_sub : Finset V) (v : V) (hv : v ∉ S_sub)
    (hattach : ∀ a ∈ S_sub, ∀ b ∉ S_sub, G.Adj a b → b = v) :
    (G.induce {z : V | z ∉ S_sub}).Connected := by
  let H := G.induce {z : V | z ∉ S_sub}
  refine { preconnected := ?_, nonempty := ⟨⟨v, hv⟩⟩ }
  have hwalk : ∀ {a b : V} (p : G.Walk a b) (hb : b ∉ S_sub),
      (∀ ha : a ∉ S_sub, H.Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
      (a ∈ S_sub → H.Reachable ⟨v, hv⟩ ⟨b, hb⟩) := by
    intro a b p
    induction p with
    | nil => intro hb; exact ⟨fun ha => ⟨.nil⟩, fun ha => absurd ha hb⟩
    | @cons x y z hxy q ih =>
      intro hz
      obtain ⟨ihy1, ihy2⟩ := ih hz
      by_cases hy : y ∈ S_sub
      · refine ⟨fun hx => ?_, fun _ => ihy2 hy⟩
        have hxv : x = v := hattach y hy x hx hxy.symm
        subst hxv; exact ihy2 hy
      · refine ⟨fun hx => ?_, fun hx => ?_⟩
        · have hxy' : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons hxy' .nil⟩ (ihy1 hy)
        · have hyv : y = v := hattach x hx y hy hxy
          subst hyv; exact ihy1 hy
  intro x y
  obtain ⟨p⟩ := hconn x.1 y.1
  exact (hwalk p y.2).1 x.2

private lemma good_of_c4_bridge_asym {V : Type} [Fintype V] (G : SimpleGraph V)
    (u v : V) (huv : G.Adj u v)
    (huv_ne : (G.deleteEdges {s(u, v)}).connectedComponentMk u ≠
      (G.deleteEdges {s(u, v)}).connectedComponentMk v)
    (hcov : ∀ w : V,
      (G.deleteEdges {s(u, v)}).connectedComponentMk w = (G.deleteEdges {s(u, v)}).connectedComponentMk u ∨
      (G.deleteEdges {s(u, v)}).connectedComponentMk w = (G.deleteEdges {s(u, v)}).connectedComponentMk v)
    (hc4 : IsC4 ((G.deleteEdges {s(u, v)}).induce ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp))
    (hgood_v : Good ((G.deleteEdges {s(u, v)}).induce ((G.deleteEdges {s(u, v)}).connectedComponentMk v).supp)) :
    Good G := by
  let G' := G.deleteEdges {s(u, v)}
  let Cu := G'.connectedComponentMk u
  let Cv := G'.connectedComponentMk v
  let S_sub : Finset V := Finset.univ.filter (fun w => w ∈ Cu.supp)
  have hv : v ∉ S_sub := by
    intro hmem
    have h1 : G'.connectedComponentMk v = Cu := (Cu.mem_supp_iff v).mp (Finset.mem_filter.mp hmem).2
    exact huv_ne h1.symm
  have hattach : ∀ a ∈ S_sub, ∀ b ∉ S_sub, G.Adj a b → b = v := by
    intro a ha b hb hab
    have haC : a ∈ Cu.supp := (Finset.mem_filter.mp ha).2
    have hbC : b ∉ Cu.supp := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases hdel : s(a, b) = s(u, v)
    · rw [Sym2.eq_iff] at hdel
      rcases hdel with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd haC (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exfalso; apply hbC
      have hadj' : G'.Adj a b := G.deleteEdges_adj.mpr ⟨hab, hdel⟩
      have heq : G'.connectedComponentMk b = G'.connectedComponentMk a :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj'.symm .nil⟩
      rw [Cu.mem_supp_iff, heq, ← Cu.mem_supp_iff]
      exact haC
  have hsupp_iff : ∀ w : V, w ∉ S_sub ↔ w ∈ Cv.supp := by
    intro w
    constructor
    · intro hw
      have hwC : G'.connectedComponentMk w ≠ Cu := fun h =>
        hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Cu.mem_supp_iff w).mpr h⟩)
      rcases hcov w with h | h
      · exact absurd h hwC
      · exact (Cv.mem_supp_iff w).mpr h
    · intro hwC hmem
      have h1 : G'.connectedComponentMk w = Cu := (Cu.mem_supp_iff w).mp (Finset.mem_filter.mp hmem).2
      have h2 : G'.connectedComponentMk w = Cv := (Cv.mem_supp_iff w).mp hwC
      exact huv_ne (h1.symm.trans h2)
  have hHgood : Good (G.induce {z : V | z ∉ S_sub}) := by
    let e : (G.induce {z : V | z ∉ S_sub}) ≃g (G'.induce Cv.supp) :=
      { toFun := fun x => ⟨x.1, (hsupp_iff x.1).mp x.2⟩
        invFun := fun y => ⟨y.1, (hsupp_iff y.1).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro a b
          change G'.Adj a.1 b.1 ↔ G.Adj a.1 b.1
          rw [SimpleGraph.deleteEdges_adj]
          constructor
          · exact fun h => h.1
          · intro hab
            refine ⟨hab, fun hdel => ?_⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hdel
            rcases hdel with ⟨ha1, _⟩ | ⟨_, hb1⟩
            · exact a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Cu.mem_supp_iff _).mpr (by rw [ha1])⟩)
            · exact b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Cu.mem_supp_iff _).mpr (by rw [hb1])⟩) }
    exact good_of_equiv e hgood_v
  obtain ⟨φ₀, hinj₀, hsurj₀, hφ3, hadj₀⟩ :=
    isC4_ordered (G'.induce Cu.supp) hc4 ⟨u, (Cu.mem_supp_iff u).mpr rfl⟩
  let φ : Fin 4 → V := fun i => (φ₀ i).1
  have hinj : Function.Injective φ := fun i j hij => hinj₀ (Subtype.ext hij)
  have hS_eq : S_sub = Finset.univ.image φ := by
    ext w
    simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hsurj₀ ⟨w, hw⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (φ₀ i).2
  have hv_not : v ∉ Set.range φ := by
    rintro ⟨i, hi⟩
    exact hv (hS_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hφ3' : φ ⟨3, by omega⟩ = u := congrArg Subtype.val hφ3
  have hvx : G.Adj v (φ ⟨3, by omega⟩) := hφ3'.symm ▸ huv.symm
  have hadj : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φ i) (φ j) := fun i j hij =>
    SimpleGraph.deleteEdges_le _ (hadj₀ i j hij)
  apply good_of_attachment G S_sub v hv hattach hHgood
  intro wt hwt
  rw [hS_eq]
  exact pendant_C4_stem_attachment G 0 φ hinj hadj v hv_not hvx wt hwt

private lemma good_of_two_components {V : Type} [Fintype V] (G' : SimpleGraph V) (u v : V)
    (hcov : ∀ w : V, G'.connectedComponentMk w = G'.connectedComponentMk u ∨
      G'.connectedComponentMk w = G'.connectedComponentMk v)
    [Fintype (G'.connectedComponentMk u).supp]
    [Fintype (G'.connectedComponentMk v).supp]
    (hgoodU : Good (G'.induce (G'.connectedComponentMk u).supp))
    (hgoodV : Good (G'.induce (G'.connectedComponentMk v).supp)) : Good G' := by
  apply good_of_components G'
  intro C
  rcases hcov C.out with h | h
  · have hC : C = G'.connectedComponentMk u := ((C.mem_supp_iff _).mp C.out_eq).symm.trans h
    subst hC; convert hgoodU
  · have hC : C = G'.connectedComponentMk v := ((C.mem_supp_iff _).mp C.out_eq).symm.trans h
    subst hC; convert hgoodV

private lemma good_of_adj_ge3 {V : Type} [Fintype V] (G : SimpleGraph V) [Nonempty V]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Nonempty W]
      [DecidableRel H.Adj] [Fintype H.edgeSet],
      Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
      H.Connected → (∀ w : W, 2 ≤ H.degree w) → ¬ IsC4 H → Good H)
    (u v : V) (huv : G.Adj u v) (hu3 : 3 ≤ G.degree u) (hv3 : 3 ≤ G.degree v) : Good G := by
  let G' := G.deleteEdges {s(u, v)}
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hdel_adj : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
    intro a b; rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have hG'_lt : G'.edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
    · induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact (hdel_adj a b).mp he |>.1
    · have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have heG' := hsub heG
      rw [SimpleGraph.mem_edgeFinset] at heG'
      exact ((hdel_adj u v).mp heG').2 (Or.inl ⟨rfl, rfl⟩)
  have hdeg_del : ∀ w : V,
      G'.degree w = if w = u ∨ w = v then G.degree w - 1 else G.degree w := by
    intro w
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hwu : w = u
    · subst hwu
      have hsub : G'.neighborFinset w = (G.neighborFinset w).erase v := by
        ext z
        rw [G'.mem_neighborFinset, hdel_adj, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro ⟨hwz, hne⟩
          exact ⟨fun hzv => hne (Or.inl ⟨rfl, hzv⟩), hwz⟩
        · rintro ⟨hzv, hwz⟩
          refine ⟨hwz, ?_⟩
          rintro (⟨_, hzv'⟩ | ⟨hwv, _⟩) <;> [exact hzv hzv'; exact hne_uv hwv]
      rw [hsub, Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr huv), if_pos (Or.inl rfl)]
    · by_cases hwv : w = v
      · subst hwv
        have hsub : G'.neighborFinset w = (G.neighborFinset w).erase u := by
          ext z
          rw [G'.mem_neighborFinset, hdel_adj, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro ⟨hwz, hne⟩
            exact ⟨fun hzu => hne (Or.inr ⟨rfl, hzu⟩), hwz⟩
          · rintro ⟨hzu, hwz⟩
            refine ⟨hwz, ?_⟩
            rintro (⟨hwu', _⟩ | ⟨_, hzu'⟩) <;> [exact hne_uv hwu'.symm; exact hzu hzu']
        rw [hsub, Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huv.symm),
          if_pos (Or.inr rfl)]
      · have hsub : G'.neighborFinset w = G.neighborFinset w := by
          ext z
          rw [G'.mem_neighborFinset, hdel_adj, G.mem_neighborFinset]
          constructor
          · exact fun h => h.1
          · intro hwz
            refine ⟨hwz, ?_⟩
            rintro (⟨hwu', _⟩ | ⟨hwv', _⟩) <;> [exact hwu hwu'; exact hwv hwv']
        rw [hsub, if_neg (by tauto)]
  have hmin' : ∀ w : V, 2 ≤ G'.degree w := by
    intro w
    rw [hdeg_del w]
    split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · exact hmin w
  by_cases hconn' : G'.Connected
  · by_cases hc4' : IsC4 G'
    · exact good_of_deleteEdge_isC4 G u v huv hc4'
    · exact good_of_mono (SimpleGraph.deleteEdges_le _)
        (ih' V G' (by omega) hconn' hmin' hc4')
  · obtain ⟨huv_ne, hcov⟩ := deleteEdge_two_components G hconn u v huv hconn'
    let Cu := G'.connectedComponentMk u
    let Cv := G'.connectedComponentMk v
    let Gu := G'.induce Cu.supp
    let Gv := G'.induce Cv.supp
    have hcomp_prop : ∀ (C : G'.ConnectedComponent),
        Nonempty C.supp ∧ (G'.induce C.supp).Connected ∧
        (∀ x : C.supp, 2 ≤ (G'.induce C.supp).degree x) ∧
        Fintype.card C.supp + (G'.induce C.supp).edgeFinset.card <
          Fintype.card V + G.edgeFinset.card := by
      intro C
      refine ⟨⟨⟨C.out, C.out_eq⟩⟩, C.connected_toSimpleGraph, ?_, ?_⟩
      · intro x
        have hsub : G'.neighborFinset x.1 ⊆ ((G'.induce C.supp).neighborFinset x).map
            (Function.Embedding.subtype _) := by
          intro z hz
          have hadj : G'.Adj x.1 z := (G'.mem_neighborFinset x.1 z).mp hz
          have hzC : z ∈ C.supp := by
            have heq : G'.connectedComponentMk z = G'.connectedComponentMk x.1 :=
              SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj.symm .nil⟩
            rw [C.mem_supp_iff, heq, ← C.mem_supp_iff]; exact x.2
          exact Finset.mem_map.mpr ⟨⟨z, hzC⟩,
            ((G'.induce C.supp).mem_neighborFinset x ⟨z, hzC⟩).mpr hadj, rfl⟩
        have hle : G'.degree x.1 ≤ (G'.induce C.supp).degree x := by
          rw [← G'.card_neighborFinset_eq_degree, ← (G'.induce C.supp).card_neighborFinset_eq_degree]
          calc (G'.neighborFinset x.1).card
              ≤ (((G'.induce C.supp).neighborFinset x).map (Function.Embedding.subtype _)).card :=
                Finset.card_le_card hsub
            _ = ((G'.induce C.supp).neighborFinset x).card := Finset.card_map _
        exact le_trans (hmin' x.1) hle
      · have hVle : Fintype.card C.supp ≤ Fintype.card V :=
          @Fintype.card_le_of_injective C.supp V _ _ Subtype.val Subtype.val_injective
        have hinj_sym : Function.Injective (Sym2.map (Subtype.val : C.supp → V)) := by
          intro a b hab
          rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at hab
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        have hEle : (G'.induce C.supp).edgeFinset.card ≤ G'.edgeFinset.card := by
          have hsub : (G'.induce C.supp).edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩ ⊆
              G'.edgeFinset := by
            intro e he
            rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
            induction e₀ using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeFinset] at he₀
              simpa using he₀
          calc (G'.induce C.supp).edgeFinset.card
              = ((G'.induce C.supp).edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩).card :=
                (Finset.card_map _).symm
            _ ≤ G'.edgeFinset.card := Finset.card_le_card hsub
        omega
    obtain ⟨hneU, hconnU, hdegU, hdecU⟩ := hcomp_prop Cu
    obtain ⟨hneV, hconnV, hdegV, hdecV⟩ := hcomp_prop Cv
    by_cases hc4u : IsC4 Gu <;> by_cases hc4v : IsC4 Gv
    · obtain ⟨φu, hinju, hsurju, hφu3, hadju⟩ := isC4_ordered Gu hc4u ⟨u, (Cu.mem_supp_iff u).mpr rfl⟩
      obtain ⟨φv, hinjv, hsurjv, hφv3, hadjv⟩ := isC4_ordered Gv hc4v ⟨v, (Cv.mem_supp_iff v).mpr rfl⟩
      have hdisj_uv : ∀ i j : Fin 4, (φu i).1 ≠ (φv j).1 := by
        intro i j heq
        have h1 : G'.connectedComponentMk (φu i).1 = Cu := (Cu.mem_supp_iff _).mp (φu i).2
        have h2 : G'.connectedComponentMk (φv j).1 = Cv := (Cv.mem_supp_iff _).mp (φv j).2
        exact huv_ne (h1.symm.trans (heq ▸ h2))
      have hinju' : ∀ i j, (φu i).1 = (φu j).1 → i = j := fun i j h => hinju (Subtype.ext h)
      have hinjv' : ∀ i j, (φv i).1 = (φv j).1 → i = j := fun i j h => hinjv (Subtype.ext h)
      have hnd : ([u, (φu 0).1, (φu 1).1, (φu 2).1, v, (φv 0).1, (φv 1).1, (φv 2).1] : List V).Nodup := by
        have hu_eq : u = (φu 3).1 := (congrArg Subtype.val hφu3).symm
        have hv_eq : v = (φv 3).1 := (congrArg Subtype.val hφv3).symm
        rw [hu_eq, hv_eq]
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨fun e => absurd (hinju' 3 0 e) (by decide),
            fun e => absurd (hinju' 3 1 e) (by decide),
            fun e => absurd (hinju' 3 2 e) (by decide),
            hdisj_uv 3 3, hdisj_uv 3 0, hdisj_uv 3 1, hdisj_uv 3 2⟩,
          ⟨fun e => absurd (hinju' 0 1 e) (by decide),
            fun e => absurd (hinju' 0 2 e) (by decide),
            hdisj_uv 0 3, hdisj_uv 0 0, hdisj_uv 0 1, hdisj_uv 0 2⟩,
          ⟨fun e => absurd (hinju' 1 2 e) (by decide),
            hdisj_uv 1 3, hdisj_uv 1 0, hdisj_uv 1 1, hdisj_uv 1 2⟩,
          ⟨hdisj_uv 2 3, hdisj_uv 2 0, hdisj_uv 2 1, hdisj_uv 2 2⟩,
          ⟨fun e => absurd (hinjv' 3 0 e) (by decide),
            fun e => absurd (hinjv' 3 1 e) (by decide),
            fun e => absurd (hinjv' 3 2 e) (by decide)⟩,
          ⟨fun e => absurd (hinjv' 0 1 e) (by decide),
            fun e => absurd (hinjv' 0 2 e) (by decide)⟩,
          fun e => absurd (hinjv' 1 2 e) (by decide)⟩
      have hcov8 : ∀ w : V, w ∈ ({u, (φu 0).1, (φu 1).1, (φu 2).1, v, (φv 0).1, (φv 1).1, (φv 2).1} : Finset V) := by
        intro w
        rcases hcov w with hw | hw
        · have hwC : w ∈ Cu.supp := (Cu.mem_supp_iff w).mpr hw
          obtain ⟨i, hi⟩ := hsurju ⟨w, hwC⟩
          have hwi : w = (φu i).1 := (congrArg Subtype.val hi).symm
          rw [hwi]
          fin_cases i
          · simp
          · simp
          · simp
          · change (φu 3).1 ∈ _; rw [congrArg Subtype.val hφu3]; simp
        · have hwC : w ∈ Cv.supp := (Cv.mem_supp_iff w).mpr hw
          obtain ⟨i, hi⟩ := hsurjv ⟨w, hwC⟩
          have hwi : w = (φv i).1 := (congrArg Subtype.val hi).symm
          rw [hwi]
          fin_cases i
          · simp
          · simp
          · simp
          · change (φv 3).1 ∈ _; rw [congrArg Subtype.val hφv3]; simp
      have hadjuG : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φu i).1 (φu j).1 := fun i j hij =>
        SimpleGraph.deleteEdges_le _ (hadju i j hij)
      have hadjvG : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φv i).1 (φv j).1 := fun i j hij =>
        SimpleGraph.deleteEdges_le _ (hadjv i j hij)
      have hu_eq : u = (φu 3).1 := (congrArg Subtype.val hφu3).symm
      have hv_eq : v = (φv 3).1 := (congrArg Subtype.val hφv3).symm
      exact good_barbell_zero G u (φu 0).1 (φu 1).1 (φu 2).1 v (φv 0).1 (φv 1).1 (φv 2).1
        hnd hcov8
        (hu_eq ▸ hadjuG 3 0 (by simp [stemAdj]))
        (hadjuG 0 1 (by simp [stemAdj]))
        (hadjuG 1 2 (by simp [stemAdj]))
        (hu_eq ▸ hadjuG 2 3 (by simp [stemAdj]))
        (hv_eq ▸ hadjvG 3 0 (by simp [stemAdj]))
        (hadjvG 0 1 (by simp [stemAdj]))
        (hadjvG 1 2 (by simp [stemAdj]))
        (hv_eq ▸ hadjvG 2 3 (by simp [stemAdj]))
        huv
    · have hgoodV : Good Gv := ih' Cv.supp Gv hdecV hconnV hdegV hc4v
      exact good_of_c4_bridge_asym G u v huv huv_ne hcov hc4u hgoodV
    · have hgoodU : Good Gu := ih' Cu.supp Gu hdecU hconnU hdegU hc4u
      have hswap : ({s(v, u)} : Set (Sym2 V)) = {s(u, v)} := by rw [Sym2.eq_swap]
      have huv_ne' : (G.deleteEdges {s(v, u)}).connectedComponentMk v ≠
          (G.deleteEdges {s(v, u)}).connectedComponentMk u := by
        rw [hswap]; exact huv_ne.symm
      have hcov' : ∀ w : V,
          (G.deleteEdges {s(v, u)}).connectedComponentMk w = (G.deleteEdges {s(v, u)}).connectedComponentMk v ∨
          (G.deleteEdges {s(v, u)}).connectedComponentMk w = (G.deleteEdges {s(v, u)}).connectedComponentMk u := by
        rw [hswap]; intro w; exact (hcov w).symm
      have hc4v' : IsC4 ((G.deleteEdges {s(v, u)}).induce ((G.deleteEdges {s(v, u)}).connectedComponentMk v).supp) := by
        rw [hswap]; exact hc4v
      have hgoodU' : Good ((G.deleteEdges {s(v, u)}).induce ((G.deleteEdges {s(v, u)}).connectedComponentMk u).supp) := by
        have hmem : ∀ w, w ∈ ((G.deleteEdges {s(v, u)}).connectedComponentMk u).supp ↔ w ∈ Cu.supp := by
          intro w; simp [Cu, G', hswap]
        refine good_of_equiv
          { toFun := fun x => ⟨x.1, (hmem x.1).mp x.2⟩
            invFun := fun x => ⟨x.1, (hmem x.1).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := by
              intro a b
              change G'.Adj a.1 b.1 ↔ (G.deleteEdges {s(v, u)}).Adj a.1 b.1
              simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact and_congr_right fun _ =>
                not_congr ⟨fun h => h.trans Sym2.eq_swap, fun h => h.trans Sym2.eq_swap⟩ }
          hgoodU
      exact good_of_c4_bridge_asym G v u huv.symm huv_ne' hcov' hc4v' hgoodU'
    · have hgoodU : Good Gu := ih' Cu.supp Gu hdecU hconnU hdegU hc4u
      have hgoodV : Good Gv := ih' Cv.supp Gv hdecV hconnV hdegV hc4v
      exact good_of_mono (SimpleGraph.deleteEdges_le _)
        (good_of_two_components G' u v hcov hgoodU hgoodV)

private lemma good_of_c4_deg4 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Nonempty W]
      [DecidableRel H.Adj] [Fintype H.edgeSet],
      Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
      H.Connected → (∀ w : W, 2 ≤ H.degree w) → ¬ IsC4 H → Good H)
    (u x₁ x₂ x₃ : V) (hnd : ([u, x₁, x₂, x₃] : List V).Nodup)
    (hu4 : 4 ≤ G.degree u)
    (hx1 : G.degree x₁ = 2) (hx2 : G.degree x₂ = 2) (hx3 : G.degree x₃ = 2)
    (hux1 : G.Adj u x₁) (hx12 : G.Adj x₁ x₂) (hx23 : G.Adj x₂ x₃) (hx3u : G.Adj x₃ u) :
    Good G := by
  have hne : u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  let S_sub : Finset V := {x₁, x₂, x₃}
  have hu_not : u ∉ S_sub := by simp [S_sub, hne.1, hne.2.1, hne.2.2.1]
  have hattach : ∀ a ∈ S_sub, ∀ b ∉ S_sub, G.Adj a b → b = u := by
    intro a ha b hb hab
    simp only [S_sub, Finset.mem_insert, Finset.mem_singleton] at ha hb
    push Not at hb
    rcases ha with rfl | rfl | rfl
    · rcases (deg2_pair_neighbors G hx1 hne.2.1 hux1.symm hx12 b).mp hab with rfl | rfl
      · rfl
      · exact absurd rfl hb.2.1
    · rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 b).mp hab with rfl | rfl
      · exact absurd rfl hb.1
      · exact absurd rfl hb.2.2
    · rcases (deg2_pair_neighbors G hx3 hne.2.1.symm hx23.symm hx3u b).mp hab with rfl | rfl
      · exact absurd rfl hb.2.1
      · rfl
  let V' := {z : V | z ∉ S_sub}
  let H := G.induce V'
  haveI : Nonempty V' := ⟨⟨u, hu_not⟩⟩
  have hconnH : H.Connected := connected_induce_cut G hconn S_sub u hu_not hattach
  have hminH : ∀ z : V', 2 ≤ H.degree z := by
    intro z
    by_cases hzu : z.1 = u
    · have hsub : ((G.neighborFinset u).erase x₁).erase x₃ ⊆
          (H.neighborFinset z).map (Function.Embedding.subtype _) := by
        intro w hw
        simp only [Finset.mem_erase, G.mem_neighborFinset] at hw
        have hwx2 : w ≠ x₂ := by
          intro e; subst e
          rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 u).mp hw.2.2.symm with h | h
          · exact hne.1 h
          · exact hne.2.2.1 h
        have hw' : w ∈ V' := by simp [V', S_sub, hw.2.1, hw.1, hwx2]
        exact Finset.mem_map.mpr ⟨⟨w, hw'⟩,
          (H.mem_neighborFinset z ⟨w, hw'⟩).mpr (show G.Adj z.1 w from hzu ▸ hw.2.2), rfl⟩
      have hcard : (((G.neighborFinset u).erase x₁).erase x₃).card = G.degree u - 2 := by
        have hx1m : x₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u x₁).mpr hux1
        have hx3m : x₃ ∈ (G.neighborFinset u).erase x₁ :=
          Finset.mem_erase.mpr ⟨hne.2.2.2.2.1.symm, (G.mem_neighborFinset u x₃).mpr hx3u.symm⟩
        rw [Finset.card_erase_of_mem hx3m, Finset.card_erase_of_mem hx1m,
          G.card_neighborFinset_eq_degree]; omega
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_map, H.card_neighborFinset_eq_degree] at hle
      omega
    · have hsub : G.neighborFinset z.1 ⊆ (H.neighborFinset z).map (Function.Embedding.subtype _) := by
        intro w hw
        have hw' : w ∈ V' := by
          intro hwS
          exact hzu (hattach w hwS z.1 z.2 ((G.mem_neighborFinset z.1 w).mp hw).symm)
        exact Finset.mem_map.mpr ⟨⟨w, hw'⟩,
          (H.mem_neighborFinset z ⟨w, hw'⟩).mpr ((G.mem_neighborFinset z.1 w).mp hw), rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hle
      exact le_trans (hmin z.1) hle
  have hdecH : Fintype.card V' + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
    have hinj : Function.Injective (Subtype.val : V' → V) := Subtype.val_injective
    have hVle : Fintype.card V' ≤ Fintype.card V :=
      @Fintype.card_le_of_injective V' V _ _ Subtype.val hinj
    have hVne : Fintype.card V' ≠ Fintype.card V := by
      intro heq
      have hsurj := (@Fintype.bijective_iff_injective_and_card V' V _ _ Subtype.val).mpr
        ⟨hinj, heq⟩ |>.2
      obtain ⟨⟨y, hy⟩, hy1⟩ := hsurj x₁
      exact hy (by change y ∈ S_sub; rw [show y = x₁ from hy1]; simp [S_sub])
    have hinj_sym : Function.Injective (Sym2.map (Subtype.val : V' → V)) := by
      intro a b hab
      rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hEle : H.edgeFinset.card ≤ G.edgeFinset.card := by
      have hsub : H.edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩ ⊆ G.edgeFinset := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
          exact he₀
      calc H.edgeFinset.card
          = (H.edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩).card := (Finset.card_map _).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    omega
  by_cases hc4H : IsC4 H
  · obtain ⟨φ, hinj, hsurj, hφ3, hadjH⟩ := isC4_ordered H hc4H ⟨u, hu_not⟩
    have hne_φ : ∀ i j : Fin 4, i ≠ j → (φ i).1 ≠ (φ j).1 := fun i j hij e => hij (hinj (Subtype.ext e))
    have hnotS : ∀ i : Fin 4, (φ i).1 ≠ x₁ ∧ (φ i).1 ≠ x₂ ∧ (φ i).1 ≠ x₃ := by
      intro i
      have hmem := (φ i).2
      simp only [V', S_sub, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
    have hnd7 : ([u, x₁, x₂, x₃, (φ 0).1, (φ 1).1, (φ 2).1] : List V).Nodup := by
      have hu_eq : u = (φ 3).1 := (congrArg Subtype.val hφ3).symm
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨hne.1, hne.2.1, hne.2.2.1, hu_eq ▸ hne_φ 3 0 (by decide),
          hu_eq ▸ hne_φ 3 1 (by decide), hu_eq ▸ hne_φ 3 2 (by decide)⟩,
        ⟨hne.2.2.2.1, hne.2.2.2.2.1, (hnotS 0).1.symm, (hnotS 1).1.symm, (hnotS 2).1.symm⟩,
        ⟨hne.2.2.2.2.2, (hnotS 0).2.1.symm, (hnotS 1).2.1.symm, (hnotS 2).2.1.symm⟩,
        ⟨(hnotS 0).2.2.symm, (hnotS 1).2.2.symm, (hnotS 2).2.2.symm⟩,
        ⟨hne_φ 0 1 (by decide), hne_φ 0 2 (by decide)⟩,
        hne_φ 1 2 (by decide)⟩
    have hcov7 : ∀ w : V, w ∈ ({u, x₁, x₂, x₃, (φ 0).1, (φ 1).1, (φ 2).1} : Finset V) := by
      intro w
      by_cases hw : w ∈ S_sub
      · simp only [S_sub, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp
      · obtain ⟨i, hi⟩ := hsurj ⟨w, hw⟩
        have hwi : w = (φ i).1 := (congrArg Subtype.val hi).symm
        rw [hwi]
        fin_cases i
        · simp
        · simp
        · simp
        · change (φ 3).1 ∈ _; rw [congrArg Subtype.val hφ3]; simp
    have hu_eq : u = (φ 3).1 := (congrArg Subtype.val hφ3).symm
    exact good_bowtie_C4 G u x₁ x₂ x₃ (φ 0).1 (φ 1).1 (φ 2).1 hnd7 hcov7
      hux1 hx12 hx23 hx3u
      (hu_eq ▸ hadjH 3 0 (by simp [stemAdj]))
      (hadjH 0 1 (by simp [stemAdj]))
      (hadjH 1 2 (by simp [stemAdj]))
      (hu_eq ▸ hadjH 2 3 (by simp [stemAdj]))
  · have hgoodH : Good H := ih' V' H hdecH hconnH hminH hc4H
    exact good_of_attachment G S_sub u hu_not hattach hgoodH
      (cut_C4_attachment G u x₁ x₂ x₃ hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
        hux1 hx12 hx23 hx3u)

private lemma good_of_c4_deg3_stem {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Nonempty W]
      [DecidableRel H.Adj] [Fintype H.edgeSet],
      Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
      H.Connected → (∀ w : W, 2 ≤ H.degree w) → ¬ IsC4 H → Good H)
    (r' : ℕ) (φ : Fin (r' + 5) → V) (v : V)
    (hinj : Function.Injective φ)
    (hadj_φ : ∀ i j : Fin (r' + 5), stemAdj (r' + 1) i j → G.Adj (φ i) (φ j))
    (hdeg3_u : G.degree (φ ⟨3, by omega⟩) = 3)
    (hdeg2_i : ∀ i : Fin (r' + 5), i.1 ≠ 3 → G.degree (φ i) = 2)
    (hv3 : 3 ≤ G.degree v) (hv_not : v ∉ Set.range φ)
    (hvx : G.Adj v (φ ⟨r' + 4, by omega⟩)) : Good G := by
  let S_sub : Finset V := Finset.univ.image φ
  have hv_mem : v ∉ S_sub := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hv_not ⟨i, hi⟩
  have hattach_full : ∀ (i : Fin (r' + 5)) (b : V),
      b ∉ Set.range φ → G.Adj (φ i) b → i.1 = r' + 4 ∧ b = v := by
    intro i b hb_not hab
    by_cases hi3 : i.1 = 3
    · have hi_eq : i = ⟨3, by omega⟩ := Fin.ext hi3
      rw [hi_eq] at hab
      have hsub3 : ({φ ⟨0, by omega⟩, φ ⟨2, by omega⟩, φ ⟨4, by omega⟩} : Finset V) ⊆
          G.neighborFinset (φ ⟨3, by omega⟩) := by
        intro z hz
        rw [G.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hadj_φ ⟨3, by omega⟩ ⟨0, by omega⟩ (by simp [stemAdj])
        · exact hadj_φ ⟨3, by omega⟩ ⟨2, by omega⟩ (by simp [stemAdj])
        · exact hadj_φ ⟨3, by omega⟩ ⟨4, by omega⟩ (by simp [stemAdj])
      have hcard3 : (G.neighborFinset (φ ⟨3, by omega⟩)).card ≤
          ({φ ⟨0, by omega⟩, φ ⟨2, by omega⟩, φ ⟨4, by omega⟩} : Finset V).card := by
        have h02 : φ ⟨0, by omega⟩ ≠ φ ⟨2, by omega⟩ := fun e => by simpa using congrArg Fin.val (hinj e)
        have h04 : φ ⟨0, by omega⟩ ≠ φ ⟨4, by omega⟩ := fun e => by simpa using congrArg Fin.val (hinj e)
        have h24 : φ ⟨2, by omega⟩ ≠ φ ⟨4, by omega⟩ := fun e => by simpa using congrArg Fin.val (hinj e)
        rw [Finset.card_insert_of_notMem (fun hm => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h <;> [exact h02 h; exact h04 h]),
          Finset.card_pair h24, G.card_neighborFinset_eq_degree, hdeg3_u]
      have heq3 := Finset.eq_of_subset_of_card_le hsub3 hcard3
      have hbm : b ∈ G.neighborFinset (φ ⟨3, by omega⟩) := (G.mem_neighborFinset _ _).mpr hab
      rw [← heq3] at hbm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
      exfalso; apply hb_not
      rcases hbm with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · have hi2 : G.degree (φ i) = 2 := hdeg2_i i hi3
      by_cases hilast : i.1 = r' + 4
      · have hi_eq : i = ⟨r' + 4, by omega⟩ := Fin.ext hilast
        rw [hi_eq] at hab
        have hprv : φ ⟨r' + 3, by omega⟩ ≠ v := fun e => hv_not ⟨⟨r' + 3, by omega⟩, e⟩
        have hap : G.Adj (φ ⟨r' + 4, by omega⟩) (φ ⟨r' + 3, by omega⟩) :=
          hadj_φ ⟨r' + 4, by omega⟩ ⟨r' + 3, by omega⟩ (by simp [stemAdj])
        rcases (deg2_pair_neighbors G hi2 (by rw [hi_eq] at hprv; exact hprv)
          (by rw [hi_eq]; exact hap) (by rw [hi_eq]; exact hvx.symm) b).mp
          (by rw [hi_eq]; exact hab) with rfl | rfl
        · exact absurd ⟨⟨r' + 3, by omega⟩, rfl⟩ hb_not
        · exact ⟨hilast, rfl⟩
      · exfalso; apply hb_not
        have htwo : ∃ j₁ j₂ : Fin (r' + 5), j₁ ≠ j₂ ∧ G.Adj (φ i) (φ j₁) ∧ G.Adj (φ i) (φ j₂) := by
          rcases Nat.lt_trichotomy i.1 1 with h0 | h1 | hgt1
          · have hi0 : i.1 = 0 := by omega
            refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
            · exact hadj_φ i ⟨3, by omega⟩ (by simp [stemAdj, hi0])
            · exact hadj_φ i ⟨1, by omega⟩ (by simp [stemAdj, hi0])
          · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
            · exact hadj_φ i ⟨0, by omega⟩ (by simp [stemAdj, h1])
            · exact hadj_φ i ⟨2, by omega⟩ (by simp [stemAdj, h1])
          · by_cases h2 : i.1 = 2
            · refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
              · exact hadj_φ i ⟨1, by omega⟩ (by simp [stemAdj, h2])
              · exact hadj_φ i ⟨3, by omega⟩ (by simp [stemAdj, h2])
            · refine ⟨⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
              · exact hadj_φ i ⟨i.1 - 1, by omega⟩ (by
                  right; right; right; right; right; right; right; right; right
                  simp [show 3 ≤ i.1 - 1 by omega]; omega)
              · exact hadj_φ i ⟨i.1 + 1, by omega⟩ (by
                  right; right; right; right; right; right; right; right; left
                  simp [show 3 ≤ i.1 by omega])
        rcases htwo with ⟨j₁, j₂, hj12, hadj1, hadj2⟩
        rcases (deg2_pair_neighbors G hi2 (fun e => hj12 (hinj e)) hadj1 hadj2 b).mp hab with rfl | rfl <;>
          exact ⟨_, rfl⟩
  have hattach : ∀ a ∈ S_sub, ∀ b ∉ S_sub, G.Adj a b → b = v := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    have hb_not : b ∉ Set.range φ := fun ⟨j, hj⟩ =>
      hb (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    exact (hattach_full i b hb_not hab).2
  let V' := {z : V | z ∉ S_sub}
  let H := G.induce V'
  haveI : Nonempty V' := ⟨⟨v, hv_mem⟩⟩
  have hconnH : H.Connected := connected_induce_cut G hconn S_sub v hv_mem hattach
  have hminH : ∀ z : V', 2 ≤ H.degree z := by
    intro z
    by_cases hzv : z.1 = v
    · have hsub : (G.neighborFinset v).erase (φ ⟨r' + 4, by omega⟩) ⊆
          (H.neighborFinset z).map (Function.Embedding.subtype _) := by
        intro w hw
        rw [Finset.mem_erase, G.mem_neighborFinset] at hw
        have hw' : w ∈ V' := by
          intro hwS
          rcases Finset.mem_image.mp hwS with ⟨i, _, rfl⟩
          have hi_eq := (hattach_full i v hv_not hw.2.symm).1
          exact hw.1 (congrArg φ (Fin.ext hi_eq))
        exact Finset.mem_map.mpr ⟨⟨w, hw'⟩,
          (H.mem_neighborFinset z ⟨w, hw'⟩).mpr (show G.Adj z.1 w from hzv ▸ hw.2), rfl⟩
      have hcard : ((G.neighborFinset v).erase (φ ⟨r' + 4, by omega⟩)).card = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v _).mpr hvx),
          G.card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_map, H.card_neighborFinset_eq_degree] at hle
      omega
    · have hsub : G.neighborFinset z.1 ⊆ (H.neighborFinset z).map (Function.Embedding.subtype _) := by
        intro w hw
        have hw' : w ∈ V' := by
          intro hwS
          exact hzv (hattach w hwS z.1 z.2 ((G.mem_neighborFinset z.1 w).mp hw).symm)
        exact Finset.mem_map.mpr ⟨⟨w, hw'⟩,
          (H.mem_neighborFinset z ⟨w, hw'⟩).mpr ((G.mem_neighborFinset z.1 w).mp hw), rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hle
      exact le_trans (hmin z.1) hle
  have hdecH : Fintype.card V' + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
    have hinjV : Function.Injective (Subtype.val : V' → V) := Subtype.val_injective
    have hVle : Fintype.card V' ≤ Fintype.card V :=
      @Fintype.card_le_of_injective V' V _ _ Subtype.val hinjV
    have hVne : Fintype.card V' ≠ Fintype.card V := by
      intro heq
      have hsurj := (@Fintype.bijective_iff_injective_and_card V' V _ _ Subtype.val).mpr
        ⟨hinjV, heq⟩ |>.2
      obtain ⟨⟨y, hy⟩, hy0⟩ := hsurj (φ ⟨0, by omega⟩)
      exact hy (by
        change y ∈ S_sub
        rw [show y = φ ⟨0, by omega⟩ from hy0]
        exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hinj_sym : Function.Injective (Sym2.map (Subtype.val : V' → V)) := by
      intro a b hab
      rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at hab
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hEle : H.edgeFinset.card ≤ G.edgeFinset.card := by
      have hsub : H.edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩ ⊆ G.edgeFinset := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
          exact he₀
      calc H.edgeFinset.card
          = (H.edgeFinset.map ⟨Sym2.map Subtype.val, hinj_sym⟩).card := (Finset.card_map _).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    omega
  by_cases hc4H : IsC4 H
  · obtain ⟨φ₁₀, hinj₁₀, hsurj₁₀, hφ3, hadj₁₀⟩ := isC4_ordered H hc4H ⟨v, hv_mem⟩
    let φ₁ : Fin 4 → V := fun i => (φ₁₀ i).1
    let w₁ : V := φ ⟨r' + 4, by omega⟩
    let φ₂ : Fin (r' + 4) → V := fun j => φ ⟨j.1, by omega⟩
    have hdisj₁₂ : ∀ i j, φ₁ i ≠ φ₂ j := by
      intro i j heq
      exact (φ₁₀ i).2 (by
        change φ₁ i ∈ S_sub; rw [heq]
        exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hdisj₁w : ∀ i, φ₁ i ≠ w₁ := by
      intro i heq
      exact (φ₁₀ i).2 (by
        change φ₁ i ∈ S_sub; rw [heq]
        exact Finset.mem_image.mpr ⟨⟨r' + 4, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hdisj₂w : ∀ j, φ₂ j ≠ w₁ := fun j heq => by
      have := hinj heq
      simp only [Fin.mk.injEq] at this
      omega
    have hinj₁ : Function.Injective φ₁ := fun i j h => hinj₁₀ (Subtype.ext h)
    have hinj₂ : Function.Injective φ₂ := fun i j h => by
      have := hinj h; exact Fin.ext (Fin.mk.inj this)
    have hcov : ∀ w : V, w = w₁ ∨ (∃ i, φ₁ i = w) ∨ (∃ j, φ₂ j = w) := by
      intro w
      by_cases hw : w ∈ S_sub
      · rcases Finset.mem_image.mp hw with ⟨⟨k, hk⟩, _, rfl⟩
        by_cases hklast : k = r' + 4
        · left; exact congrArg φ (Fin.ext hklast)
        · right; right; exact ⟨⟨k, by omega⟩, rfl⟩
      · right; left
        obtain ⟨i, hi⟩ := hsurj₁₀ ⟨w, hw⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have hadj₁ : ∀ i j : Fin 4, stemAdj 0 i j → G.Adj (φ₁ i) (φ₁ j) := fun i j hij =>
      hadj₁₀ i j hij
    have hadj₂ : ∀ i j : Fin (r' + 4), stemAdj r' i j → G.Adj (φ₂ i) (φ₂ j) := fun i j hij =>
      hadj_φ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by simpa [stemAdj] using hij)
    have hbridge₁ : G.Adj (φ₁ 3) w₁ := by
      dsimp [φ₁]
      rw [show (φ₁₀ 3).1 = v from congrArg Subtype.val hφ3]
      exact hvx
    have hbridge₂ : G.Adj (φ₂ ⟨r' + 3, by omega⟩) w₁ :=
      hadj_φ ⟨r' + 3, by omega⟩ ⟨r' + 4, by omega⟩ (by simp [stemAdj])
    exact good_barbell_pos G r' φ₁ w₁ φ₂ hdisj₁₂ hdisj₁w hdisj₂w hinj₁ hinj₂ hcov
      hadj₁ hadj₂ hbridge₁ hbridge₂
  · have hgoodH : Good H := ih' V' H hdecH hconnH hminH hc4H
    apply good_of_attachment G S_sub v hv_mem hattach hgoodH
    intro wt hwt
    exact pendant_C4_stem_attachment G (r' + 1) φ hinj hadj_φ v hv_not hvx wt hwt

private lemma good_of_c4_deg3 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Nonempty W]
      [DecidableRel H.Adj] [Fintype H.edgeSet],
      Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card →
      H.Connected → (∀ w : W, 2 ≤ H.degree w) → ¬ IsC4 H → Good H)
    (hindep : ∀ u v : V, G.Adj u v → G.degree u = 2 ∨ G.degree v = 2)
    (h4 : ¬ ∃ u x₁ x₂ x₃ x₄ w : V, ([u, x₁, x₂, x₃, x₄, w] : List V).Nodup ∧
      G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧ G.degree x₄ = 2 ∧
      G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ w)
    (u x₁ x₂ x₃ : V) (hnd : ([u, x₁, x₂, x₃] : List V).Nodup)
    (hu_eq3 : G.degree u = 3)
    (hx1 : G.degree x₁ = 2) (hx2 : G.degree x₂ = 2) (hx3 : G.degree x₃ = 2)
    (hux1 : G.Adj u x₁) (hx12 : G.Adj x₁ x₂) (hx23 : G.Adj x₂ x₃) (hx3u : G.Adj x₃ u) :
    Good G := by
  have hne : u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    tauto
  have hx1m : x₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u x₁).mpr hux1
  have hx3m : x₃ ∈ (G.neighborFinset u).erase x₁ :=
    Finset.mem_erase.mpr ⟨hne.2.2.2.2.1.symm, (G.mem_neighborFinset u x₃).mpr hx3u.symm⟩
  have hcard_w0 : (((G.neighborFinset u).erase x₁).erase x₃).card = 1 := by
    rw [Finset.card_erase_of_mem hx3m, Finset.card_erase_of_mem hx1m,
      G.card_neighborFinset_eq_degree, hu_eq3]
  obtain ⟨w₀, hw₀m⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset u).erase x₁).erase x₃).card)
  simp only [Finset.mem_erase, G.mem_neighborFinset] at hw₀m
  rcases hw₀m with ⟨hw₀x3, hw₀x1, huw₀⟩
  have hw₀u : w₀ ≠ u := (G.ne_of_adj huw₀).symm
  have hw₀x2 : w₀ ≠ x₂ := fun e => by
    rw [e] at huw₀
    rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 u).mp huw₀.symm with h | h
    · exact hne.1 h
    · exact hne.2.2.1 h
  have hw₀_deg : G.degree w₀ = 2 := by
    rcases hindep u w₀ huw₀ with h | h <;> [omega; exact h]
  obtain ⟨w₁, hw₀w₁, hw₁_neu⟩ := deg2_other_neighbor G hw₀_deg huw₀
  have hw₁_notC4 : w₁ ≠ x₁ ∧ w₁ ≠ x₂ ∧ w₁ ≠ x₃ := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [e] at hw₀w₁
      rcases (deg2_pair_neighbors G hx1 hne.2.1 hux1.symm hx12 w₀).mp hw₀w₁.symm with h | h
      · exact hw₀u h
      · exact hw₀x2 h
    · rw [e] at hw₀w₁
      rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 w₀).mp hw₀w₁.symm with h | h
      · exact hw₀x1 h
      · exact hw₀x3 h
    · rw [e] at hw₀w₁
      rcases (deg2_pair_neighbors G hx3 hne.2.1.symm hx23.symm hx3u w₀).mp hw₀w₁.symm with h | h
      · exact hw₀x2 h
      · exact hw₀u h
  by_cases hw₁_3 : 3 ≤ G.degree w₁
  · let φ : Fin 5 → V := ![x₁, x₂, x₃, u, w₀]
    have hinj : Function.Injective φ := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [φ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
          hw₀x1, hw₀x2, hw₀x3, hw₀u, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm,
          hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm,
          hw₀x1.symm, hw₀x2.symm, hw₀x3.symm, hw₀u.symm] at h ⊢
    have hadj_φ : ∀ i j : Fin 5, stemAdj 1 i j → G.Adj (φ i) (φ j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;>
        simp [φ, hux1, hux1.symm, hx12, hx12.symm, hx23, hx23.symm, hx3u, hx3u.symm,
          huw₀, huw₀.symm]
    have hv_not : w₁ ∉ Set.range φ := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hw₁_notC4.1 hi.symm
      · exact hw₁_notC4.2.1 hi.symm
      · exact hw₁_notC4.2.2 hi.symm
      · exact hw₁_neu hi.symm
      · exact G.ne_of_adj hw₀w₁ hi
    exact good_of_c4_deg3_stem G hconn hmin ih' 0 φ w₁ hinj hadj_φ hu_eq3
      (fun i hi => by
        fin_cases i
        · exact hx1
        · exact hx2
        · exact hx3
        · exact absurd rfl hi
        · exact hw₀_deg)
      hw₁_3 hv_not hw₀w₁.symm
  · have hw₁_deg : G.degree w₁ = 2 := by have := hmin w₁; omega
    obtain ⟨w₂, hw₁w₂, hw₂_new0⟩ := deg2_other_neighbor G hw₁_deg hw₀w₁
    have hw₂_neu : w₂ ≠ u := fun e => by
      rw [e] at hw₁w₂
      have hnb_u : ∀ z, G.Adj u z ↔ z = x₁ ∨ z = x₃ ∨ z = w₀ := by
        have hsub : {x₁, x₃, w₀} ⊆ G.neighborFinset u := by
          intro z hz; rw [G.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> [exact hux1; exact hx3u.symm; exact huw₀]
        have hcard : (G.neighborFinset u).card ≤ ({x₁, x₃, w₀} : Finset V).card := by
          rw [Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.1, hw₀x1.symm]),
            Finset.card_pair hw₀x3.symm, G.card_neighborFinset_eq_degree, hu_eq3]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard
        intro z; rw [← G.mem_neighborFinset, ← heq]; simp
      rcases (hnb_u w₁).mp hw₁w₂.symm with rfl | rfl | rfl
      · exact hw₁_notC4.1 rfl
      · exact hw₁_notC4.2.2 rfl
      · exact G.ne_of_adj hw₀w₁ rfl
    have hw₂_notC4 : w₂ ≠ x₁ ∧ w₂ ≠ x₂ ∧ w₂ ≠ x₃ := by
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [e] at hw₁w₂
        rcases (deg2_pair_neighbors G hx1 hne.2.1 hux1.symm hx12 w₁).mp hw₁w₂.symm with rfl | rfl
        · exact hw₁_neu rfl
        · exact hw₁_notC4.2.1 rfl
      · rw [e] at hw₁w₂
        rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 w₁).mp hw₁w₂.symm with rfl | rfl
        · exact hw₁_notC4.1 rfl
        · exact hw₁_notC4.2.2 rfl
      · rw [e] at hw₁w₂
        rcases (deg2_pair_neighbors G hx3 hne.2.1.symm hx23.symm hx3u w₁).mp hw₁w₂.symm with rfl | rfl
        · exact hw₁_notC4.2.1 rfl
        · exact hw₁_neu rfl
    by_cases hw₂_3 : 3 ≤ G.degree w₂
    · let φ : Fin 6 → V := ![x₁, x₂, x₃, u, w₀, w₁]
      have hinj : Function.Injective φ := by
        intro i j h
        fin_cases i <;> fin_cases j <;>
          simp [φ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
            hw₀x1, hw₀x2, hw₀x3, hw₀u, hw₁_notC4.1, hw₁_notC4.2.1, hw₁_notC4.2.2, hw₁_neu,
            G.ne_of_adj hw₀w₁, (G.ne_of_adj hw₀w₁).symm,
            hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm,
            hne.2.2.2.2.2.symm, hw₀x1.symm, hw₀x2.symm, hw₀x3.symm, hw₀u.symm,
            hw₁_notC4.1.symm, hw₁_notC4.2.1.symm, hw₁_notC4.2.2.symm, hw₁_neu.symm] at h ⊢
      have hadj_φ : ∀ i j : Fin 6, stemAdj 2 i j → G.Adj (φ i) (φ j) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;>
          simp [φ, hux1, hux1.symm, hx12, hx12.symm, hx23, hx23.symm, hx3u, hx3u.symm,
            huw₀, huw₀.symm, hw₀w₁, hw₀w₁.symm]
      have hv_not : w₂ ∉ Set.range φ := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hw₂_notC4.1 hi.symm
        · exact hw₂_notC4.2.1 hi.symm
        · exact hw₂_notC4.2.2 hi.symm
        · exact hw₂_neu hi.symm
        · exact hw₂_new0 hi.symm
        · exact G.ne_of_adj hw₁w₂ hi
      exact good_of_c4_deg3_stem G hconn hmin ih' 1 φ w₂ hinj hadj_φ hu_eq3
        (fun i hi => by
          fin_cases i
          · exact hx1
          · exact hx2
          · exact hx3
          · exact absurd rfl hi
          · exact hw₀_deg
          · exact hw₁_deg)
        hw₂_3 hv_not hw₁w₂.symm
    · have hw₂_deg : G.degree w₂ = 2 := by have := hmin w₂; omega
      obtain ⟨w₃, hw₂w₃, hw₃_new1⟩ := deg2_other_neighbor G hw₂_deg hw₁w₂
      have hw₃_new0 : w₃ ≠ w₀ := fun e => by
        rw [e] at hw₂w₃
        rcases (deg2_pair_neighbors G hw₀_deg hw₁_neu.symm huw₀.symm hw₀w₁ w₂).mp hw₂w₃.symm with rfl | rfl
        · exact hw₂_neu rfl
        · exact G.ne_of_adj hw₁w₂ rfl
      have hw₃_neu : w₃ ≠ u := fun e => by
        rw [e] at hw₂w₃
        have hnb_u : ∀ z, G.Adj u z ↔ z = x₁ ∨ z = x₃ ∨ z = w₀ := by
          have hsub : {x₁, x₃, w₀} ⊆ G.neighborFinset u := by
            intro z hz; rw [G.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> [exact hux1; exact hx3u.symm; exact huw₀]
          have hcard : (G.neighborFinset u).card ≤ ({x₁, x₃, w₀} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.1, hw₀x1.symm]),
              Finset.card_pair hw₀x3.symm, G.card_neighborFinset_eq_degree, hu_eq3]
          have heq := Finset.eq_of_subset_of_card_le hsub hcard
          intro z; rw [← G.mem_neighborFinset, ← heq]; simp
        rcases (hnb_u w₂).mp hw₂w₃.symm with rfl | rfl | rfl
        · exact hw₂_notC4.1 rfl
        · exact hw₂_notC4.2.2 rfl
        · exact hw₂_new0 rfl
      have hw₃_notC4 : w₃ ≠ x₁ ∧ w₃ ≠ x₂ ∧ w₃ ≠ x₃ := by
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
        · rw [e] at hw₂w₃
          rcases (deg2_pair_neighbors G hx1 hne.2.1 hux1.symm hx12 w₂).mp hw₂w₃.symm with rfl | rfl
          · exact hw₂_neu rfl
          · exact hw₂_notC4.2.1 rfl
        · rw [e] at hw₂w₃
          rcases (deg2_pair_neighbors G hx2 hne.2.2.2.2.1 hx12.symm hx23 w₂).mp hw₂w₃.symm with rfl | rfl
          · exact hw₂_notC4.1 rfl
          · exact hw₂_notC4.2.2 rfl
        · rw [e] at hw₂w₃
          rcases (deg2_pair_neighbors G hx3 hne.2.1.symm hx23.symm hx3u w₂).mp hw₂w₃.symm with rfl | rfl
          · exact hw₂_notC4.2.1 rfl
          · exact hw₂_neu rfl
      by_cases hw₃_3 : 3 ≤ G.degree w₃
      · let φ : Fin 7 → V := ![x₁, x₂, x₃, u, w₀, w₁, w₂]
        have hinj : Function.Injective φ := by
          intro i j h
          fin_cases i <;> fin_cases j <;>
            simp [φ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2,
              hw₀x1, hw₀x2, hw₀x3, hw₀u, hw₁_notC4.1, hw₁_notC4.2.1, hw₁_notC4.2.2, hw₁_neu,
              hw₂_notC4.1, hw₂_notC4.2.1, hw₂_notC4.2.2, hw₂_neu, hw₂_new0,
              G.ne_of_adj hw₀w₁, (G.ne_of_adj hw₀w₁).symm,
              G.ne_of_adj hw₁w₂, (G.ne_of_adj hw₁w₂).symm,
              hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, hne.2.2.2.2.1.symm,
              hne.2.2.2.2.2.symm, hw₀x1.symm, hw₀x2.symm, hw₀x3.symm, hw₀u.symm,
              hw₁_notC4.1.symm, hw₁_notC4.2.1.symm, hw₁_notC4.2.2.symm, hw₁_neu.symm,
              hw₂_notC4.1.symm, hw₂_notC4.2.1.symm, hw₂_notC4.2.2.symm, hw₂_neu.symm,
              hw₂_new0.symm] at h ⊢
        have hadj_φ : ∀ i j : Fin 7, stemAdj 3 i j → G.Adj (φ i) (φ j) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [stemAdj] at hij <;>
            simp [φ, hux1, hux1.symm, hx12, hx12.symm, hx23, hx23.symm, hx3u, hx3u.symm,
              huw₀, huw₀.symm, hw₀w₁, hw₀w₁.symm, hw₁w₂, hw₁w₂.symm]
        have hv_not : w₃ ∉ Set.range φ := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hw₃_notC4.1 hi.symm
          · exact hw₃_notC4.2.1 hi.symm
          · exact hw₃_notC4.2.2 hi.symm
          · exact hw₃_neu hi.symm
          · exact hw₃_new0 hi.symm
          · exact hw₃_new1 hi.symm
          · exact G.ne_of_adj hw₂w₃ hi
        exact good_of_c4_deg3_stem G hconn hmin ih' 2 φ w₃ hinj hadj_φ hu_eq3
          (fun i hi => by
            fin_cases i
            · exact hx1
            · exact hx2
            · exact hx3
            · exact absurd rfl hi
            · exact hw₀_deg
            · exact hw₁_deg
            · exact hw₂_deg)
          hw₃_3 hv_not hw₂w₃.symm
      · exfalso; apply h4
        have hw₃_deg : G.degree w₃ = 2 := by have := hmin w₃; omega
        obtain ⟨w₄, hw₃w₄, hw₄_new2⟩ := deg2_other_neighbor G hw₃_deg hw₂w₃
        have hw₄_new1 : w₄ ≠ w₁ := fun e => by
          rw [e] at hw₃w₄
          rcases (deg2_pair_neighbors G hw₁_deg hw₂_new0.symm hw₀w₁.symm hw₁w₂ w₃).mp hw₃w₄.symm with rfl | rfl
          · exact hw₃_new0 rfl
          · exact G.ne_of_adj hw₂w₃ rfl
        have hw₄_new0 : w₄ ≠ w₀ := fun e => by
          rw [e] at hw₃w₄
          rcases (deg2_pair_neighbors G hw₀_deg hw₁_neu.symm huw₀.symm hw₀w₁ w₃).mp hw₃w₄.symm with rfl | rfl
          · exact hw₃_neu rfl
          · exact hw₃_new1 rfl
        have hw₄_neu : w₄ ≠ u := fun e => by
          rw [e] at hw₃w₄
          have hnb_u : ∀ z, G.Adj u z ↔ z = x₁ ∨ z = x₃ ∨ z = w₀ := by
            have hsub : {x₁, x₃, w₀} ⊆ G.neighborFinset u := by
              intro z hz; rw [G.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> [exact hux1; exact hx3u.symm; exact huw₀]
            have hcard : (G.neighborFinset u).card ≤ ({x₁, x₃, w₀} : Finset V).card := by
              rw [Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.1, hw₀x1.symm]),
                Finset.card_pair hw₀x3.symm, G.card_neighborFinset_eq_degree, hu_eq3]
            have heq := Finset.eq_of_subset_of_card_le hsub hcard
            intro z; rw [← G.mem_neighborFinset, ← heq]; simp
          rcases (hnb_u w₃).mp hw₃w₄.symm with rfl | rfl | rfl
          · exact hw₃_notC4.1 rfl
          · exact hw₃_notC4.2.2 rfl
          · exact hw₃_new0 rfl
        refine ⟨u, w₀, w₁, w₂, w₃, w₄, ?_, hw₀_deg, hw₁_deg, hw₂_deg, hw₃_deg,
          huw₀, hw₀w₁, hw₁w₂, hw₂w₃, hw₃w₄⟩
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hw₀u.symm, hw₁_neu.symm, hw₂_neu.symm, hw₃_neu.symm, hw₄_neu.symm⟩,
          ⟨G.ne_of_adj hw₀w₁, hw₂_new0.symm, hw₃_new0.symm, hw₄_new0.symm⟩,
          ⟨G.ne_of_adj hw₁w₂, hw₃_new1.symm, hw₄_new1.symm⟩,
          ⟨G.ne_of_adj hw₂w₃, hw₄_new2.symm⟩, G.ne_of_adj hw₃w₄⟩

private lemma good_of_K2d_case {V : Type} [Fintype V] (G : SimpleGraph V)
    (h3 : ∃ a : V, 3 ≤ G.degree a)
    (hindep : ∀ u v : V, G.Adj u v → G.degree u = 2 ∨ G.degree v = 2)
    (u v : V) (huv : u ≠ v)
    (hcov : ∀ w : V, w = u ∨ w = v ∨ (G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w)) :
    Good G := by
  have hnot_adj : ¬ G.Adj u v := by
    intro hadj_uv
    obtain ⟨a, ha3⟩ := h3
    rcases hcov a with hau | hav | ⟨ha2, _⟩
    · rw [hau] at ha3
      rcases hindep u v hadj_uv with h | hv2
      · omega
      · have hsub2 : (G.neighborFinset u).erase v ⊆ (G.neighborFinset v).erase u := by
          intro w hw
          rw [Finset.mem_erase, G.mem_neighborFinset] at hw ⊢
          rcases hcov w with hwu | hwv | ⟨_, _, hvw⟩
          · rw [hwu] at hw; exact absurd hw.2 (G.loopless.irrefl u)
          · exact absurd hwv hw.1
          · exact ⟨fun h => by rw [h] at hw; exact G.loopless.irrefl u hw.2, hvw⟩
        have hle3 := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj_uv),
          Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr hadj_uv.symm),
          G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hv2] at hle3
        omega
    · rw [hav] at ha3
      rcases hindep u v hadj_uv with hu2 | h
      · have hsub2 : (G.neighborFinset v).erase u ⊆ (G.neighborFinset u).erase v := by
          intro w hw
          rw [Finset.mem_erase, G.mem_neighborFinset] at hw ⊢
          rcases hcov w with hwu | hwv | ⟨_, huw, _⟩
          · exact absurd hwu hw.1
          · rw [hwv] at hw; exact absurd hw.2 (G.loopless.irrefl v)
          · exact ⟨fun h => by rw [h] at hw; exact G.loopless.irrefl v hw.2, huw⟩
        have hle3 := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr hadj_uv.symm),
          Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj_uv),
          G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hu2] at hle3
        omega
      · omega
    · omega
  have hB3 : 3 ≤ (Finset.univ \ ({u, v} : Finset V)).card := by
    obtain ⟨a, ha3⟩ := h3
    have hsub : G.neighborFinset a ⊆ Finset.univ \ ({u, v} : Finset V) := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      rcases hcov a with hau | hav | ⟨ha2, _⟩
      · rw [hau] at hw
        rcases hcov w with hwu | hwv | ⟨_, huw, hvw⟩
        · rw [hwu] at hw; exact absurd hw (G.loopless.irrefl u)
        · rw [hwv] at hw; exact absurd hw hnot_adj
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          exact ⟨fun e => by rw [e] at huw; exact G.loopless.irrefl u huw,
            fun e => by rw [e] at hvw; exact G.loopless.irrefl v hvw⟩
      · rw [hav] at hw
        rcases hcov w with hwu | hwv | ⟨_, huw, hvw⟩
        · rw [hwu] at hw; exact absurd hw.symm hnot_adj
        · rw [hwv] at hw; exact absurd hw (G.loopless.irrefl v)
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          exact ⟨fun e => by rw [e] at huw; exact G.loopless.irrefl u huw,
            fun e => by rw [e] at hvw; exact G.loopless.irrefl v hvw⟩
      · omega
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hle
    omega
  refine good_K2d G u v huv hB3 fun w hw => ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, true_and, not_or] at hw
  rcases hcov w with rfl | rfl | ⟨_, huw, hvw⟩
  · exact absurd rfl hw.1
  · exact absurd rfl hw.2
  · exact ⟨huw, hvw⟩

private lemma good_of_connected_aux :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [Nonempty V],
      Fintype.card V + G.edgeFinset.card = n →
      G.Connected → (∀ v : V, 2 ≤ G.degree v) → ¬ IsC4 G → Good G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hn hconn hmin hnc4
    have ih' : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [Nonempty W]
        [DecidableRel H.Adj] [Fintype H.edgeSet],
        Fintype.card W + H.edgeFinset.card < n → H.Connected →
        (∀ w : W, 2 ≤ H.degree w) → ¬ IsC4 H → Good H := by
      intro W _ H _ _ _ hlt hconnH hminH hnc4H
      refine ih _ ?_ W H rfl hconnH ?_ hnc4H
      · convert hlt
      · convert hminH
    by_cases hreg : ∀ v : V, G.degree v = 2
    · exact good_of_two_regular G hconn hreg hnc4
    have h3 : ∃ a : V, 3 ≤ G.degree a := by
      push Not at hreg
      obtain ⟨a, ha⟩ := hreg
      exact ⟨a, by have := hmin a; omega⟩
    by_cases hadj33 : ∃ u v : V, G.Adj u v ∧ 3 ≤ G.degree u ∧ 3 ≤ G.degree v
    · rcases hadj33 with ⟨u, v, huv, hu3, hv3⟩
      exact good_of_adj_ge3 G hconn hmin (hn ▸ ih') u v huv hu3 hv3
    -- Case 3: A = {v | 3 ≤ G.degree v} is independent
    have hindep : ∀ u v : V, G.Adj u v → G.degree u = 2 ∨ G.degree v = 2 := by
      intro u v huv
      by_contra hnot
      push Not at hnot
      exact hadj33 ⟨u, v, huv, by have := hmin u; omega, by have := hmin v; omega⟩
    by_cases h4 : ∃ u x₁ x₂ x₃ x₄ w : V, ([u, x₁, x₂, x₃, x₄, w] : List V).Nodup ∧
        G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧ G.degree x₄ = 2 ∧
        G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ w
    · obtain ⟨u, x₁, x₂, x₃, x₄, w, hnd, hx1, hx2, hx3, hx4, hux1, hx12, hx23, hx34, hx4w⟩ := h4
      obtain ⟨hgood_sub, hconn', hdeg', hdec⟩ :=
        good_of_subdiv3 G u x₁ x₂ x₃ x₄ w hnd hx1 hx2 hx3 hx4 hux1 hx12 hx23 hx34 hx4w
      have hu_mem : u ≠ x₂ ∧ u ≠ x₃ ∧ u ≠ x₄ := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true] at hnd
        tauto
      haveI : Nonempty {z : V | z ≠ x₂ ∧ z ≠ x₃ ∧ z ≠ x₄} := ⟨⟨u, hu_mem⟩⟩
      obtain ⟨a, ha3⟩ := h3
      have ha_mem : a ≠ x₂ ∧ a ≠ x₃ ∧ a ≠ x₄ := by
        refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at ha3 <;> omega
      apply hgood_sub
      apply ih' _ _ (by omega) (hconn' hconn) (fun z => by rw [hdeg' z]; exact hmin z.1)
      intro hc4'
      have h1 := hdeg' ⟨a, ha_mem⟩
      have h2 := deg_eq_two_of_isC4 _ hc4' ⟨a, ha_mem⟩
      have h3' : G.degree a = 2 := by
        calc G.degree a = _ := h1.symm
          _ = 2 := by convert h2
      omega
    by_cases hC4 : ∃ u x₁ x₂ x₃ : V, ([u, x₁, x₂, x₃] : List V).Nodup ∧ 3 ≤ G.degree u ∧
        G.degree x₁ = 2 ∧ G.degree x₂ = 2 ∧ G.degree x₃ = 2 ∧
        G.Adj u x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ u
    · obtain ⟨u, x₁, x₂, x₃, hnd, hu3, hx1, hx2, hx3, hux1, hx12, hx23, hx3u⟩ := hC4
      by_cases hu4 : 4 ≤ G.degree u
      · exact good_of_c4_deg4 G hconn hmin (hn ▸ ih') u x₁ x₂ x₃ hnd hu4 hx1 hx2 hx3 hux1 hx12 hx23 hx3u
      · exact good_of_c4_deg3 G hconn hmin (hn ▸ ih') hindep h4 u x₁ x₂ x₃ hnd (by omega)
          hx1 hx2 hx3 hux1 hx12 hx23 hx3u
    by_cases hK2d : ∃ u v : V, u ≠ v ∧
        (∀ w : V, w = u ∨ w = v ∨ (G.degree w = 2 ∧ G.Adj u w ∧ G.Adj v w))
    · obtain ⟨u, v, huv, hcov⟩ := hK2d
      exact good_of_K2d_case G h3 hindep u v huv hcov
    · exact good_of_indep_ge3_reduced G hconn hmin h3 hindep h4 hC4 hK2d

lemma good_of_connected {V : Type} [Fintype V] (G : SimpleGraph V) [Nonempty V]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v) (hnc4 : ¬ IsC4 G) : Good G :=
  good_of_connected_aux (Fintype.card V + G.edgeFinset.card) V G rfl hconn hmin hnc4

theorem main_proof : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    2 < fdn G → (7 : ℝ) / 3 ≤ fdn G := by
  intro V _ _ G h
  have : Nonempty V := nonempty_of_two_lt_fdn G h
  have hdeg : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_two_lt_fdn G h
  have hc4 : ∀ C : G.ConnectedComponent, ¬ IsC4 (G.induce C.supp) :=
    not_isC4_component_of_two_lt_fdn G h
  have hgood : Good G := by
    apply good_of_components
    intro C
    have : Nonempty C.supp := ⟨⟨C.out, C.out_eq⟩⟩
    have hconnC : (G.induce C.supp).Connected := C.connected_toSimpleGraph
    have hdegC : ∀ x : C.supp, 2 ≤ (G.induce C.supp).degree x := by
      intro x
      have hsub : G.neighborFinset x.1 ⊆ ((G.induce C.supp).neighborFinset x).map
          (Function.Embedding.subtype _) := by
        intro y hy
        have hadj : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy
        have hyC : y ∈ C.supp := by
          have heq : G.connectedComponentMk y = G.connectedComponentMk x.1 :=
            SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj.symm .nil⟩
          rw [C.mem_supp_iff, heq, ← C.mem_supp_iff]; exact x.2
        exact Finset.mem_map.mpr ⟨⟨y, hyC⟩,
          ((G.induce C.supp).mem_neighborFinset x ⟨y, hyC⟩).mpr hadj, rfl⟩
      have hle : G.degree x.1 ≤ (G.induce C.supp).degree x := by
        rw [← G.card_neighborFinset_eq_degree, ← (G.induce C.supp).card_neighborFinset_eq_degree]
        calc (G.neighborFinset x.1).card
            ≤ (((G.induce C.supp).neighborFinset x).map (Function.Embedding.subtype _)).card :=
              Finset.card_le_card hsub
          _ = ((G.induce C.supp).neighborFinset x).card := Finset.card_map _
      exact le_trans (hdeg x.1) hle
    convert good_of_connected (G.induce C.supp) hconnC hdegC (hc4 C)
  exact seven_thirds_le_fdn_of_good G hgood

end Core

end OMA.S_arxiv_2302_11668

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11668.main :=
  OMA.S_arxiv_2302_11668.main_proof
