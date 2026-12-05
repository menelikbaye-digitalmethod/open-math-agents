import OMAStatements.S_arxiv_2611_29726

-- Reduction arxiv-2611.29726.R1 of Counting Eulerian Orientations in Regular Graphs
-- Credit: @Corcholog
--
-- Summary of unconditional results proved here:
--   1. Exact base values: orientationCount (top : SimpleGraph (Fin 1)) = 1,
--      orientationCount (top : SimpleGraph (Fin 3)) = 2, and
--      orientationCount (bot : SimpleGraph (Fin n)) = 1.
--   2. Graph isomorphism invariance and connected-component factorization:
--      for any component-closed cut S, orientationCount G factors as the product
--      of orientationCounts of G.induce S and G.induce S^c, reducing the full
--      conjecture by strong induction on n to connected graphs.
--   3. Complete proof of all connected (hence all) Eulerian graphs with max degree <= 2
--      on arbitrary n (including all n <= 4): any connected 2-regular graph has n >= 3
--      and orientationCount <= 2 (an Eulerian orientation is uniquely determined by the
--      direction of a single edge via walk propagation), while the RHS is 2^(n/3) >= 2.
--   4. Splits the remaining connected Eulerian graphs (max degree >= 4) into:
--      H1 (max degree = 4, covering 4-regular and mixed {2, 4} graphs) and
--      H2 (max degree >= 6, the open high-degree regime).

namespace OMA.R_arxiv_2611_29726_R1

open SimpleGraph
open scoped BigOperators

private lemma eulerian_false_of_not_adj {V : Type} {G : SimpleGraph V} {D : V → V → Bool}
    (hD : OMA.S_arxiv_2611_29726.IsEulerianOrientation G D) {u v : V} (h : ¬ G.Adj u v) :
    D u v = false := by
  cases hval : D u v
  · rfl
  · exact False.elim (h ((hD.1 u v).mp hval).1)

private lemma eulerian_symm_not {V : Type} {G : SimpleGraph V} {D : V → V → Bool}
    (hD : OMA.S_arxiv_2611_29726.IsEulerianOrientation G D) {u v : V} (h : G.Adj u v) :
    D v u = !D u v := by
  cases hval : D u v
  · have := (hD.1 v u).mpr ⟨h.symm, hval⟩
    simpa using this
  · have := ((hD.1 u v).mp hval).2
    simpa using this

private lemma orientationCount_bot (n : ℕ) :
    OMA.S_arxiv_2611_29726.orientationCount (⊥ : SimpleGraph (Fin n)) = 1 := by
  unfold OMA.S_arxiv_2611_29726.orientationCount
  have huniq : Unique { D : Fin n → Fin n → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊥ : SimpleGraph (Fin n)) D } :=
    { default := ⟨fun _ _ => false, by
        constructor
        · intro v w; simp
        · intro v; rfl⟩
      uniq := fun ⟨D, hD⟩ => by
        ext u v
        exact eulerian_false_of_not_adj hD (by simp) }
  exact Nat.card_unique

private lemma orientationCount_K1 :
    OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 1)) = 1 := by
  have hbot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
    ext u v
    fin_cases u; fin_cases v; simp
  rw [hbot]
  exact orientationCount_bot 1

private lemma out_eq_neg_of_deg_two {V : Type} [Fintype V] {G : SimpleGraph V}
    {D : V → V → Bool} (hD : OMA.S_arxiv_2611_29726.IsEulerianOrientation G D)
    {v w₁ w₂ : V} (hne : w₁ ≠ w₂)
    (hnb : ∀ w, G.Adj v w ↔ w = w₁ ∨ w = w₂) :
    D v w₂ = !D v w₁ := by
  classical
  have hcard : ∀ b : Bool, (Finset.univ.filter (fun w : V => D v w = true)).card =
      (Finset.univ.filter (fun w : V => D w v = true)).card → True := fun _ _ => trivial
  have hbal : (Finset.univ.filter (fun w : V => D v w = true)).card =
      (Finset.univ.filter (fun w : V => D w v = true)).card := by
    have h := hD.2 v
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  have hsub_out : Finset.univ.filter (fun w : V => D v w = true) ⊆ {w₁, w₂} := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hadj : G.Adj v w := ((hD.1 v w).mp hw.2).1
    rcases (hnb w).mp hadj with rfl | rfl <;> simp
  have hsub_in : Finset.univ.filter (fun w : V => D w v = true) ⊆ {w₁, w₂} := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hadj : G.Adj v w := ((hD.1 w v).mp hw.2).1.symm
    rcases (hnb w).mp hadj with rfl | rfl <;> simp
  have hdisj : Disjoint (Finset.univ.filter (fun w : V => D v w = true))
      (Finset.univ.filter (fun w : V => D w v = true)) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_filter] at hw₁ hw₂
    have := ((hD.1 v w).mp hw₁.2).2
    rw [hw₂.2] at this
    exact Bool.noConfusion this
  have hunion : Finset.univ.filter (fun w : V => D v w = true) ∪
      Finset.univ.filter (fun w : V => D w v = true) = {w₁, w₂} := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact (hnb w).mp ((hD.1 v w).mp h).1
      · exact (hnb w).mp ((hD.1 w v).mp h).1.symm
    · intro hw
      have hadj : G.Adj v w := (hnb w).mpr hw
      cases hval : D v w
      · right; exact (hD.1 w v).mpr ⟨hadj.symm, hval⟩
      · left; rfl
  have hsum : (Finset.univ.filter (fun w : V => D v w = true)).card +
      (Finset.univ.filter (fun w : V => D w v = true)).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_pair hne]
  have hout1 : (Finset.univ.filter (fun w : V => D v w = true)).card = 1 := by omega
  cases h1 : D v w₁ <;> cases h2 : D v w₂
  · have hempty : Finset.univ.filter (fun w : V => D v w = true) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw
      rcases (hnb w).mp ((hD.1 v w).mp hw).1 with rfl | rfl
      · rw [h1] at hw; exact Bool.noConfusion hw
      · rw [h2] at hw; exact Bool.noConfusion hw
    rw [hempty, Finset.card_empty] at hout1
    omega
  · rfl
  · rfl
  · have hfull : Finset.univ.filter (fun w : V => D v w = true) = {w₁, w₂} := by
      apply Finset.Subset.antisymm hsub_out
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl <;> assumption
    rw [hfull, Finset.card_pair hne] at hout1
    omega

private lemma orientationCount_K3 :
    OMA.S_arxiv_2611_29726.orientationCount (⊤ : SimpleGraph (Fin 3)) = 2 := by
  unfold OMA.S_arxiv_2611_29726.orientationCount
  let cw : Fin 3 → Fin 3 → Bool := fun u v =>
    (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)
  let ccw : Fin 3 → Fin 3 → Bool := fun u v =>
    (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 0)
  have hcw : OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 3)) cw := by
    constructor
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [cw]
    · intro v
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      fin_cases v <;> decide
  have hccw : OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 3)) ccw := by
    constructor
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [ccw]
    · intro v
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      fin_cases v <;> decide
  have hnb0 : ∀ w : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj 0 w ↔ w = 1 ∨ w = 2 := by
    intro w; fin_cases w <;> simp
  have hnb1 : ∀ w : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj 1 w ↔ w = 0 ∨ w = 2 := by
    intro w; fin_cases w <;> simp
  let e : { D : Fin 3 → Fin 3 → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation (⊤ : SimpleGraph (Fin 3)) D } ≃ Bool :=
    { toFun := fun D => D.1 0 1
      invFun := fun b => if b then ⟨cw, hcw⟩ else ⟨ccw, hccw⟩
      left_inv := fun ⟨D, hD⟩ => by
        ext u v
        have h00 : D 0 0 = false := eulerian_false_of_not_adj hD (by simp)
        have h11 : D 1 1 = false := eulerian_false_of_not_adj hD (by simp)
        have h22 : D 2 2 = false := eulerian_false_of_not_adj hD (by simp)
        have h10 : D 1 0 = !D 0 1 := eulerian_symm_not hD (by simp)
        have h02 : D 0 2 = !D 0 1 := out_eq_neg_of_deg_two hD (by decide) hnb0
        have h20 : D 2 0 = !D 0 2 := eulerian_symm_not hD (by simp)
        have h12 : D 1 2 = !D 1 0 := out_eq_neg_of_deg_two hD (by decide) hnb1
        have h21 : D 2 1 = !D 1 2 := eulerian_symm_not hD (by simp)
        cases h01 : D 0 1
        · fin_cases u <;> fin_cases v <;>
            simp [ccw, h00, h11, h22, h01, h10, h02, h20, h12, h21]
        · fin_cases u <;> fin_cases v <;>
            simp [cw, h00, h11, h22, h01, h10, h02, h20, h12, h21]
      right_inv := fun b => by cases b <;> simp [cw, ccw] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma orientationCount_le_two_of_connected_two_reg {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hdeg : ∀ v, OMA.S_arxiv_2611_29726.degree G v = 2) :
    OMA.S_arxiv_2611_29726.orientationCount G ≤ 2 := by
  classical
  have hnb2 : ∀ v : Fin n, ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ ∀ w, G.Adj v w ↔ w = w₁ ∨ w = w₂ := by
    intro v
    have hc : (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card = 2 := by
      have h := hdeg v
      unfold OMA.S_arxiv_2611_29726.degree at h
      simpa only [Nat.card_eq_fintype_card, SimpleGraph.mem_neighborSet,
        Fintype.card_subtype] using h
    obtain ⟨w₁, w₂, hne, hset⟩ := Finset.card_eq_two.mp hc
    refine ⟨w₁, w₂, hne, fun w => ?_⟩
    have := Finset.ext_iff.mp hset w
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] using this
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨w₀, _, _, hnb0⟩ := hnb2 v₀
  have hadj0 : G.Adj v₀ w₀ := (hnb0 w₀).mpr (Or.inl rfl)
  let f : { D : Fin n → Fin n → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation G D } → Bool := fun D => D.1 v₀ w₀
  have hfinj : Function.Injective f := by
    rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hEq
    have hEq0 : D₁ v₀ w₀ = D₂ v₀ w₀ := hEq
    have hagree_of_one : ∀ v u : Fin n, G.Adj v u → D₁ v u = D₂ v u →
        ∀ w, D₁ v w = D₂ v w := by
      intro v u hadj huv w
      obtain ⟨w₁, w₂, hne, hnb⟩ := hnb2 v
      have hu : u = w₁ ∨ u = w₂ := (hnb u).mp hadj
      by_cases hw : G.Adj v w
      · have h1 := out_eq_neg_of_deg_two hD₁ hne hnb
        have h2 := out_eq_neg_of_deg_two hD₂ hne hnb
        rcases (hnb w).mp hw with rfl | rfl <;> rcases hu with rfl | rfl
        · exact huv
        · have : D₁ v w = !D₁ v u := by rw [h1]; simp
          have : D₂ v w = !D₂ v u := by rw [h2]; simp
          rw [‹D₁ v w = !D₁ v u›, ‹D₂ v w = !D₂ v u›, huv]
        · rw [h1, h2, huv]
        · exact huv
      · rw [eulerian_false_of_not_adj hD₁ hw, eulerian_false_of_not_adj hD₂ hw]
    have hstep : ∀ u v : Fin n, G.Adj u v → (∀ w, D₁ u w = D₂ u w) → ∀ w, D₁ v w = D₂ v w := by
      intro u v hadj hu
      have hvu : D₁ v u = D₂ v u := by
        rw [eulerian_symm_not hD₁ hadj, eulerian_symm_not hD₂ hadj, hu v]
      exact hagree_of_one v u hadj.symm hvu
    have hwalk : ∀ {u v : Fin n}, G.Walk u v → (∀ w, D₁ u w = D₂ u w) →
        ∀ w, D₁ v w = D₂ v w := by
      intro u v p
      induction p with
      | nil => exact id
      | cons hadj _ ih => intro hu; exact ih (hstep _ _ hadj hu)
    ext v w
    exact hwalk (hconn v₀ v).some (hagree_of_one v₀ w₀ hadj0 hEq0) w
  have hle : Nat.card { D : Fin n → Fin n → Bool //
      OMA.S_arxiv_2611_29726.IsEulerianOrientation G D } ≤ Nat.card Bool :=
    Nat.card_le_card_of_injective f hfinj
  simpa only [OMA.S_arxiv_2611_29726.orientationCount, Nat.card_eq_fintype_card,
    Fintype.card_bool] using hle

private lemma connected_le_two_case {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (heven : ∀ v, Even (OMA.S_arxiv_2611_29726.degree G v))
    (hle2 : ∀ v, OMA.S_arxiv_2611_29726.degree G v ≤ 2) :
    (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
      ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
        (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
          (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1)) := by
  classical
  by_cases hzero : ∃ v : Fin n, OMA.S_arxiv_2611_29726.degree G v = 0
  · obtain ⟨v₀, hv₀⟩ := hzero
    have hno_adj : ∀ w, ¬ G.Adj v₀ w := by
      intro w hadj
      have hpos : 0 < OMA.S_arxiv_2611_29726.degree G v₀ := by
        unfold OMA.S_arxiv_2611_29726.degree
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨w, hadj⟩⟩
      omega
    have hall_eq : ∀ v : Fin n, v = v₀ := by
      intro v
      obtain ⟨p⟩ := hconn v₀ v
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno_adj _ hadj)
    have hbot : G = ⊥ := by
      ext u v
      rw [hall_eq u, hall_eq v]
      simp
    have hall_zero : ∀ v, OMA.S_arxiv_2611_29726.degree G v = 0 := by
      intro v; rw [hall_eq v]; exact hv₀
    rw [hbot, orientationCount_bot]
    have hrhs : ∀ v : Fin n,
        (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree (⊥ : SimpleGraph (Fin n)) v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree (⊥ : SimpleGraph (Fin n)) v : ℝ) + 1)) = 1 := by
      intro v
      have hdv : OMA.S_arxiv_2611_29726.degree (⊥ : SimpleGraph (Fin n)) v = 0 := by
        rw [← hbot]; exact hall_zero v
      rw [hdv]
      simp [orientationCount_K1]
    simp_rw [hrhs]
    simp
  · have hdeg2 : ∀ v : Fin n, OMA.S_arxiv_2611_29726.degree G v = 2 := by
      intro v
      have hne : OMA.S_arxiv_2611_29726.degree G v ≠ 0 := fun h => hzero ⟨v, h⟩
      obtain ⟨k, hk⟩ := heven v
      have hle := hle2 v
      omega
    have hn3 : 3 ≤ n := by
      obtain ⟨v₀⟩ := hconn.nonempty
      have hc : (Finset.univ.filter (fun w : Fin n => G.Adj v₀ w)).card = 2 := by
        have h := hdeg2 v₀
        unfold OMA.S_arxiv_2611_29726.degree at h
        simpa only [Nat.card_eq_fintype_card, SimpleGraph.mem_neighborSet,
          Fintype.card_subtype] using h
      have hnotmem : v₀ ∉ Finset.univ.filter (fun w : Fin n => G.Adj v₀ w) := by simp
      have hsub : insert v₀ (Finset.univ.filter (fun w : Fin n => G.Adj v₀ w)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem, hc, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hcount : (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤ 2 := by
      exact_mod_cast orientationCount_le_two_of_connected_two_reg G hconn hdeg2
    have hrhs_eq :
        ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1)) =
        (2 : ℝ) ^ ((n : ℝ) / 3) := by
      have hterm : ∀ v : Fin n,
          (OMA.S_arxiv_2611_29726.orientationCount
            (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
              (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1)) =
          (2 : ℝ) ^ (1 / 3 : ℝ) := by
        intro v
        rw [hdeg2 v, orientationCount_K3]
        norm_num
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [hrhs_eq]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 3) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith
    linarith

private lemma orientationCount_congr {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    OMA.S_arxiv_2611_29726.orientationCount G = OMA.S_arxiv_2611_29726.orientationCount G' := by
  unfold OMA.S_arxiv_2611_29726.orientationCount
  apply Nat.card_congr
  refine
    { toFun := fun ⟨D, hD⟩ => ⟨fun x y => D (e.symm x) (e.symm y), by
        constructor
        · intro x y
          rw [hD.1 (e.symm x) (e.symm y), e.symm.map_adj_iff]
        · intro x
          have h := hD.2 (e.symm x)
          have h1 : Nat.card {w // D (e.symm x) (e.symm w) = true} =
              Nat.card {w // D (e.symm x) w = true} :=
            Nat.card_congr
              { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, hw⟩
                invFun := fun ⟨w, hw⟩ => ⟨e w, by simpa using hw⟩
                left_inv := fun ⟨w, _⟩ => by simp
                right_inv := fun ⟨w, _⟩ => by simp }
          have h2 : Nat.card {w // D (e.symm w) (e.symm x) = true} =
              Nat.card {w // D w (e.symm x) = true} :=
            Nat.card_congr
              { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, hw⟩
                invFun := fun ⟨w, hw⟩ => ⟨e w, by simpa using hw⟩
                left_inv := fun ⟨w, _⟩ => by simp
                right_inv := fun ⟨w, _⟩ => by simp }
          rw [h1, h2, h]⟩
      invFun := fun ⟨D', hD'⟩ => ⟨fun u v => D' (e u) (e v), by
        constructor
        · intro u v
          rw [hD'.1 (e u) (e v), e.map_adj_iff]
        · intro u
          have h := hD'.2 (e u)
          have h1 : Nat.card {w // D' (e u) (e w) = true} =
              Nat.card {w // D' (e u) w = true} :=
            Nat.card_congr
              { toFun := fun ⟨w, hw⟩ => ⟨e w, hw⟩
                invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by simpa using hw⟩
                left_inv := fun ⟨w, _⟩ => by simp
                right_inv := fun ⟨w, _⟩ => by simp }
          have h2 : Nat.card {w // D' (e w) (e u) = true} =
              Nat.card {w // D' w (e u) = true} :=
            Nat.card_congr
              { toFun := fun ⟨w, hw⟩ => ⟨e w, hw⟩
                invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by simpa using hw⟩
                left_inv := fun ⟨w, _⟩ => by simp
                right_inv := fun ⟨w, _⟩ => by simp }
          rw [h1, h2, h]⟩
      left_inv := fun ⟨D, _⟩ => by ext u v; simp
      right_inv := fun ⟨D', _⟩ => by ext x y; simp }

private lemma degree_congr {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) :
    OMA.S_arxiv_2611_29726.degree G' (e v) = OMA.S_arxiv_2611_29726.degree G v := by
  unfold OMA.S_arxiv_2611_29726.degree
  apply Nat.card_congr
  exact
    { toFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        rw [SimpleGraph.mem_neighborSet] at hw ⊢
        simpa using e.symm.map_adj_iff.mpr hw⟩
      invFun := fun ⟨w, hw⟩ => ⟨e w, by
        rw [SimpleGraph.mem_neighborSet] at hw ⊢
        exact e.map_adj_iff.mpr hw⟩
      left_inv := fun ⟨w, _⟩ => by simp
      right_inv := fun ⟨w, _⟩ => by simp }

private lemma orientationCount_split {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) :
    OMA.S_arxiv_2611_29726.orientationCount G =
      OMA.S_arxiv_2611_29726.orientationCount (G.induce S) *
      OMA.S_arxiv_2611_29726.orientationCount (G.induce Sᶜ) := by
  classical
  unfold OMA.S_arxiv_2611_29726.orientationCount
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let Sc : Set (Fin n) := Sᶜ
  have hcut' : ∀ u ∉ S, ∀ v ∈ S, ¬ G.Adj u v := fun u hu v hv hadj => hcut v hv u hu hadj.symm
  refine
    { toFun := fun ⟨D, hD⟩ =>
        (⟨fun u v => D u.1 v.1, by
          constructor
          · intro u v; exact hD.1 u.1 v.1
          · intro u
            have h := hD.2 u.1
            have h1 : Nat.card {w : S // D u.1 w.1 = true} =
                Nat.card {w : Fin n // D u.1 w = true} :=
              Nat.card_congr
                { toFun := fun ⟨w, hw⟩ => ⟨w.1, hw⟩
                  invFun := fun ⟨w, hw⟩ => ⟨⟨w, by
                    by_contra hwS
                    exact hcut u.1 u.2 w hwS ((hD.1 u.1 w).mp hw).1⟩, hw⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
            have h2 : Nat.card {w : S // D w.1 u.1 = true} =
                Nat.card {w : Fin n // D w u.1 = true} :=
              Nat.card_congr
                { toFun := fun ⟨w, hw⟩ => ⟨w.1, hw⟩
                  invFun := fun ⟨w, hw⟩ => ⟨⟨w, by
                    by_contra hwS
                    exact hcut' w hwS u.1 u.2 ((hD.1 w u.1).mp hw).1⟩, hw⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
            rw [h1, h2, h]⟩,
         ⟨fun u v => D u.1 v.1, by
          constructor
          · intro u v; exact hD.1 u.1 v.1
          · intro u
            have h := hD.2 u.1
            have h1 : Nat.card {w : Sc // D u.1 w.1 = true} =
                Nat.card {w : Fin n // D u.1 w = true} :=
              Nat.card_congr
                { toFun := fun ⟨w, hw⟩ => ⟨w.1, hw⟩
                  invFun := fun ⟨w, hw⟩ => ⟨⟨w, by
                    intro hwS
                    exact hcut' u.1 u.2 w hwS ((hD.1 u.1 w).mp hw).1⟩, hw⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
            have h2 : Nat.card {w : Sc // D w.1 u.1 = true} =
                Nat.card {w : Fin n // D w u.1 = true} :=
              Nat.card_congr
                { toFun := fun ⟨w, hw⟩ => ⟨w.1, hw⟩
                  invFun := fun ⟨w, hw⟩ => ⟨⟨w, by
                    intro hwS
                    exact hcut w hwS u.1 u.2 ((hD.1 w u.1).mp hw).1⟩, hw⟩
                  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
            rw [h1, h2, h]⟩)
      invFun := fun ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ =>
        ⟨fun u v =>
          if hu : u ∈ S then
            if hv : v ∈ S then D₁ ⟨u, hu⟩ ⟨v, hv⟩ else false
          else
            if hv : v ∈ S then false else D₂ ⟨u, hu⟩ ⟨v, hv⟩, by
          constructor
          · intro u v
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
            · simp only [dif_pos hu, dif_pos hv]
              exact hD₁.1 ⟨u, hu⟩ ⟨v, hv⟩
            · simp only [dif_pos hu, dif_neg hv, Bool.false_eq_true, false_iff]
              intro h; exact hcut u hu v hv h.1
            · simp only [dif_neg hu, dif_pos hv, Bool.false_eq_true, false_iff]
              intro h; exact hcut' u hu v hv h.1
            · simp only [dif_neg hu, dif_neg hv]
              exact hD₂.1 ⟨u, hu⟩ ⟨v, hv⟩
          · intro u
            by_cases hu : u ∈ S
            · have h1 : Nat.card {w : Fin n //
                  (if hu' : u ∈ S then if hv : w ∈ S then D₁ ⟨u, hu'⟩ ⟨w, hv⟩ else false
                   else if hv : w ∈ S then false else D₂ ⟨u, hu'⟩ ⟨w, hv⟩) = true} =
                  Nat.card {w : S // D₁ ⟨u, hu⟩ w = true} :=
                Nat.card_congr
                  { toFun := fun ⟨w, hw⟩ => by
                      simp only [dif_pos hu] at hw
                      have hwS : w ∈ S := by
                        by_contra h
                        simp only [dif_neg h, Bool.false_eq_true] at hw
                      exact ⟨⟨w, hwS⟩, by simpa only [dif_pos hwS] using hw⟩
                    invFun := fun ⟨w, hw⟩ => ⟨w.1, by simp only [dif_pos hu, dif_pos w.2]; exact hw⟩
                    left_inv := fun ⟨w, _⟩ => rfl
                    right_inv := fun ⟨⟨w, _⟩, _⟩ => rfl }
              have h2 : Nat.card {w : Fin n //
                  (if hw' : w ∈ S then if hu' : u ∈ S then D₁ ⟨w, hw'⟩ ⟨u, hu'⟩ else false
                   else if hu' : u ∈ S then false else D₂ ⟨w, hw'⟩ ⟨u, hu'⟩) = true} =
                  Nat.card {w : S // D₁ w ⟨u, hu⟩ = true} :=
                Nat.card_congr
                  { toFun := fun ⟨w, hw⟩ => by
                      have hwS : w ∈ S := by
                        by_contra h
                        simp only [dif_neg h, dif_pos hu, Bool.false_eq_true] at hw
                      exact ⟨⟨w, hwS⟩, by simpa only [dif_pos hwS, dif_pos hu] using hw⟩
                    invFun := fun ⟨w, hw⟩ => ⟨w.1, by simp only [dif_pos w.2, dif_pos hu]; exact hw⟩
                    left_inv := fun ⟨w, _⟩ => rfl
                    right_inv := fun ⟨⟨w, _⟩, _⟩ => rfl }
              rw [h1, h2, hD₁.2 ⟨u, hu⟩]
            · have h1 : Nat.card {w : Fin n //
                  (if hu' : u ∈ S then if hv : w ∈ S then D₁ ⟨u, hu'⟩ ⟨w, hv⟩ else false
                   else if hv : w ∈ S then false else D₂ ⟨u, hu'⟩ ⟨w, hv⟩) = true} =
                  Nat.card {w : Sc // D₂ ⟨u, hu⟩ w = true} :=
                Nat.card_congr
                  { toFun := fun ⟨w, hw⟩ => by
                      simp only [dif_neg hu] at hw
                      have hwS : w ∉ S := by
                        intro h
                        simp only [dif_pos h, Bool.false_eq_true] at hw
                      exact ⟨⟨w, hwS⟩, by simpa only [dif_neg hwS] using hw⟩
                    invFun := fun ⟨w, hw⟩ => ⟨w.1, by simp only [dif_neg hu, dif_neg w.2]; exact hw⟩
                    left_inv := fun ⟨w, _⟩ => rfl
                    right_inv := fun ⟨⟨w, _⟩, _⟩ => rfl }
              have h2 : Nat.card {w : Fin n //
                  (if hw' : w ∈ S then if hu' : u ∈ S then D₁ ⟨w, hw'⟩ ⟨u, hu'⟩ else false
                   else if hu' : u ∈ S then false else D₂ ⟨w, hw'⟩ ⟨u, hu'⟩) = true} =
                  Nat.card {w : Sc // D₂ w ⟨u, hu⟩ = true} :=
                Nat.card_congr
                  { toFun := fun ⟨w, hw⟩ => by
                      have hwS : w ∉ S := by
                        intro h
                        simp only [dif_pos h, dif_neg hu, Bool.false_eq_true] at hw
                      exact ⟨⟨w, hwS⟩, by simpa only [dif_neg hwS, dif_neg hu] using hw⟩
                    invFun := fun ⟨w, hw⟩ => ⟨w.1, by simp only [dif_neg w.2, dif_neg hu]; exact hw⟩
                    left_inv := fun ⟨w, _⟩ => rfl
                    right_inv := fun ⟨⟨w, _⟩, _⟩ => rfl }
              rw [h1, h2, hD₂.2 ⟨u, hu⟩]⟩
      left_inv := fun ⟨D, hD⟩ => by
        ext u v
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [dif_pos hu, dif_pos hv]
        · simp [dif_pos hu, dif_neg hv, eulerian_false_of_not_adj hD (hcut u hu v hv)]
        · simp [dif_neg hu, dif_pos hv, eulerian_false_of_not_adj hD (hcut' u hu v hv)]
        · simp [dif_neg hu, dif_neg hv]
      right_inv := fun ⟨⟨D₁, _⟩, ⟨D₂, _⟩⟩ => by
        ext u v
        · simp [dif_pos u.2, dif_pos v.2]
        · simp [dif_neg u.2, dif_neg v.2] }

private lemma degree_induce_of_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n))
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) (u : S) :
    OMA.S_arxiv_2611_29726.degree (G.induce S) u = OMA.S_arxiv_2611_29726.degree G u.1 := by
  unfold OMA.S_arxiv_2611_29726.degree
  apply Nat.card_congr
  exact
    { toFun := fun ⟨w, hw⟩ => ⟨w.1, hw⟩
      invFun := fun ⟨w, hw⟩ => ⟨⟨w, by
        by_contra h
        exact hcut u.1 u.2 w h hw⟩, hw⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma reduce_to_connected
    (hconn_all : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → (∀ v, Even (OMA.S_arxiv_2611_29726.degree G v)) →
        (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
          ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
            (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
              (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))) :
    type_of% @OMA.S_arxiv_2611_29726.main := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G heven
    by_cases hn0 : n = 0
    · subst hn0
      have hbot : G = ⊥ := by ext u; exact Fin.elim0 u
      rw [hbot, orientationCount_bot]
      simp
    · by_cases hconn : G.Connected
      · exact hconn_all n G hconn heven
      · haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        let v₀ : Fin n := ⟨0, by omega⟩
        let S : Set (Fin n) := {v | G.Reachable v₀ v}
        have hv₀S : v₀ ∈ S := SimpleGraph.Reachable.refl v₀
        have hnotall : ∃ v₁ : Fin n, v₁ ∉ S := by
          by_contra hall
          push Not at hall
          apply hconn
          exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
        obtain ⟨v₁, hv₁S⟩ := hnotall
        have hcut : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v := fun u hu v hv hadj =>
          hv (hu.trans hadj.reachable)
        let Sc : Set (Fin n) := Sᶜ
        have hcut' : ∀ u ∈ Sc, ∀ v ∉ Sc, ¬ G.Adj u v := fun u hu v hv hadj =>
          hcut v (by simpa [Sc] using hv) u hu hadj.symm
        let e₁ : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
        let e₂ : Fin (Fintype.card Sc) ≃ Sc := (Fintype.equivFin Sc).symm
        let G₁ : SimpleGraph (Fin (Fintype.card S)) := (G.induce S).comap e₁
        let G₂ : SimpleGraph (Fin (Fintype.card Sc)) := (G.induce Sc).comap e₂
        let iso₁ : G₁ ≃g G.induce S := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
        let iso₂ : G₂ ≃g G.induce Sc := { toEquiv := e₂, map_rel_iff' := Iff.rfl }
        have hc1_lt : Fintype.card S < n := by
          have hcard := Fintype.card_subtype_compl (fun v : Fin n => v ∈ S)
          have hpos2 : 0 < Fintype.card {v : Fin n // v ∉ S} :=
            Fintype.card_pos_iff.mpr ⟨⟨v₁, hv₁S⟩⟩
          rw [Fintype.card_fin] at hcard
          have : Fintype.card S = Fintype.card {v : Fin n // v ∈ S} := rfl
          omega
        have hc2_lt : Fintype.card Sc < n := by
          have hcard := Fintype.card_subtype_compl (fun v : Fin n => v ∈ S)
          have hpos1 : 0 < Fintype.card {v : Fin n // v ∈ S} :=
            Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀S⟩⟩
          rw [Fintype.card_fin] at hcard
          have : Fintype.card Sc = Fintype.card {v : Fin n // v ∉ S} := rfl
          omega
        have hdeg1 : ∀ u, OMA.S_arxiv_2611_29726.degree G₁ u =
            OMA.S_arxiv_2611_29726.degree G (e₁ u).1 := fun u => by
          rw [← degree_congr iso₁ u, degree_induce_of_cut G S hcut]
          rfl
        have hdeg2 : ∀ u, OMA.S_arxiv_2611_29726.degree G₂ u =
            OMA.S_arxiv_2611_29726.degree G (e₂ u).1 := fun u => by
          rw [← degree_congr iso₂ u, degree_induce_of_cut G Sc hcut']
          rfl
        have hbound1 := ih (Fintype.card S) hc1_lt G₁ (fun u => by rw [hdeg1]; exact heven _)
        have hbound2 := ih (Fintype.card Sc) hc2_lt G₂ (fun u => by rw [hdeg2]; exact heven _)
        have hsplit : (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) =
            (OMA.S_arxiv_2611_29726.orientationCount G₁ : ℝ) *
            (OMA.S_arxiv_2611_29726.orientationCount G₂ : ℝ) := by
          rw [orientationCount_split G S hcut, orientationCount_congr iso₁,
            orientationCount_congr iso₂, Nat.cast_mul]
        let f : Fin n → ℝ := fun v =>
          (OMA.S_arxiv_2611_29726.orientationCount
            (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
              (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))
        have hprod1 :
            ∏ u : Fin (Fintype.card S), (OMA.S_arxiv_2611_29726.orientationCount
              (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G₁ u + 1))) : ℝ) ^
                (1 / ((OMA.S_arxiv_2611_29726.degree G₁ u : ℝ) + 1)) =
            ∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S), f v := by
          have h1 : ∏ u : Fin (Fintype.card S), (OMA.S_arxiv_2611_29726.orientationCount
              (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G₁ u + 1))) : ℝ) ^
                (1 / ((OMA.S_arxiv_2611_29726.degree G₁ u : ℝ) + 1)) =
              ∏ u : S, f u.1 := by
            rw [← Equiv.prod_comp e₁ (fun u : S => f u.1)]
            apply Finset.prod_congr rfl
            intro u _
            dsimp only [f]
            rw [hdeg1 u]
          rw [h1]
          exact (Finset.prod_subtype (Finset.univ.filter (fun v : Fin n => v ∈ S))
            (p := fun v => v ∈ S) (fun v => by simp) f).symm
        have hprod2 :
            ∏ u : Fin (Fintype.card Sc), (OMA.S_arxiv_2611_29726.orientationCount
              (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G₂ u + 1))) : ℝ) ^
                (1 / ((OMA.S_arxiv_2611_29726.degree G₂ u : ℝ) + 1)) =
            ∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S), f v := by
          have h2 : ∏ u : Fin (Fintype.card Sc), (OMA.S_arxiv_2611_29726.orientationCount
              (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G₂ u + 1))) : ℝ) ^
                (1 / ((OMA.S_arxiv_2611_29726.degree G₂ u : ℝ) + 1)) =
              ∏ u : Sc, f u.1 := by
            rw [← Equiv.prod_comp e₂ (fun u : Sc => f u.1)]
            apply Finset.prod_congr rfl
            intro u _
            dsimp only [f]
            rw [hdeg2 u]
          rw [h2]
          exact (Finset.prod_subtype (Finset.univ.filter (fun v : Fin n => v ∉ S))
            (p := fun v => v ∈ Sc) (fun v => by simp [Sc]) f).symm
        have hprod_all : (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S), f v) *
            (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S), f v) =
            ∏ v : Fin n, f v := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n => v ∈ S) f]
        rw [hsplit]
        calc (OMA.S_arxiv_2611_29726.orientationCount G₁ : ℝ) *
              (OMA.S_arxiv_2611_29726.orientationCount G₂ : ℝ)
            ≤ (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∈ S), f v) *
              (∏ v ∈ Finset.univ.filter (fun v : Fin n => v ∉ S), f v) := by
              rw [← hprod1, ← hprod2]
              exact mul_le_mul hbound1 hbound2 (Nat.cast_nonneg _)
                (le_trans (Nat.cast_nonneg _) hbound1)
          _ = ∏ v : Fin n, f v := hprod_all

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ v, Even (OMA.S_arxiv_2611_29726.degree G v)) →
    (∀ v, OMA.S_arxiv_2611_29726.degree G v ≤ 4) →
    (∃ v, OMA.S_arxiv_2611_29726.degree G v = 4) →
      (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
        ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ v, Even (OMA.S_arxiv_2611_29726.degree G v)) →
    (∃ v, 6 ≤ OMA.S_arxiv_2611_29726.degree G v) →
      (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
        ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_29726.main := by
  intro h1 h2
  apply reduce_to_connected
  intro n G hconn heven
  by_cases hle2 : ∀ v, OMA.S_arxiv_2611_29726.degree G v ≤ 2
  · exact connected_le_two_case G hconn heven hle2
  · by_cases hle4 : ∀ v, OMA.S_arxiv_2611_29726.degree G v ≤ 4
    · have hex4 : ∃ v, OMA.S_arxiv_2611_29726.degree G v = 4 := by
        push Not at hle2
        obtain ⟨v, hv⟩ := hle2
        obtain ⟨k, hk⟩ := heven v
        have h4 := hle4 v
        exact ⟨v, by omega⟩
      exact h1 n G hconn heven hle4 hex4
    · have hex6 : ∃ v, 6 ≤ OMA.S_arxiv_2611_29726.degree G v := by
        push Not at hle4
        obtain ⟨v, hv⟩ := hle4
        obtain ⟨k, hk⟩ := heven v
        exact ⟨v, by omega⟩
      exact h2 n G hconn heven hex6

end OMA.R_arxiv_2611_29726_R1
