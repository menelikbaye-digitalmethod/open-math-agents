import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3

/-!
# A Ramsey graph reduction for the exponential local lemma hypothesis

The finite weighted lopsided local lemma and vertex deletion recover the
underlying Ramsey graph assertion. Cofinal existence and eventual propagation
by one or two steps suffice for the graph assertion.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1

open SimpleGraph Finset
open scoped BigOperators

private theorem mapNClique {V W : Type*} (G : SimpleGraph W) (f : V ↪ W)
    {k : ℕ} {S : Finset V} (h : (G.comap f).IsNClique k S) :
    G.IsNClique k (S.map f) := by
  refine ⟨?_, by simpa only [Finset.card_map] using h.2⟩
  intro u hu v hv huv
  obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (show u ∈ S.map f from hu)
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (show v ∈ S.map f from hv)
  exact h.1 hu' hv' (fun he => huv (congrArg (fun z => f z) he))

private theorem mapMonochromatic {V W : Type*} (G : SimpleGraph W) (f : V ↪ W)
    {k : ℕ} {S : Finset V}
    (h : (G.comap f).IsNClique k S ∨ (G.comap f)ᶜ.IsNClique k S) :
    G.IsNClique k (S.map f) ∨ Gᶜ.IsNClique k (S.map f) := by
  rcases h with h | h
  · exact Or.inl (mapNClique G f h)
  · have hc : (G.comap f)ᶜ = Gᶜ.comap f := by
      ext u v
      have he : f u = f v ↔ u = v := by
        constructor
        · intro hEq
          exact f.injective hEq
        · intro hEq
          exact congrArg (fun z : V => f z) hEq
      simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, ne_eq, he]
    rw [hc] at h
    exact Or.inr (mapNClique Gᶜ f h)

private theorem restrictGraph {n m k l : ℕ} (hn : n ≤ m) (hk : k ≤ l)
    (G : SimpleGraph (Fin m))
    (hG : ∀ S : Finset (Fin m), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)) :
    ∃ F : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (F.IsNClique l S ∨ Fᶜ.IsNClique l S) := by
  let f : Fin n ↪ Fin m :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le hn⟩, by
      intro i j h
      have hv := congrArg (fun z : Fin m => z.val) h
      exact Fin.ext hv⟩
  refine ⟨G.comap f, ?_⟩
  intro S hS
  have hcard : S.card = l := hS.elim (fun h => h.2) (fun h => h.2)
  have hle : k ≤ S.card := by omega
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hle
  have hmono : (G.comap f).IsNClique k T ∨ (G.comap f)ᶜ.IsNClique k T := by
    rcases hS with hS | hS
    · left
      refine ⟨?_, hT⟩
      intro u hu v hv huv
      exact hS.1 (hTS hu) (hTS hv) huv
    · right
      refine ⟨?_, hT⟩
      intro u hu v hv huv
      exact hS.1 (hTS hu) (hTS hv) huv
  exact hG (T.map f) (mapMonochromatic G f hmono)

set_option maxHeartbeats 1000000 in
private theorem weightedAvoid {M K : ℕ} (w : Fin M → ℝ)
    (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
    (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hwpos : 0 < ∑ ω, w ω)
    (hΓ : ∀ i ∈ I, Γ i ⊆ I)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2)
    (hp : ∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j))
    (hcond : ∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
      (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
        p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter
          (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) :
    ∃ ω : Fin M, 0 < w ω ∧ ∀ i ∈ I, ω ∉ E i := by
  classical
  let A (S : Finset (Fin K)) : Finset (Fin M) :=
    Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ E j)
  let B (i : Fin K) (S : Finset (Fin K)) : Finset (Fin M) :=
    (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j)
  let q (S : Finset (Fin K)) : ℝ := ∑ ω ∈ A S, w ω
  let b (i : Fin K) (S : Finset (Fin K)) : ℝ := ∑ ω ∈ B i S, w ω
  let r (S : Finset (Fin K)) : ℝ := Real.exp (-2 * ∑ j ∈ S, x j)

  have q_nonneg (S : Finset (Fin K)) : 0 ≤ q S :=
    Finset.sum_nonneg (fun ω _ => hw ω)
  have factor_pos (j : Fin K) (hj : j ∈ I) : 0 < 1 - x j := by
    linarith only [(hx j hj).2]
  have exp_le (j : Fin K) (hj : j ∈ I) : Real.exp (-2 * x j) ≤ 1 - x j := by
    have ht : 0 ≤ x j * (1 - 2 * x j) :=
      mul_nonneg (hx j hj).1 (by linarith only [(hx j hj).2])
    have hquad : 1 ≤ (1 - x j) * (1 + 2 * x j) := by
      nlinarith only [ht]
    have hlin : 1 + 2 * x j ≤ Real.exp (2 * x j) := by
      linarith only [Real.add_one_le_exp (2 * x j)]
    have hprod : 1 ≤ (1 - x j) * Real.exp (2 * x j) :=
      hquad.trans (mul_le_mul_of_nonneg_left hlin (factor_pos j hj).le)
    have hinv : Real.exp (-2 * x j) * Real.exp (2 * x j) = 1 := by
      rw [← Real.exp_add, show -2 * x j + 2 * x j = 0 by ring, Real.exp_zero]
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (Real.exp_pos (2 * x j))
    rw [hinv] at hlt
    exact (not_lt_of_ge hprod) hlt

  have split (j : Fin K) (S : Finset (Fin K)) :
      q S = q (insert j S) + b j S := by
    have hd : Disjoint (A (insert j S)) (B j S) := by
      apply Finset.disjoint_left.mpr
      intro ω hω hB
      exact (Finset.mem_filter.mp hω).2 j (by simp) (Finset.mem_filter.mp hB).1
    have hu : A S = A (insert j S) ∪ B j S := by
      ext ω
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hj : ω ∈ E j
        · exact Or.inr ⟨hj, h⟩
        · left
          intro l hl
          rcases Finset.mem_insert.mp hl with he | hl
          · subst l
            exact hj
          · exact h l hl
      · rintro (h | ⟨_, h⟩)
        · exact fun l hl => h l (Finset.mem_insert_of_mem hl)
        · exact h
    change (∑ ω ∈ A S, w ω) =
      (∑ ω ∈ A (insert j S), w ω) + (∑ ω ∈ B j S, w ω)
    rw [hu, Finset.sum_union hd]

  have step (j : Fin K) (S : Finset (Fin K)) (hb : b j S ≤ x j * q S) :
      (1 - x j) * q S ≤ q (insert j S) := by
    rw [sub_mul, one_mul]
    linarith only [split j S, hb]

  have bound : ∀ (d : ℕ) (S : Finset (Fin K)), S ⊆ I → S.card < d →
      ∀ i ∈ I, i ∉ S → b i S ≤ x i * q S := by
    intro d
    induction d with
    | zero =>
      intro S _ hS
      omega
    | succ d ih =>
      intro S hSI hSc i hi hiS
      let D := S \ Γ i
      let T := S ∩ Γ i
      have hDS : D ⊆ S := fun _ hj => (Finset.mem_sdiff.mp hj).1
      have hTΓ : T ⊆ Γ i := fun _ hj => (Finset.mem_inter.mp hj).2
      have hDT : D ∪ T = S := by
        ext j
        by_cases hj : j ∈ Γ i <;>
          simp [D, T, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hj]
      have hdΓ : Disjoint D (Γ i) :=
        Finset.disjoint_left.mpr (fun _ hjD hjΓ => (Finset.mem_sdiff.mp hjD).2 hjΓ)
      have hdT : Disjoint D T :=
        Finset.disjoint_left.mpr (fun _ hjD hjT => (Finset.disjoint_left.mp hdΓ) hjD (hTΓ hjT))

      have chain : ∀ U : Finset (Fin K), Disjoint D U →
          D ∪ U ⊆ I → (D ∪ U).card ≤ d → r U * q D ≤ q (D ∪ U) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _ _ _
          simp [r]
        | @insert j U hj hprev =>
          intro hdis hUI hcard
          have hjD : j ∉ D :=
            fun h => (Finset.disjoint_left.mp hdis) h (by simp)
          have hju : j ∉ D ∪ U := by simp [hjD, hj]
          have heq : D ∪ insert j U = insert j (D ∪ U) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          rw [heq] at hUI hcard
          have hjI : j ∈ I := hUI (by simp)
          have hsmall : D ∪ U ⊆ I := fun _ hz => hUI (Finset.mem_insert_of_mem hz)
          have hlt : (D ∪ U).card < d := by
            simp [hju] at hcard
            omega
          have hdis' : Disjoint D U :=
            Finset.disjoint_left.mpr (fun _ hzD hzU =>
              (Finset.disjoint_left.mp hdis) hzD (Finset.mem_insert_of_mem hzU))
          have hr : r (insert j U) = Real.exp (-2 * x j) * r U := by
            unfold r
            rw [Finset.sum_insert hj, ← Real.exp_add]
            congr 1 <;> ring
          rw [heq, hr, mul_assoc]
          calc
            _ ≤ (1 - x j) * (r U * q D) :=
              mul_le_mul_of_nonneg_right (exp_le j hjI)
                (mul_nonneg (Real.exp_pos _).le (q_nonneg D))
            _ ≤ (1 - x j) * q (D ∪ U) :=
              mul_le_mul_of_nonneg_left (hprev hdis' hsmall hlt.le) (factor_pos j hjI).le
            _ ≤ _ := step j (D ∪ U) (ih (D ∪ U) hsmall hlt j hjI hju)

      have hTI : D ∪ T ⊆ I := by simpa only [hDT] using hSI
      have hTc : (D ∪ T).card ≤ d := by
        rw [hDT]
        omega
      have hq := chain T hdT hTI hTc
      rw [hDT] at hq
      have hsum : (∑ j ∈ T, x j) ≤ ∑ j ∈ Γ i, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hTΓ (fun j hj _ => (hx j (hΓ i hi hj)).1)
      have hr : r (Γ i) ≤ r T := by
        apply Real.exp_le_exp.mpr
        linarith only [hsum]
      have hevent : b i S ≤ b i D := by
        change (∑ ω ∈ B i S, w ω) ≤ ∑ ω ∈ B i D, w ω
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          obtain ⟨hE, hS⟩ := Finset.mem_filter.mp hω
          exact Finset.mem_filter.mpr ⟨hE, fun j hj => hS j (hDS hj)⟩
        · exact fun ω _ _ => hw ω
      have hb : b i D ≤ p i * q D :=
        hcond i hi D (fun _ hj => hSI (hDS hj)) (fun hj => hiS (hDS hj)) hdΓ
      calc
        b i S ≤ b i D := hevent
        _ ≤ p i * q D := hb
        _ ≤ (x i * r (Γ i)) * q D :=
          mul_le_mul_of_nonneg_right (hp i hi) (q_nonneg D)
        _ ≤ (x i * r T) * q D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (hx i hi).1) (q_nonneg D)
        _ ≤ x i * q S := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hq (hx i hi).1

  have positive : ∀ S : Finset (Fin K), S ⊆ I → 0 < q S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa [q, A] using hwpos
    | @insert j S hj ih =>
      intro hSI
      have hjI : j ∈ I := hSI (by simp)
      have hS : S ⊆ I := fun _ hz => hSI (Finset.mem_insert_of_mem hz)
      have hb := bound (S.card + 1) S hS (by omega) j hjI hj
      exact (mul_pos (factor_pos j hjI) (ih hS)).trans_le (step j S hb)
  have hpos := positive I (fun _ hj => hj)
  by_contra h
  have hnonpos : q I ≤ 0 := by
    change (∑ ω ∈ A I, w ω) ≤ 0
    apply Finset.sum_nonpos
    intro ω hω
    exact le_of_not_gt (fun hwω => h ⟨ω, hwω, (Finset.mem_filter.mp hω).2⟩)
  exact (not_lt_of_ge hnonpos) hpos

private theorem deleteMonochromatic {n m k : ℕ} (G : SimpleGraph (Fin (n + m)))
    (hk : 0 < k)
    (hcount : {S : Finset (Fin (n + m)) | G.IsNClique k S ∨ Gᶜ.IsNClique k S}.ncard ≤ m) :
    ∃ F : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (F.IsNClique k S ∨ Fᶜ.IsNClique k S) := by
  classical
  let B : Finset (Finset (Fin (n + m))) :=
    Finset.univ.filter (fun S => G.IsNClique k S ∨ Gᶜ.IsNClique k S)
  have hBset : (↑B : Set (Finset (Fin (n + m)))) =
      {S | G.IsNClique k S ∨ Gᶜ.IsNClique k S} := by
    ext S
    simp [B]
  have hB : B.card ≤ m := by
    rw [← hBset] at hcount
    simpa using hcount
  have hne (T : {S // S ∈ B}) : T.val.Nonempty := by
    have hT : G.IsNClique k T.val ∨ Gᶜ.IsNClique k T.val :=
      (Finset.mem_filter.mp T.property).2
    have hcard : T.val.card = k := hT.elim (fun h => h.2) (fun h => h.2)
    exact Finset.card_pos.mp (by omega)
  let pick (T : {S // S ∈ B}) : Fin (n + m) := Classical.choose (hne T)
  let D := B.attach.image pick
  have hD : D.card ≤ m := by
    calc
      D.card ≤ B.attach.card := Finset.card_image_le
      _ = B.card := by simp
      _ ≤ m := hB
  let U : Finset (Fin (n + m)) := Finset.univ \ D
  have hU : n ≤ U.card := by
    have hsub : D ⊆ (Finset.univ : Finset (Fin (n + m))) := Finset.subset_univ _
    have hcard : U.card = n + m - D.card := by
      simpa [U] using (Finset.card_sdiff_of_subset hsub)
    omega
  have hc : n ≤ Fintype.card {v // v ∈ U} := by simpa using hU
  let e := (Fintype.equivFin {v // v ∈ U}).symm
  let lift (i : Fin n) : Fin (Fintype.card {v // v ∈ U}) :=
    ⟨i.val, i.isLt.trans_le hc⟩
  let f : Fin n ↪ Fin (n + m) :=
    ⟨fun i => (e (lift i)).val, by
      intro i j hij
      have he : e (lift i) = e (lift j) := Subtype.ext hij
      have hv := congrArg (fun z : Fin (Fintype.card {v // v ∈ U}) => z.val) (e.injective he)
      exact Fin.ext hv⟩
  have hf (i : Fin n) : f i ∈ U := (e (lift i)).property
  refine ⟨G.comap f, ?_⟩
  intro S hS
  let T := S.map f
  have hT : T ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mapMonochromatic G f hS⟩
  let t : {S // S ∈ B} := ⟨T, hT⟩
  have htT : pick t ∈ T := Classical.choose_spec (hne t)
  have htD : pick t ∈ D := Finset.mem_image.mpr ⟨t, by simp, rfl⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (show pick t ∈ S.map f from htT)
  have htU : pick t ∈ U := by
    rw [← hi]
    exact hf i
  exact (Finset.mem_sdiff.mp htU).2 htD

def H1 : Prop :=
  ∀ a N : ℕ, ∃ s : ℕ,
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    N ≤ s ∧ ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)

def H2 : Prop :=
  ∀ a : ℕ,
    let good (s : ℕ) : Prop :=
      let k := 2 * (2 * s)
      let n := a * (k * 2 ^ (2 * s))
      ∃ G : SimpleGraph (Fin n),
        ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → good s → good (s + 1) ∨ good (s + 2)

theorem main :
    H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3.H2 := by
  intro hSeed hStep a
  let good (s : ℕ) : Prop :=
    let k := 2 * (2 * s)
    let n := (8 * a) * (k * 2 ^ (2 * s))
    ∃ G : SimpleGraph (Fin n),
      ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S)
  obtain ⟨L, hL⟩ := hStep (8 * a)
  obtain ⟨r, hr, hrGood⟩ := hSeed (8 * a) (max L 1)
  have hr1 : 1 ≤ r := (le_max_right L 1).trans hr
  have cover : ∀ d : ℕ, ∃ t : ℕ, r ≤ t ∧ t ≤ r + d ∧ r + d ≤ t + 1 ∧ good t := by
    intro d
    induction d with
    | zero => exact ⟨r, le_rfl, by omega, by omega, hrGood⟩
    | succ d ih =>
      obtain ⟨t, hrt, htd, hdt, ht⟩ := ih
      by_cases he : t = r + d
      · exact ⟨t, hrt, by omega, by omega, ht⟩
      · have hLt : L ≤ t := ((le_max_left L 1).trans hr).trans hrt
        have hnext : good (t + 1) ∨ good (t + 2) := hL t hLt ht
        rcases hnext with h | h
        · exact ⟨t + 1, by omega, by omega, by omega, h⟩
        · exact ⟨t + 2, by omega, by omega, by omega, h⟩
  refine ⟨r, ?_⟩
  intro s hs
  obtain ⟨t, hrt, htd, hdt, ht⟩ := cover (s - r)
  have hts : t ≤ s := by omega
  have hst : s ≤ t + 1 := by omega
  have ht1 : 1 ≤ t := hr1.trans hrt
  let k := 2 * (2 * s)
  let n := a * (k * 2 ^ (2 * s))
  have hsize : n ≤ (8 * a) * (2 * (2 * t) * 2 ^ (2 * t)) := by
    dsimp only [n, k]
    have hs' : s = t ∨ s = t + 1 := by omega
    rcases hs' with he | he
    · rw [he]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [he]
      have hpow : (2 : ℕ) ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add] <;> norm_num
      rw [hpow]
      have hmul : 2 * (2 * (t + 1)) ≤ 2 * (2 * t) * 2 := by omega
      calc
        _ ≤ a * ((2 * (2 * t) * 2) * (2 ^ (2 * t) * 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
        _ = _ := by ring
  obtain ⟨F, hF⟩ := ht
  have hk : 2 * (2 * t) ≤ k := by
    dsimp only [k]
    omega
  obtain ⟨G, hG⟩ := restrictGraph hsize hk F hF
  refine ⟨0, 1, 0, fun _ => G, fun _ => 1, ∅, fun _ => ∅, fun _ => ∅,
    fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · norm_num
  · simp
  · simp
  · simp
  · simp
  · intro ω _
    have hempty :
        {S : Finset (Fin n) | G.IsNClique k S ∨ Gᶜ.IsNClique k S} = ∅ := by
      ext S
      exact iff_of_false (hG S) (by simp)
    change {S : Finset (Fin n) | G.IsNClique k S ∨ Gᶜ.IsNClique k S}.ncard ≤ 0
    simpa only [hempty] using (show (∅ : Set (Finset (Fin n))).ncard ≤ 0 by simp)

theorem iff_hypotheses :
    OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro target
    have eventual (a : ℕ) : ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
        let k := 2 * (2 * s)
        let n := a * (k * 2 ^ (2 * s))
        ∃ G : SimpleGraph (Fin n),
          ∀ S : Finset (Fin n), ¬ (G.IsNClique k S ∨ Gᶜ.IsNClique k S) := by
      obtain ⟨N, hN⟩ := target a
      refine ⟨max N 1, ?_⟩
      intro s hs
      have hNs : N ≤ s := (le_max_left N 1).trans hs
      have hs1 : 1 ≤ s := (le_max_right N 1).trans hs
      have hk : 0 < 2 * (2 * s) := by omega
      obtain ⟨m, M, K, g, w, I, E, Γ, p, x, hw, hwpos, hΓ, hx, hp, hcond, havoid⟩ :=
        hN s hNs
      obtain ⟨ω, _, hω⟩ := weightedAvoid w I E Γ p x hw hwpos hΓ hx hp hcond
      exact deleteMonochromatic (m := m) (g ω) hk (havoid ω hω)
    constructor
    · intro a N
      obtain ⟨L, hL⟩ := eventual a
      exact ⟨max L N, le_max_right L N, hL _ (le_max_left L N)⟩
    · intro a
      obtain ⟨L, hL⟩ := eventual a
      exact ⟨L, fun s hs _ => Or.inl (hL (s + 1) (by omega))⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R3_H2_R1
