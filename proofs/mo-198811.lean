import OMAStatements.S_mo_198811

-- Problem: the choosing of an independent set in a specific k-partite graph (MathOverflow 198811)
-- Upstream: statements/mo-198811.lean (declaration OMA.S_mo_198811.main)
-- Disproof: 36-vertex, 12-partite 2-regular graph (3 C_4 disjoint union 8 K_3), following
-- Haxell & Wdowinski (arXiv:2309.12150, Section 3.1 / Theorem 5 with d = 2, m = 1, r = 3).

namespace OMAProof_mo_198811

abbrev V := Fin 4 × Fin 3 × Fin 3

def cls (v : V) : Fin 12 :=
  ⟨3 * v.1.val + v.2.1.val, by omega⟩

def idx (i : Fin 4) (j : Fin 3) : Fin 12 :=
  ⟨3 * i.val + j.val, by omega⟩

def adjProp (u v : V) : Prop :=
  (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.2 ≠ 0 ∧ u.2.1 ≠ v.2.1) ∨
  (u.2.2 = 0 ∧ v.2.2 = 0 ∧ u.2.1 ≠ 2 ∧ v.2.1 ≠ 2 ∧
    ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0))) ∨
  (u.2.2 = 0 ∧ v.2.2 = 0 ∧ u.2.1 ≠ 2 ∧ v.2.1 ≠ 2 ∧
    ((u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))) ∨
  (u.2.2 = 0 ∧ v.2.2 = 0 ∧ u.2.1 = 2 ∧ v.2.1 = 2 ∧
    (((u.1 = 0 ∨ u.1 = 1) ∧ (v.1 = 2 ∨ v.1 = 3)) ∨
     ((u.1 = 2 ∨ u.1 = 3) ∧ (v.1 = 0 ∨ v.1 = 1))))

instance : DecidableRel adjProp := by
  intro u v
  unfold adjProp
  infer_instance

def G : SimpleGraph V where
  Adj := adjProp
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h2 ▸ h3, h4.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h4, h3, by tauto⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h4, h3, by tauto⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h4, h3, by tauto⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, _, h4⟩ | ⟨_, _, _, _, h5⟩ |
      ⟨_, _, _, _, h5⟩ | ⟨_, _, _, _, h5⟩
    · exact h4 rfl
    · rcases h5 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all
    · rcases h5 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all
    · rcases h5 with ⟨h0 | h0, h1 | h1⟩ | ⟨h0 | h0, h1 | h1⟩ <;> simp_all⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adjProp)

lemma cls_eq_iff {u v : V} : cls u = cls v ↔ u.1 = v.1 ∧ u.2.1 = v.2.1 := by
  constructor
  · intro h
    have hv : 3 * u.1.val + u.2.1.val = 3 * v.1.val + v.2.1.val := congrArg Fin.val h
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    simp [cls, h1, h2]

lemma adj_layer_eq {u v : V} (h : G.Adj u v) : u.2.2 = v.2.2 := by
  rcases h with ⟨_, h2, _, _⟩ | ⟨h1, h2, _, _, _⟩ |
    ⟨h1, h2, _, _, _⟩ | ⟨h1, h2, _, _, _⟩ <;> simp_all

lemma adj_cls_ne {u v : V} (h : G.Adj u v) : cls u ≠ cls v := by
  intro hc
  obtain ⟨h1, h2⟩ := cls_eq_iff.mp hc
  rcases h with ⟨_, _, _, h4⟩ | ⟨_, _, _, _, h5⟩ |
    ⟨_, _, _, _, h5⟩ | ⟨_, _, _, _, h5⟩
  · exact h4 h2
  · rcases h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
  · rcases h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
  · rcases h5 with ⟨ha | ha, hb | hb⟩ | ⟨ha | ha, hb | hb⟩ <;> simp_all

lemma cond3 {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    cls v ≠ cls w := by
  intro hc
  obtain ⟨h1, h2⟩ := cls_eq_iff.mp hc
  have h3 : v.2.2 = w.2.2 := (adj_layer_eq huv).symm.trans (adj_layer_eq huw)
  apply hvw
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  simp_all

lemma card_class (c : Fin 12) :
    (Finset.univ.filter fun v : V => cls v = c).card = 3 := by
  let i : Fin 4 := ⟨c.val / 3, by omega⟩
  let j : Fin 3 := ⟨c.val % 3, by omega⟩
  have hset : (Finset.univ.filter fun v : V => cls v = c) =
      ({(i, j, (0 : Fin 3)), (i, j, (1 : Fin 3)), (i, j, (2 : Fin 3))} : Finset V) := by
    ext ⟨a, b, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hv : 3 * a.val + b.val = c.val := congrArg Fin.val h
      have ha : a = i := Fin.ext (by dsimp [i]; omega)
      have hb : b = j := Fin.ext (by dsimp [j]; omega)
      fin_cases t <;> simp [ha, hb]
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact Fin.ext (by dsimp [cls, i, j]; omega)
  rw [hset]
  simp

lemma degree_eq_two (v : V) : G.degree v = 2 := by
  rcases v with ⟨i, j, t⟩
  fin_cases i <;> fin_cases j <;> fin_cases t <;> decide

lemma maxDegree_eq_two : G.maxDegree = 2 := by
  apply le_antisymm
  · exact G.maxDegree_le_of_forall_degree_le 2 (fun v => le_of_eq (degree_eq_two v))
  · calc
      2 = G.degree (0, 0, 0) := (degree_eq_two (0, 0, 0)).symm
      _ ≤ G.maxDegree := G.degree_le_maxDegree (0, 0, 0)

lemma no_independent_transversal :
    ¬ ∃ c : Fin 12 → V, (∀ x, cls (c x) = x) ∧ ∀ x y, ¬ G.Adj (c x) (c y) := by
  rintro ⟨c, hcls, hind⟩
  have hc_eq : ∀ (i : Fin 4) (j : Fin 3), c (idx i j) = (i, j, (c (idx i j)).2.2) := by
    intro i j
    have h := hcls (idx i j)
    have hv : 3 * (c (idx i j)).1.val + (c (idx i j)).2.1.val = 3 * i.val + j.val :=
      congrArg Fin.val h
    have h1 : (c (idx i j)).1 = i := Fin.ext (by omega)
    have h2 : (c (idx i j)).2.1 = j := Fin.ext (by omega)
    rcases hcv : c (idx i j) with ⟨a, b, t⟩
    simp_all
  have hzero : ∀ i : Fin 4, ∃ j : Fin 3, (c (idx i j)).2.2 = 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hne : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → (c (idx i j₁)).2.2 ≠ (c (idx i j₂)).2.2 := by
      intro j₁ j₂ hjj ht
      apply hind (idx i j₁) (idx i j₂)
      rw [hc_eq i j₁, hc_eq i j₂]
      exact Or.inl ⟨rfl, ht, hall j₁, hjj⟩
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h01 := hne 0 1 (by decide)
    have h02 := hne 0 2 (by decide)
    have h12 := hne 1 2 (by decide)
    omega
  obtain ⟨j0, hj0⟩ := hzero 0
  obtain ⟨j1, hj1⟩ := hzero 1
  obtain ⟨j2, hj2⟩ := hzero 2
  obtain ⟨j3, hj3⟩ := hzero 3
  have h01 : j0 = 2 ∨ j1 = 2 := by
    by_contra h
    push Not at h
    apply hind (idx 0 j0) (idx 1 j1)
    rw [hc_eq 0 j0, hc_eq 1 j1]
    exact Or.inr (Or.inl ⟨hj0, hj1, h.1, h.2, Or.inl ⟨rfl, rfl⟩⟩)
  have h23 : j2 = 2 ∨ j3 = 2 := by
    by_contra h
    push Not at h
    apply hind (idx 2 j2) (idx 3 j3)
    rw [hc_eq 2 j2, hc_eq 3 j3]
    exact Or.inr (Or.inr (Or.inl ⟨hj2, hj3, h.1, h.2, Or.inl ⟨rfl, rfl⟩⟩))
  rcases h01 with rfl | rfl <;> rcases h23 with rfl | rfl
  · apply hind (idx 0 2) (idx 2 2)
    rw [hc_eq 0 2, hc_eq 2 2]
    exact Or.inr (Or.inr (Or.inr ⟨hj0, hj2, rfl, rfl, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩))
  · apply hind (idx 0 2) (idx 3 2)
    rw [hc_eq 0 2, hc_eq 3 2]
    exact Or.inr (Or.inr (Or.inr ⟨hj0, hj3, rfl, rfl, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩))
  · apply hind (idx 1 2) (idx 2 2)
    rw [hc_eq 1 2, hc_eq 2 2]
    exact Or.inr (Or.inr (Or.inr ⟨hj1, hj2, rfl, rfl, Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩))
  · apply hind (idx 1 2) (idx 3 2)
    rw [hc_eq 1 2, hc_eq 3 2]
    exact Or.inr (Or.inr (Or.inr ⟨hj1, hj3, rfl, rfl, Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩))

end OMAProof_mo_198811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198811.main) := by
  intro h
  exact OMAProof_mo_198811.no_independent_transversal
    (h 12 (by omega) OMAProof_mo_198811.V OMAProof_mo_198811.G OMAProof_mo_198811.cls
      (fun _ _ hadj => OMAProof_mo_198811.adj_cls_ne hadj)
      OMAProof_mo_198811.maxDegree_eq_two
      OMAProof_mo_198811.card_class
      (fun _ _ _ huv huw hvw => OMAProof_mo_198811.cond3 huv huw hvw))
