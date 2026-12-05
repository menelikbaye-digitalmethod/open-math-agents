import OMAStatements.S_arxiv_2201_10791

-- Problem: Digraph analogues for the Nine Dragon Tree Conjecture
-- Upstream: formal-conjectures statements/arxiv-2201.10791.lean:0 (declaration OMA.S_arxiv_2201_10791.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Refutes Conjecture 1.6 of arXiv:2201.10791 at (k, d) = (1, 5) via a 73-vertex, 120-arc simple digraph.

namespace OMA.P_arxiv_2201_10791

open OMA.S_arxiv_2201_10791

abbrev V := Option (Fin 6 × Fin 12)

def root : V := none
def vx (c : Fin 6) : V := some (c, 0)
def vw (c : Fin 6) (i : Fin 5) : V := some (c, ⟨i.1 + 1, by omega⟩)
def va (c : Fin 6) (j : Fin 2) : V := some (c, ⟨6 + 3 * j.1, by omega⟩)
def vb (c : Fin 6) (j : Fin 2) : V := some (c, ⟨7 + 3 * j.1, by omega⟩)
def vy (c : Fin 6) (j : Fin 2) : V := some (c, ⟨8 + 3 * j.1, by omega⟩)

def vIdx : V → ℕ
  | none => 12
  | some (_, j) => j.1

def diamondArcs (c : Fin 6) (j : Fin 2) : Finset (V × V) :=
  {(vx c, va c j), (vx c, vb c j), (va c j, vy c j), (vb c j, vy c j), (vy c j, vx c)}

def diamondVerts (c : Fin 6) (j : Fin 2) : Finset V :=
  {vx c, va c j, vb c j, vy c j}

def sinkBlockArcs (c : Fin 6) : Finset (V × V) :=
  (Finset.univ.image (fun i : Fin 5 => (root, vw c i))) ∪
  (Finset.univ.image (fun i : Fin 5 => (vx c, vw c i)))

def sinkVerts (c : Fin 6) : Finset V :=
  {root, vx c} ∪ Finset.univ.image (fun i : Fin 5 => vw c i)

def copyArcs (c : Fin 6) : Finset (V × V) :=
  sinkBlockArcs c ∪ diamondArcs c 0 ∪ diamondArcs c 1

def copyVerts (c : Fin 6) : Finset V :=
  sinkVerts c ∪ diamondVerts c 0 ∪ diamondVerts c 1

def allArcs : Finset (V × V) :=
  Finset.univ.biUnion copyArcs

private lemma vw_inj {c : Fin 6} {i₁ i₂ : Fin 5} (h : vw c i₁ = vw c i₂) : i₁ = i₂ := by
  simp only [vw, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

private lemma loopless_allArcs : ∀ a ∈ allArcs, a.1 ≠ a.2 := by
  intro a ha
  simp only [allArcs, Finset.mem_biUnion, Finset.mem_univ, true_and, copyArcs, Finset.mem_union] at ha
  rcases ha with ⟨c, (hs | hd0) | hd1⟩
  · simp only [sinkBlockArcs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [root, vw]
    · intro h
      simp only [vx, vw, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      omega
  · simp only [diamondArcs, Finset.mem_insert, Finset.mem_singleton] at hd0
    rcases hd0 with rfl | rfl | rfl | rfl | rfl <;>
      simp [vx, va, vb, vy, Fin.ext_iff]
  · simp only [diamondArcs, Finset.mem_insert, Finset.mem_singleton] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl <;>
      simp [vx, va, vb, vy, Fin.ext_iff]

private lemma mem_copyArcs_snd_copy {c c' : Fin 6} {j : Fin 12} {u : V}
    (ha : (u, some (c', j)) ∈ copyArcs c) : c' = c := by
  simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha
  rcases ha with ((⟨i, _, h2⟩ | ⟨i, _, h2⟩) |
    (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩)) |
    (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩) <;>
  · simp only [vx, vw, va, vb, vy, Option.some.injEq, Prod.mk.injEq] at h2
    first | exact h2.1 | exact h2.1.symm

private lemma indeg_allArcs_le_two :
    ∀ v : V, (allArcs.filter (fun a => a.2 = v)).card ≤ 2 := by
  intro v
  rcases v with _ | ⟨c, idx⟩
  · have hemp : allArcs.filter (fun a => a.2 = none) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [Finset.mem_filter] at ha
      rcases ha with ⟨hm, h2⟩
      simp only [allArcs, Finset.mem_biUnion, Finset.mem_univ, true_and, copyArcs,
        sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with ⟨c, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl)⟩ <;> simp [vx, vw, va, vb, vy] at h2
    simp [hemp]
  · have hsub : allArcs.filter (fun a => a.2 = some (c, idx)) ⊆
        (copyArcs c).filter (fun a => a.2 = some (c, idx)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      rcases ha with ⟨hm, h2⟩
      simp only [allArcs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨c', hc'⟩
      rcases a with ⟨u, v'⟩
      simp only at h2
      subst h2
      have hcc : c = c' := mem_copyArcs_snd_copy hc'
      exact ⟨hcc ▸ hc', rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    rcases idx with ⟨m, hm⟩
    have hcases : m = 0 ∨ (1 ≤ m ∧ m ≤ 5) ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by
      omega
    rcases hcases with rfl | ⟨hm1, hm5⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨0, hm⟩)) ⊆
          {(vy c 0, vx c), (vy c 1, vx c)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · let i0 : Fin 5 := ⟨m - 1, by omega⟩
      have hi0 : some (c, ⟨m, hm⟩) = vw c i0 := by
        simp only [vw, i0, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
        exact ⟨trivial, by omega⟩
      have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨m, hm⟩)) ⊆
          {(root, vw c i0), (vx c, vw c i0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl)
        · have heq : i = i0 := vw_inj (h2.trans hi0)
          subst heq; simp
        · have heq : i = i0 := vw_inj (h2.trans hi0)
          subst heq; simp
        all_goals
          have h' := congrArg vIdx h2
          dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
          omega
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨6, hm⟩)) ⊆ {(vx c, va c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨7, hm⟩)) ⊆ {(vx c, vb c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨8, hm⟩)) ⊆
          {(va c 0, vy c 0), (vb c 0, vy c 0)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨9, hm⟩)) ⊆ {(vx c, va c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨10, hm⟩)) ⊆ {(vx c, vb c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by simp)
    · have h1 : (copyArcs c).filter (fun a => a.2 = some (c, ⟨11, hm⟩)) ⊆
          {(va c 1, vy c 1), (vb c 1, vy c 1)} := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rcases ha with ⟨ha, h2⟩
        simp only [copyArcs, sinkBlockArcs, diamondArcs, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl) <;>
        · first
            | (have h' := congrArg vIdx h2
               dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
               omega)
            | simp
      exact (Finset.card_le_card h1).trans (by exact Finset.card_le_two)

private lemma glue_excess_le {α : Type*} [DecidableEq α] (S U₁ U₂ : Finset α)
    (hinter : (U₁ ∩ U₂).card ≤ 1) :
    ((S ∩ U₁).card - 1) + ((S ∩ U₂).card - 1) ≤ (S ∩ (U₁ ∪ U₂)).card - 1 := by
  have hsub1 : S ∩ U₁ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_left
  have hsub2 : S ∩ U₂ ⊆ S ∩ (U₁ ∪ U₂) := Finset.inter_subset_inter_left Finset.subset_union_right
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  have hunion : (S ∩ U₁) ∪ (S ∩ U₂) = S ∩ (U₁ ∪ U₂) := (Finset.inter_union_distrib_left S U₁ U₂).symm
  have hint : (S ∩ U₁) ∩ (S ∩ U₂) ⊆ U₁ ∩ U₂ := by
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2.2⟩
  have hci : ((S ∩ U₁) ∩ (S ∩ U₂)).card ≤ 1 := (Finset.card_le_card hint).trans hinter
  have hcard := Finset.card_union_add_card_inter (S ∩ U₁) (S ∩ U₂)
  rw [hunion] at hcard
  omega

private lemma glue_density_union {A₁ A₂ : Finset (V × V)} {U₁ U₂ S : Finset V}
    (hinter : (U₁ ∩ U₂).card ≤ 1)
    (h1 : 3 * (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₁).card - 1))
    (h2 : 3 * (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * ((S ∩ U₂).card - 1)) :
    3 * ((A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ (U₁ ∪ U₂)).card - 1) := by
  have hf : (A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) =
      A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) ∪ A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) :=
    Finset.filter_union _ _ _
  have hcu : ((A₁ ∪ A₂).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      (A₁.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card +
      (A₂.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card := by
    rw [hf]
    exact Finset.card_union_le _ _
  have hge := glue_excess_le S U₁ U₂ hinter
  omega

private lemma density_diamond (c : Fin 6) (j : Fin 2) (S : Finset V) :
    3 * ((diamondArcs c j).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ diamondVerts c j).card - 1) := by
  have hxa : vx c ≠ va c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, vx, va] at h'; omega
  have hxb : vx c ≠ vb c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, vx, vb] at h'; omega
  have hxy : vx c ≠ vy c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, vx, vy] at h'; omega
  have hab : va c j ≠ vb c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, va, vb] at h'; omega
  have hay : va c j ≠ vy c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, va, vy] at h'; omega
  have hby : vb c j ≠ vy c j := fun h => by
    have h' := congrArg vIdx h; dsimp [vIdx, vb, vy] at h'; omega
  have hdv : S ∩ diamondVerts c j = (diamondVerts c j).filter (fun v => v ∈ S) := by
    ext v; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hdv]
  simp only [diamondArcs, diamondVerts, Finset.filter_insert, Finset.filter_singleton]
  by_cases hx : vx c ∈ S <;> by_cases ha : va c j ∈ S <;>
    by_cases hb : vb c j ∈ S <;> by_cases hy : vy c j ∈ S <;>
    simp [hx, ha, hb, hy, hxa, hxb, hxy, hab, hay, hby]

private lemma density_sinkBlock (c : Fin 6) (S : Finset V) :
    3 * ((sinkBlockArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ sinkVerts c).card - 1) := by
  let T : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => vw c i ∈ S)
  have hT_le : T.card ≤ 5 := by
    calc T.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
      _ = 5 := by simp
  have hW_card : (T.image (fun i : Fin 5 => vw c i)).card = T.card :=
    Finset.card_image_of_injective T (fun _ _ h => vw_inj h)
  have hroot_not_W : root ∉ T.image (fun i : Fin 5 => vw c i) := by
    simp [root, vw]
  have hvx_not_W : vx c ∉ T.image (fun i : Fin 5 => vw c i) := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, h⟩
    simp only [vx, vw, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    omega
  have hroot_ne_vx : root ≠ vx c := by simp [root, vx]
  have hsubW : T.image (fun i : Fin 5 => vw c i) ⊆ S ∩ sinkVerts c := by
    intro v hv
    simp only [Finset.mem_image, T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, hi, rfl⟩
    simp only [Finset.mem_inter, sinkVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨hi, Or.inr ⟨i, rfl⟩⟩
  have hA_split : (sinkBlockArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) =
      (Finset.univ.image (fun i : Fin 5 => (root, vw c i))).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) ∪
      (Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S) :=
    Finset.filter_union _ _ _
  have hA1 : ((Finset.univ.image (fun i : Fin 5 => (root, vw c i))).filter
      (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ if root ∈ S then T.card else 0 := by
    by_cases hr : root ∈ S
    · rw [if_pos hr]
      have hsub : (Finset.univ.image (fun i : Fin 5 => (root, vw c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) ⊆ T.image (fun i : Fin 5 => (root, vw c i)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T] at ha ⊢
        rcases ha with ⟨⟨i, rfl⟩, _, hw⟩
        exact ⟨i, hw, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · rw [if_neg hr]
      have hemp : (Finset.univ.image (fun i : Fin 5 => (root, vw c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨⟨i, rfl⟩, h1, _⟩
        exact hr h1
      simp [hemp]
  have hA2 : ((Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))).filter
      (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ if vx c ∈ S then T.card else 0 := by
    by_cases hx : vx c ∈ S
    · rw [if_pos hx]
      have hsub : (Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) ⊆ T.image (fun i : Fin 5 => (vx c, vw c i)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T] at ha ⊢
        rcases ha with ⟨⟨i, rfl⟩, _, hw⟩
        exact ⟨i, hw, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · rw [if_neg hx]
      have hemp : (Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))).filter
          (fun a => a.1 ∈ S ∧ a.2 ∈ S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨⟨i, rfl⟩, h1, _⟩
        exact hx h1
      simp [hemp]
  have hA_le : ((sinkBlockArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      (if root ∈ S then T.card else 0) + (if vx c ∈ S then T.card else 0) := by
    rw [hA_split]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hA1 hA2)
  by_cases hr : root ∈ S <;> by_cases hx : vx c ∈ S
  · have hsub2 : insert root (insert (vx c) (T.image (fun i : Fin 5 => vw c i))) ⊆ S ∩ sinkVerts c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | rfl | hv
      · exact Finset.mem_inter.mpr ⟨hr, by simp [sinkVerts]⟩
      · exact Finset.mem_inter.mpr ⟨hx, by simp [sinkVerts]⟩
      · exact hsubW hv
    have hcard : T.card + 2 ≤ (S ∩ sinkVerts c).card := by
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvx_not_W, hW_card] at hc
      · omega
      · simp [hroot_ne_vx, hroot_not_W]
    simp only [if_pos hr, if_pos hx] at hA_le
    omega
  · have hsub1 : insert root (T.image (fun i : Fin 5 => vw c i)) ⊆ S ∩ sinkVerts c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact Finset.mem_inter.mpr ⟨hr, by simp [sinkVerts]⟩
      · exact hsubW hv
    have hcard : T.card + 1 ≤ (S ∩ sinkVerts c).card := by
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hroot_not_W, hW_card] at hc
      omega
    simp only [if_pos hr, if_neg hx] at hA_le
    omega
  · have hsub1 : insert (vx c) (T.image (fun i : Fin 5 => vw c i)) ⊆ S ∩ sinkVerts c := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact Finset.mem_inter.mpr ⟨hx, by simp [sinkVerts]⟩
      · exact hsubW hv
    have hcard : T.card + 1 ≤ (S ∩ sinkVerts c).card := by
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hvx_not_W, hW_card] at hc
      omega
    simp only [if_neg hr, if_pos hx] at hA_le
    omega
  · simp only [if_neg hr, if_neg hx] at hA_le
    omega

private lemma density_copy (c : Fin 6) (S : Finset V) :
    3 * ((copyArcs c).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ copyVerts c).card - 1) := by
  have hint1 : (sinkVerts c ∩ diamondVerts c 0).card ≤ 1 := by
    have hsub : sinkVerts c ∩ diamondVerts c 0 ⊆ {vx c} := by
      intro v hv
      simp only [Finset.mem_inter, sinkVerts, diamondVerts, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨h1, rfl | rfl | rfl | rfl⟩
      · rfl
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, va] at h'
          omega
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, vb] at h'
          omega
      · rcases h1 with (h | h) | ⟨i, h⟩ <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, vy] at h'
          omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hint2 : ((sinkVerts c ∪ diamondVerts c 0) ∩ diamondVerts c 1).card ≤ 1 := by
    have hsub : (sinkVerts c ∪ diamondVerts c 0) ∩ diamondVerts c 1 ⊆ {vx c} := by
      intro v hv
      simp only [Finset.mem_inter, sinkVerts, diamondVerts, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨h1, rfl | rfl | rfl | rfl⟩
      · rfl
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
          omega
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
          omega
      · rcases h1 with ((h | h) | ⟨i, h⟩) | (h | h | h | h) <;>
        · have h' := congrArg vIdx h
          dsimp [vIdx, root, vx, vw, va, vb, vy] at h'
          omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have h12 := glue_density_union hint1 (density_sinkBlock c S) (density_diamond c 0 S)
  exact glue_density_union hint2 h12 (density_diamond c 1 S)

private lemma mem_copyVerts_eq_or_root {c : Fin 6} {v : V} (hv : v ∈ copyVerts c) :
    v = root ∨ ∃ j : Fin 12, v = some (c, j) := by
  simp only [copyVerts, sinkVerts, diamondVerts, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with (((rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨i.1 + 1, by omega⟩, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨6, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨7, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨8, by omega⟩, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨⟨9, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨10, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨11, by omega⟩, rfl⟩

private lemma density_biUnion (I : Finset (Fin 6)) (S : Finset V) :
    3 * ((I.biUnion copyArcs).filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤
      5 * ((S ∩ I.biUnion copyVerts).card - 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert c I hc ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have hint : (copyVerts c ∩ I.biUnion copyVerts).card ≤ 1 := by
      have hsub : copyVerts c ∩ I.biUnion copyVerts ⊆ {root} := by
        intro v hv
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_singleton] at hv ⊢
        rcases hv with ⟨h1, c', hc', h2⟩
        rcases mem_copyVerts_eq_or_root h1 with rfl | ⟨j1, rfl⟩
        · rfl
        · rcases mem_copyVerts_eq_or_root h2 with h | ⟨j2, h⟩
          · simp [root] at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact False.elim (hc (h.1 ▸ hc'))
      exact (Finset.card_le_card hsub).trans (by simp)
    exact glue_density_union hint (density_copy c S) ih

private lemma density_allArcs (S : Finset V) (hS : 1 < S.card) :
    (((allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      ((1 : ℚ) + ((5 : ℚ) - 1) / ((5 : ℚ) + 1)) * ((S.card : ℚ) - 1)) := by
  have hnat : 3 * (allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card ≤ 5 * (S.card - 1) := by
    have h1 := density_biUnion Finset.univ S
    have hsub : S ∩ Finset.univ.biUnion copyVerts ⊆ S := Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    exact h1.trans (Nat.mul_le_mul_left 5 (Nat.sub_le_sub_right hc 1))
  have hq : (3 : ℚ) * ((allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
      (5 : ℚ) * ((S.card : ℚ) - 1) := by
    have hcast : ((3 * (allArcs.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℕ) : ℚ) ≤
        ((5 * (S.card - 1) : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    have hS1 : (1 : ℕ) ≤ S.card := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hS1, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact hcast
  linarith

private lemma mem_allArcs_of_copy (c : Fin 6) {a : V × V} (ha : a ∈ copyArcs c) : a ∈ allArcs :=
  Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ha⟩

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma two_in_arcs_ne_color {f : V × V → Fin 2} {i : Fin 2}
    (hb : IsBranching (allArcs.filter (fun a => f a = i)))
    {u₁ u₂ v : V} (hne : u₁ ≠ u₂)
    (h1 : (u₁, v) ∈ allArcs) (h2 : (u₂, v) ∈ allArcs)
    (hf1 : f (u₁, v) = i) (hf2 : f (u₂, v) = i) : False := by
  have hsub : ({(u₁, v), (u₂, v)} : Finset (V × V)) ⊆
      (allArcs.filter (fun a => f a = i)).filter (fun a => a.2 = v) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp [Finset.mem_filter, h1, hf1]
    · simp [Finset.mem_filter, h2, hf2]
  have hcard : ({(u₁, v), (u₂, v)} : Finset (V × V)).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hne (congrArg Prod.fst heq)
  have hle := hb.1 v
  have hle2 := Finset.card_le_card hsub
  omega

private lemma diamond_forces_back_arc {f : V × V → Fin 2}
    (hb0 : IsBranching (allArcs.filter (fun a => f a = 0)))
    (hb1 : IsBranching (allArcs.filter (fun a => f a = 1)))
    (c : Fin 6) (j : Fin 2)
    (hxa : f (vx c, va c j) = 0) (hxb : f (vx c, vb c j) = 0) :
    f (vy c j, vx c) = 1 := by
  have hmem_xa : (vx c, va c j) ∈ allArcs := mem_allArcs_of_copy c (by
    fin_cases j <;> simp [copyArcs, diamondArcs])
  have hmem_xb : (vx c, vb c j) ∈ allArcs := mem_allArcs_of_copy c (by
    fin_cases j <;> simp [copyArcs, diamondArcs])
  have hmem_ay : (va c j, vy c j) ∈ allArcs := mem_allArcs_of_copy c (by
    fin_cases j <;> simp [copyArcs, diamondArcs])
  have hmem_by : (vb c j, vy c j) ∈ allArcs := mem_allArcs_of_copy c (by
    fin_cases j <;> simp [copyArcs, diamondArcs])
  have hmem_yx : (vy c j, vx c) ∈ allArcs := mem_allArcs_of_copy c (by
    fin_cases j <;> simp [copyArcs, diamondArcs])
  by_contra hne1
  have hyx0 : f (vy c j, vx c) = 0 := by
    rcases fin2_eq_zero_or_one (f (vy c j, vx c)) with h | h
    · exact h
    · exact False.elim (hne1 h)
  have hab : va c j ≠ vb c j := by
    simp only [va, vb, ne_eq, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega
  have h_either : f (va c j, vy c j) = 0 ∨ f (vb c j, vy c j) = 0 := by
    rcases fin2_eq_zero_or_one (f (va c j, vy c j)) with ha0 | ha1
    · exact Or.inl ha0
    · rcases fin2_eq_zero_or_one (f (vb c j, vy c j)) with hb0' | hb1'
      · exact Or.inr hb0'
      · exact False.elim (two_in_arcs_ne_color hb1 hab hmem_ay hmem_by ha1 hb1')
  rcases h_either with hay0 | hby0
  · have hcyc : Relation.TransGen (fun u v => (u, v) ∈ allArcs.filter (fun a => f a = 0))
        (vx c) (vx c) :=
      Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_xa, hxa⟩)
        (Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_ay, hay0⟩)
          (Relation.TransGen.single (Finset.mem_filter.mpr ⟨hmem_yx, hyx0⟩)))
    exact hb0.2 (vx c) hcyc
  · have hcyc : Relation.TransGen (fun u v => (u, v) ∈ allArcs.filter (fun a => f a = 0))
        (vx c) (vx c) :=
      Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_xb, hxb⟩)
        (Relation.TransGen.head (Finset.mem_filter.mpr ⟨hmem_by, hby0⟩)
          (Relation.TransGen.single (Finset.mem_filter.mpr ⟨hmem_yx, hyx0⟩)))
    exact hb0.2 (vx c) hcyc

private lemma copy_forces_root_out {f : V × V → Fin 2}
    (hb0 : IsBranching (allArcs.filter (fun a => f a = 0)))
    (hb1 : IsBranching (allArcs.filter (fun a => f a = 1)))
    (hout : ∀ v, (allArcs.filter (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5)
    (c : Fin 6) :
    ∃ i : Fin 5, f (root, vw c i) = 1 := by
  by_contra hno
  simp only [not_exists] at hno
  have hroot0 : ∀ i : Fin 5, f (root, vw c i) = 0 := fun i => by
    rcases fin2_eq_zero_or_one (f (root, vw c i)) with h | h
    · exact h
    · exact False.elim (hno i h)
  have hxw1 : ∀ i : Fin 5, f (vx c, vw c i) = 1 := fun i => by
    have hmem_r : (root, vw c i) ∈ allArcs :=
      mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs])
    have hmem_x : (vx c, vw c i) ∈ allArcs :=
      mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs])
    have hne_rx : root ≠ vx c := by simp [root, vx]
    rcases fin2_eq_zero_or_one (f (vx c, vw c i)) with h | h
    · exact False.elim (two_in_arcs_ne_color hb0 hne_rx hmem_r hmem_x (hroot0 i) h)
    · exact h
  let W_arcs : Finset (V × V) := Finset.univ.image (fun i : Fin 5 => (vx c, vw c i))
  have hW_card : W_arcs.card = 5 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      exact vw_inj (congrArg Prod.snd h)
  have hW_sub : W_arcs ⊆ allArcs.filter (fun a => f a = 1 ∧ a.1 = vx c) := by
    intro a ha
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨i, rfl⟩
    refine Finset.mem_filter.mpr ⟨mem_allArcs_of_copy c (by simp [copyArcs, sinkBlockArcs]),
      hxw1 i, rfl⟩
  have hnonW_zero : ∀ u : V, (vx c, u) ∈ allArcs → (vx c, u) ∉ W_arcs → f (vx c, u) = 0 := by
    intro u hmem hnotW
    rcases fin2_eq_zero_or_one (f (vx c, u)) with h | h
    · exact h
    · have hsub : insert (vx c, u) W_arcs ⊆ allArcs.filter (fun a => f a = 1 ∧ a.1 = vx c) := by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact Finset.mem_filter.mpr ⟨hmem, h, rfl⟩
        · exact hW_sub ha
      have hcard : (insert (vx c, u) W_arcs).card = 6 := by
        rw [Finset.card_insert_of_notMem hnotW, hW_card]
      have hle := (Finset.card_le_card hsub).trans (hout (vx c))
      omega
  have h_not_W_a : ∀ j : Fin 2, (vx c, va c j) ∉ W_arcs := fun j h => by
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h
    rcases h with ⟨i, hi⟩
    simp only [vw, va, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hi
    omega
  have h_not_W_b : ∀ j : Fin 2, (vx c, vb c j) ∉ W_arcs := fun j h => by
    simp only [W_arcs, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h
    rcases h with ⟨i, hi⟩
    simp only [vw, vb, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hi
    omega
  have hxa0 : f (vx c, va c 0) = 0 :=
    hnonW_zero (va c 0) (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs])) (h_not_W_a 0)
  have hxb0 : f (vx c, vb c 0) = 0 :=
    hnonW_zero (vb c 0) (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs])) (h_not_W_b 0)
  have hxa1 : f (vx c, va c 1) = 0 :=
    hnonW_zero (va c 1) (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs])) (h_not_W_a 1)
  have hxb1 : f (vx c, vb c 1) = 0 :=
    hnonW_zero (vb c 1) (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs])) (h_not_W_b 1)
  have hy0 : f (vy c 0, vx c) = 1 := diamond_forces_back_arc hb0 hb1 c 0 hxa0 hxb0
  have hy1 : f (vy c 1, vx c) = 1 := diamond_forces_back_arc hb0 hb1 c 1 hxa1 hxb1
  have hyne : vy c 0 ≠ vy c 1 := by simp [vy, Fin.ext_iff]
  exact two_in_arcs_ne_color hb1 hyne
    (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs]))
    (mem_allArcs_of_copy c (by simp [copyArcs, diamondArcs]))
    hy0 hy1

end OMA.P_arxiv_2201_10791

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_10791.main) := by
  intro hmain
  have hres := hmain 1 5 (by decide) (by decide) OMA.P_arxiv_2201_10791.V
    OMA.P_arxiv_2201_10791.allArcs
    OMA.P_arxiv_2201_10791.loopless_allArcs
    OMA.P_arxiv_2201_10791.density_allArcs
    OMA.P_arxiv_2201_10791.indeg_allArcs_le_two
  rcases hres with ⟨f, hbr, hout⟩
  have hb0 := hbr 0
  have hb1 := hbr 1
  have hout' : ∀ v, (OMA.P_arxiv_2201_10791.allArcs.filter
      (fun a => f a = 1 ∧ a.1 = v)).card ≤ 5 := fun v => by
    simpa [Fin.last] using hout v
  have hex : ∀ c : Fin 6, ∃ i : Fin 5,
      f (OMA.P_arxiv_2201_10791.root, OMA.P_arxiv_2201_10791.vw c i) = 1 :=
    OMA.P_arxiv_2201_10791.copy_forces_root_out hb0 hb1 hout'
  choose g hg using hex
  let chosen : Finset (OMA.P_arxiv_2201_10791.V × OMA.P_arxiv_2201_10791.V) :=
    Finset.univ.image (fun c : Fin 6 =>
      (OMA.P_arxiv_2201_10791.root, OMA.P_arxiv_2201_10791.vw c (g c)))
  have hcard6 : chosen.card = 6 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ h
      simp only [Prod.mk.injEq, OMA.P_arxiv_2201_10791.vw, Option.some.injEq] at h
      exact h.2.1
  have hsub : chosen ⊆ OMA.P_arxiv_2201_10791.allArcs.filter
      (fun a => f a = 1 ∧ a.1 = OMA.P_arxiv_2201_10791.root) := by
    intro a ha
    simp only [chosen, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨c, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hg c, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, by
      simp [OMA.P_arxiv_2201_10791.copyArcs, OMA.P_arxiv_2201_10791.sinkBlockArcs]⟩
  have hle := (Finset.card_le_card hsub).trans (hout' OMA.P_arxiv_2201_10791.root)
  omega
