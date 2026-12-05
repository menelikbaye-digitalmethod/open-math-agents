import OMAStatements.S_mo_452045

open scoped Classical
open Filter Topology
open OMA.S_mo_452045

namespace OMA.P_mo_452045

/-! ### Section 1: Graph Transport, Berge Equivalence, and Odd-Cycle Obstruction -/

private def transportIso {U V : Type} (e : U ≃ V) (G : SimpleGraph U) :
    G ≃g SimpleGraph.comap e.symm G where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.comap_adj]

private lemma comap_symm_injective {U V : Type} (e : U ≃ V) :
    Function.Injective (fun G : SimpleGraph U => SimpleGraph.comap e.symm G) := by
  intro G₁ G₂ h
  ext u v
  have := congr_arg (fun G : SimpleGraph V => G.Adj (e u) (e v)) h
  simpa [SimpleGraph.comap_adj] using this

private lemma iso_selfComp {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) (hG : IsSelfComplementary G) : IsSelfComplementary H := by
  rcases hG with ⟨φ⟩
  refine ⟨{
    toEquiv := e.toEquiv.symm.trans (φ.toEquiv.trans e.toEquiv)
    map_rel_iff' := fun {u v} => by
      have h1 : Hᶜ.Adj (e (φ (e.symm u))) (e (φ (e.symm v))) ↔
          Gᶜ.Adj (φ (e.symm u)) (φ (e.symm v)) := by
        simp only [SimpleGraph.compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, e.map_rel_iff]
      change Hᶜ.Adj (e (φ (e.symm u))) (e (φ (e.symm v))) ↔ H.Adj u v
      rw [h1, φ.map_rel_iff, e.symm.map_rel_iff]
  }⟩

private lemma iso_hasInducedCopy {K U V : Type} {M : SimpleGraph K}
    {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H) :
    HasInducedCopy M G ↔ HasInducedCopy M H := by
  constructor
  · rintro ⟨f, hfinj, hfadj⟩
    refine ⟨fun x => e (f x), e.injective.comp hfinj, fun u v => ?_⟩
    rw [e.map_rel_iff, hfadj]
  · rintro ⟨f, hfinj, hfadj⟩
    refine ⟨fun x => e.symm (f x), e.symm.injective.comp hfinj, fun u v => ?_⟩
    rw [e.symm.map_rel_iff, hfadj]

private lemma iso_berge {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) : IsBerge G ↔ IsBerge H := by
  unfold IsBerge
  simp_rw [iso_hasInducedCopy e]

private lemma iso_perfect {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}
    (e : G ≃g H) (hG : IsPerfect G) : IsPerfect H := by
  intro S
  let S' : Finset U := S.map e.symm.toEquiv.toEmbedding
  obtain ⟨K', col', hK'S', hK'clq, hcol'⟩ := hG S'
  let K : Finset V := K'.map e.toEquiv.toEmbedding
  have hcard : K.card = K'.card := Finset.card_map _
  refine ⟨K, fun x => Fin.cast hcard.symm (col' ⟨e.symm x.1, by
    exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩), ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    have huS' := hK'S' hu
    rcases Finset.mem_map.mp huS' with ⟨w, hw, hwu⟩
    have : w = e u := by
      have := congr_arg e hwu
      simpa using this
    exact this ▸ hw
  · intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    have huv' : u' ≠ v' := fun h => huv (congr_arg e h)
    exact e.map_rel_iff.mpr (hK'clq u' hu' v' hv' huv')
  · intro u v huv hEq
    have hEq' : col' ⟨e.symm u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ =
        col' ⟨e.symm v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩ := by
      exact (Fin.cast_inj hcard.symm).mp hEq
    have huv' : G.Adj (e.symm u.1) (e.symm v.1) := e.symm.map_rel_iff.mpr huv
    exact hcol' _ _ huv' hEq'

/-- Theorem 1: A self-complementary graph is Berge iff it has no induced odd cycle `C_{2k+1}` (`k ≥ 2`). -/
private lemma selfComp_berge_iff {V : Type} (G : SimpleGraph V) (hSC : IsSelfComplementary G) :
    IsBerge G ↔ ∀ k : ℕ, 2 ≤ k → ¬ HasInducedCopy (oddCycleGraph k) G := by
  constructor
  · intro hB k hk
    exact (hB k hk).1
  · intro hno k hk
    refine ⟨hno k hk, ?_⟩
    rintro ⟨f, hfinj, hfadj⟩
    rcases hSC with ⟨φ⟩
    apply hno k hk
    refine ⟨fun x => φ.symm (f x), φ.symm.injective.comp hfinj, fun u v => ?_⟩
    rw [φ.symm.map_rel_iff]
    simp only [SimpleGraph.compl_adj, ne_eq, hfinj.eq_iff, hfadj]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv]

private lemma oddCycle_adj_step {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2 * k + 1)) :
    (oddCycleGraph k).Adj i j ↔
      (i.val + 1 = j.val ∨ (i.val = 2 * k ∧ j.val = 0)) ∨
      (j.val + 1 = i.val ∨ (j.val = 2 * k ∧ i.val = 0)) := by
  unfold oddCycleGraph
  dsimp only
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rintro ⟨_, h | h⟩
    · left
      by_cases h1 : i.val + 1 < 2 * k + 1
      · rw [Nat.mod_eq_of_lt h1] at h; exact Or.inl h
      · have hi' : i.val = 2 * k := by omega
        rw [show i.val + 1 = 2 * k + 1 by omega, Nat.mod_self] at h
        exact Or.inr ⟨hi', h.symm⟩
    · right
      by_cases h1 : j.val + 1 < 2 * k + 1
      · rw [Nat.mod_eq_of_lt h1] at h; exact Or.inl h
      · have hj' : j.val = 2 * k := by omega
        rw [show j.val + 1 = 2 * k + 1 by omega, Nat.mod_self] at h
        exact Or.inr ⟨hj', h.symm⟩
  · rintro ((h | ⟨hi', hj'⟩) | (h | ⟨hj', hi'⟩))
    · refine ⟨by intro heq; subst heq; omega, Or.inl ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; exact h
    · refine ⟨by intro heq; subst heq; omega, Or.inl ?_⟩
      rw [show i.val + 1 = 2 * k + 1 by omega, Nat.mod_self, hj']
    · refine ⟨by intro heq; subst heq; omega, Or.inr ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; exact h
    · refine ⟨by intro heq; subst heq; omega, Or.inr ?_⟩
      rw [show j.val + 1 = 2 * k + 1 by omega, Nat.mod_self, hi']

private lemma oddCycle_no_triangle {k : ℕ} (hk : 2 ≤ k) (a b c : Fin (2 * k + 1))
    (hab : (oddCycleGraph k).Adj a b) (hbc : (oddCycleGraph k).Adj b c)
    (hca : (oddCycleGraph k).Adj c a) : False := by
  rw [oddCycle_adj_step hk] at hab hbc hca
  rcases hab with (h1 | ⟨h1a, h1b⟩) | (h1 | ⟨h1b, h1a⟩) <;>
  rcases hbc with (h2 | ⟨h2b, h2c⟩) | (h2 | ⟨h2c, h2b⟩) <;>
  rcases hca with (h3 | ⟨h3c, h3a⟩) | (h3 | ⟨h3a, h3c⟩) <;>
  omega

private lemma not_hasInducedCopy_oddCycle_of_isPerfect {V : Type} {G : SimpleGraph V}
    (hP : IsPerfect G) (k : ℕ) (hk : 2 ≤ k) : ¬ HasInducedCopy (oddCycleGraph k) G := by
  rintro ⟨f, hfinj, hfadj⟩
  let S : Finset V := Finset.univ.image f
  obtain ⟨K, col, hKS, hKclq, hcol⟩ := hP S
  have hKle : K.card ≤ 2 := by
    by_contra hgt
    have h3 : 2 < K.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hcard_er : 0 < ((K.erase u).erase v).card := by
      have h1 : (K.erase u).card = K.card - 1 := Finset.card_erase_of_mem hu
      have hv1 : v ∈ K.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
      have h2 : ((K.erase u).erase v).card = (K.erase u).card - 1 := Finset.card_erase_of_mem hv1
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwK : w ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    rcases Finset.mem_image.mp (hKS hu) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (hKS hv) with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp (hKS hwK) with ⟨c, _, rfl⟩
    exact oddCycle_no_triangle hk a b c
      ((hfadj a b).mp (hKclq _ hu _ hv huv))
      ((hfadj b c).mp (hKclq _ hv _ hwK hwv.symm))
      ((hfadj c a).mp (hKclq _ hwK _ hu hwu))
  let c : Fin (2 * k + 1) → Fin K.card :=
    fun i => col ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have h01_adj : (oddCycleGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [oddCycle_adj_step hk]
    exact Or.inl (Or.inl rfl)
  have hc01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ :=
    hcol _ _ ((hfadj _ _).mpr h01_adj)
  have hKge : 2 ≤ K.card := by
    by_contra hlt
    have h0 := (c ⟨0, by omega⟩).isLt
    have h1 := (c ⟨1, by omega⟩).isLt
    exact hc01 (Fin.ext (by omega))
  have hKeq : K.card = 2 := by omega
  have hval_dich : ∀ x : Fin K.card, x = c ⟨0, by omega⟩ ∨ x = c ⟨1, by omega⟩ := by
    intro x
    have hx := x.isLt
    have h0 := (c ⟨0, by omega⟩).isLt
    have h1 := (c ⟨1, by omega⟩).isLt
    have hne : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val := fun h => hc01 (Fin.ext h)
    by_cases h : x.val = (c ⟨0, by omega⟩).val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  have hparity : ∀ (t : ℕ) (ht : t < 2 * k + 1),
      c ⟨t, ht⟩ = if t % 2 = 0 then c ⟨0, by omega⟩ else c ⟨1, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ht' : t < 2 * k + 1 := by omega
      have hadj : (oddCycleGraph k).Adj ⟨t, ht'⟩ ⟨t + 1, ht⟩ := by
        rw [oddCycle_adj_step hk]
        exact Or.inl (Or.inl rfl)
      have hne : c ⟨t, ht'⟩ ≠ c ⟨t + 1, ht⟩ := hcol _ _ ((hfadj _ _).mpr hadj)
      rw [ih ht'] at hne
      rcases hval_dich (c ⟨t + 1, ht⟩) with h0 | h1
      · by_cases hp : t % 2 = 0
        · rw [if_pos hp] at hne; exact (hne h0.symm).elim
        · have hp1 : (t + 1) % 2 = 0 := by omega
          rw [if_pos hp1]; exact h0
      · by_cases hp : t % 2 = 0
        · have hp1 : ¬ (t + 1) % 2 = 0 := by omega
          rw [if_neg hp1]; exact h1
        · rw [if_neg hp] at hne; exact (hne h1.symm).elim
  have h2k_eq : c ⟨2 * k, by omega⟩ = c ⟨0, by omega⟩ := by
    have := hparity (2 * k) (by omega)
    simpa [Nat.mul_mod_right] using this
  have h2k0_adj : (oddCycleGraph k).Adj ⟨2 * k, by omega⟩ ⟨0, by omega⟩ := by
    rw [oddCycle_adj_step hk]
    exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  exact hcol _ _ ((hfadj _ _).mpr h2k0_adj) h2k_eq

/-! ### Section 2: Theorem 2 — Exponential Family of Self-Complementary Split Graphs -/

private def revFin {n : ℕ} (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.val, by omega⟩

private def splitCrossAdj {n : ℕ} (M : Fin n → Fin n → Bool) (i j : Fin (2 * n)) : Bool :=
  if hi : i.val < n then
    if hj : j.val < n then
      M ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else
      !(M ⟨2 * n - 1 - j.val, by omega⟩ ⟨i.val, hi⟩)
  else
    if hj : j.val < n then
      !(M ⟨j.val, hj⟩ ⟨2 * n - 1 - i.val, by omega⟩)
    else
      M ⟨2 * n - 1 - i.val, by omega⟩ ⟨2 * n - 1 - j.val, by omega⟩

private lemma splitCrossAdj_rot {n : ℕ} (M : Fin n → Fin n → Bool) (i j : Fin (2 * n)) :
    splitCrossAdj M (revFin j) i = !(splitCrossAdj M i j) := by
  unfold splitCrossAdj revFin
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · have h1 : ¬ (2 * n - 1 - j.val < n) := by omega
    simp only [hi, hj, h1, ↓reduceDIte]
    have heq : 2 * n - 1 - (2 * n - 1 - j.val) = j.val := by omega
    simp [heq]
  · have h1 : 2 * n - 1 - j.val < n := by omega
    simp only [hi, hj, h1, ↓reduceDIte, Bool.not_not]
  · have h1 : ¬ (2 * n - 1 - j.val < n) := by omega
    simp only [hi, hj, h1, ↓reduceDIte, Bool.not_not]
    have heq : 2 * n - 1 - (2 * n - 1 - j.val) = j.val := by omega
    simp [heq]
  · have h1 : 2 * n - 1 - j.val < n := by omega
    simp only [hi, hj, h1, ↓reduceDIte]

private def splitGraph {n : ℕ} (M : Fin n → Fin n → Bool) :
    SimpleGraph (Fin (2 * n) ⊕ Fin (2 * n)) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl i, Sum.inr j => splitCrossAdj M i j = true
    | Sum.inr j, Sum.inl i => splitCrossAdj M i j = true
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only at h
    exact h rfl⟩

private def splitPhi (n : ℕ) :
    (Fin (2 * n) ⊕ Fin (2 * n)) ≃ (Fin (2 * n) ⊕ Fin (2 * n)) where
  toFun
    | Sum.inl i => Sum.inr i
    | Sum.inr i => Sum.inl (revFin i)
  invFun
    | Sum.inl i => Sum.inr (revFin i)
    | Sum.inr i => Sum.inl i
  left_inv x := by
    cases x with
    | inl i => rfl
    | inr i =>
      simp only [revFin]
      congr 1
      ext
      dsimp
      omega
  right_inv x := by
    cases x with
    | inl i =>
      simp only [revFin]
      congr 1
      ext
      dsimp
      omega
    | inr i => rfl

private lemma splitPhi_inl {n : ℕ} (i : Fin (2 * n)) :
    splitPhi n (Sum.inl i) = Sum.inr i := rfl

private lemma splitPhi_inr {n : ℕ} (i : Fin (2 * n)) :
    splitPhi n (Sum.inr i) = Sum.inl (revFin i) := rfl

private lemma splitGraph_selfComp {n : ℕ} (M : Fin n → Fin n → Bool) :
    IsSelfComplementary (splitGraph M) := by
  refine ⟨{
    toEquiv := splitPhi n
    map_rel_iff' := fun {u v} => by
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          simp only [splitPhi_inl, SimpleGraph.compl_adj, splitGraph, ne_eq, Sum.inr.injEq,
            not_false_eq_true, and_true]
        | inr j =>
          simp only [splitPhi_inl, splitPhi_inr, SimpleGraph.compl_adj, splitGraph, ne_eq,
            reduceCtorEq, not_false_eq_true, true_and, splitCrossAdj_rot]
          cases splitCrossAdj M i j <;> simp
      | inr i =>
        cases v with
        | inl j =>
          simp only [splitPhi_inl, splitPhi_inr, SimpleGraph.compl_adj, splitGraph, ne_eq,
            reduceCtorEq, not_false_eq_true, true_and, splitCrossAdj_rot]
          cases splitCrossAdj M j i <;> simp
        | inr j =>
          simp only [splitPhi_inr, SimpleGraph.compl_adj, splitGraph, ne_eq, Sum.inl.injEq,
            iff_false, not_and, not_not]
          intro h
          exact h
  }⟩

private lemma splitGraph_perfect {n : ℕ} (M : Fin n → Fin n → Bool) :
    IsPerfect (splitGraph M) := by
  intro S
  let A : Finset (Fin (2 * n) ⊕ Fin (2 * n)) := S.filter (fun x => x.isLeft = true)
  let B : Finset (Fin (2 * n) ⊕ Fin (2 * n)) := S.filter (fun x => x.isRight = true)
  have hA_clq : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (splitGraph M).Adj u v := by
    intro u hu v hv huv
    have huL : u.isLeft = true := (Finset.mem_filter.mp hu).2
    have hvL : v.isLeft = true := (Finset.mem_filter.mp hv).2
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        exact fun h => huv (congr_arg Sum.inl h)
      | inr j => simp at hvL
    | inr i => simp at huL
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ (splitGraph M).Adj u v := by
    intro u hu v hv hadj
    have huR : u.isRight = true := (Finset.mem_filter.mp hu).2
    have hvR : v.isRight = true := (Finset.mem_filter.mp hv).2
    cases u with
    | inl i => simp at huR
    | inr i =>
      cases v with
      | inl j => simp at hvR
      | inr j => exact hadj
  have hmem_or : ∀ x ∈ S, x ∈ A ∨ x ∈ B := by
    intro x hx
    cases x with
    | inl i => exact Or.inl (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    | inr j => exact Or.inr (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  have hdisj : ∀ x, x ∈ A → x ∉ B := by
    intro x hxA hxB
    cases x with
    | inl _ => simp [B] at hxB
    | inr _ => simp [A] at hxA
  let eA : {x // x ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  by_cases hdom : ∃ b ∈ B, ∀ a ∈ A, (splitGraph M).Adj b a
  · rcases hdom with ⟨b, hbB, hbadj⟩
    have hbS : b ∈ S := (Finset.mem_filter.mp hbB).1
    have hbNotA : b ∉ A := fun h => hdisj b h hbB
    let K := insert b A
    have hKcard : K.card = A.card + 1 := Finset.card_insert_of_notMem hbNotA
    refine ⟨K, fun x =>
      if hxA : x.1 ∈ A then ⟨(eA ⟨x.1, hxA⟩).val, by omega⟩
      else ⟨A.card, by omega⟩, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact hbS
      · exact (Finset.mem_filter.mp hxA).1
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huA <;>
      rcases Finset.mem_insert.mp hv with rfl | hvA
      · exact (huv rfl).elim
      · exact hbadj v hvA
      · exact ((splitGraph M).adj_comm _ _).mp (hbadj u huA)
      · exact hA_clq u huA v hvA huv
    · intro u v huv hcol
      by_cases huA : u.1 ∈ A <;> by_cases hvA : v.1 ∈ A
      · simp only [huA, hvA, ↓reduceDIte, Fin.mk.injEq] at hcol
        have heq : eA ⟨u.1, huA⟩ = eA ⟨v.1, hvA⟩ := Fin.ext hcol
        have heq' : (⟨u.1, huA⟩ : {x // x ∈ A}) = ⟨v.1, hvA⟩ := eA.injective heq
        have : u.1 = v.1 := Subtype.mk.inj heq'
        exact (splitGraph M).loopless.irrefl u.1 (this ▸ huv)
      · simp only [huA, hvA, ↓reduceDIte, Fin.mk.injEq] at hcol
        exact absurd hcol (ne_of_lt (eA ⟨u.1, huA⟩).isLt)
      · simp only [huA, hvA, ↓reduceDIte, Fin.mk.injEq] at hcol
        exact absurd hcol.symm (ne_of_lt (eA ⟨v.1, hvA⟩).isLt)
      · have huB : u.1 ∈ B := (hmem_or u.1 u.2).resolve_left huA
        have hvB : v.1 ∈ B := (hmem_or v.1 v.2).resolve_left hvA
        exact hB_indep u.1 huB v.1 hvB huv
  · have hdom' : ∀ b ∈ B, ∃ a ∈ A, ¬ (splitGraph M).Adj b a := by
      intro b hb
      by_contra h
      apply hdom
      refine ⟨b, hb, fun a ha => ?_⟩
      by_contra hnot
      exact h ⟨a, ha, hnot⟩
    refine ⟨A, fun x =>
      if hxA : x.1 ∈ A then eA ⟨x.1, hxA⟩
      else
        let hxB : x.1 ∈ B := (hmem_or x.1 x.2).resolve_left hxA
        eA ⟨Classical.choose (hdom' x.1 hxB), (Classical.choose_spec (hdom' x.1 hxB)).1⟩,
      ?_, ?_, ?_⟩
    · exact Finset.filter_subset _ _
    · exact hA_clq
    · intro u v huv hcol
      by_cases huA : u.1 ∈ A <;> by_cases hvA : v.1 ∈ A
      · simp only [huA, hvA, ↓reduceDIte] at hcol
        have heq' : (⟨u.1, huA⟩ : {x // x ∈ A}) = ⟨v.1, hvA⟩ := eA.injective hcol
        have : u.1 = v.1 := Subtype.mk.inj heq'
        exact (splitGraph M).loopless.irrefl u.1 (this ▸ huv)
      · simp only [huA, hvA, ↓reduceDIte] at hcol
        have hvB : v.1 ∈ B := (hmem_or v.1 v.2).resolve_left hvA
        have heq' : (⟨u.1, huA⟩ : {x // x ∈ A}) =
            ⟨Classical.choose (hdom' v.1 hvB), (Classical.choose_spec (hdom' v.1 hvB)).1⟩ :=
          eA.injective hcol
        have heq : u.1 = Classical.choose (hdom' v.1 hvB) := Subtype.mk.inj heq'
        have hnotadj := (Classical.choose_spec (hdom' v.1 hvB)).2
        exact hnotadj (heq ▸ ((splitGraph M).adj_comm _ _).mp huv)
      · simp only [huA, hvA, ↓reduceDIte] at hcol
        have huB : u.1 ∈ B := (hmem_or u.1 u.2).resolve_left huA
        have heq' : (⟨Classical.choose (hdom' u.1 huB), (Classical.choose_spec (hdom' u.1 huB)).1⟩ :
            {x // x ∈ A}) = ⟨v.1, hvA⟩ := eA.injective hcol
        have heq : Classical.choose (hdom' u.1 huB) = v.1 := Subtype.mk.inj heq'
        have hnotadj := (Classical.choose_spec (hdom' u.1 huB)).2
        exact hnotadj (heq ▸ huv)
      · have huB : u.1 ∈ B := (hmem_or u.1 u.2).resolve_left huA
        have hvB : v.1 ∈ B := (hmem_or v.1 v.2).resolve_left hvA
        exact hB_indep u.1 huB v.1 hvB huv

private lemma splitGraph_injective (n : ℕ) :
    Function.Injective (splitGraph (n := n)) := by
  intro M₁ M₂ h
  funext a b
  have h1 := congr_arg (fun G : SimpleGraph (Fin (2 * n) ⊕ Fin (2 * n)) =>
    G.Adj (Sum.inl ⟨a.val, by omega⟩) (Sum.inr ⟨b.val, by omega⟩)) h
  have h2 : (M₁ a b = true) ↔ (M₂ a b = true) := by
    simpa [splitGraph, splitCrossAdj, a.isLt, b.isLt] using eq_iff_iff.mp h1
  cases hM1 : M₁ a b <;> cases hM2 : M₂ a b <;> simp_all

/-- Theorem 2: On `Fin (4 * n)`, there are `2 ^ (n ^ 2)` distinct self-complementary graphs
that are both Berge and perfect. -/
private lemma theorem2 (n : ℕ) :
    ∃ S : Finset (SimpleGraph (Fin (4 * n))),
      S.card = 2 ^ (n ^ 2) ∧ ∀ G ∈ S, IsSelfComplementary G ∧ IsBerge G ∧ IsPerfect G := by
  let e : (Fin (2 * n) ⊕ Fin (2 * n)) ≃ Fin (4 * n) :=
    Fintype.equivOfCardEq (by simp; omega)
  let emb : (Fin n → Fin n → Bool) → SimpleGraph (Fin (4 * n)) :=
    fun M => SimpleGraph.comap e.symm (splitGraph M)
  have hemb_inj : Function.Injective emb :=
    (comap_symm_injective e).comp (splitGraph_injective n)
  refine ⟨Finset.univ.image emb, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, sq]
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨M, _, rfl⟩
    have hiso := transportIso e (splitGraph M)
    have hSC : IsSelfComplementary (emb M) := iso_selfComp hiso (splitGraph_selfComp M)
    have hP : IsPerfect (emb M) := iso_perfect hiso (splitGraph_perfect M)
    have hB : IsBerge (emb M) :=
      (selfComp_berge_iff (emb M) hSC).mpr (fun k hk =>
        not_hasInducedCopy_oddCycle_of_isPerfect hP k hk)
    exact ⟨hSC, hB, hP⟩

/-! ### Section 3: Theorem 3 — Infinite Family of Self-Complementary Imperfect Graphs -/

private def imperfectGraph (n : ℕ) :
    SimpleGraph (Option (Fin (2 * n) ⊕ Fin (2 * n))) where
  Adj u v := match u, v with
    | none, none => False
    | none, some (Sum.inl i) => i.val = 0 ∨ i.val = 2 * n - 1
    | some (Sum.inl i), none => i.val = 0 ∨ i.val = 2 * n - 1
    | none, some (Sum.inr i) => ¬ (i.val = 0 ∨ i.val = 2 * n - 1)
    | some (Sum.inr i), none => ¬ (i.val = 0 ∨ i.val = 2 * n - 1)
    | some (Sum.inl i), some (Sum.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | some (Sum.inr i), some (Sum.inr j) => i ≠ j ∧ ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | some (Sum.inl i), some (Sum.inr j) => i.val % 2 = j.val % 2
    | some (Sum.inr j), some (Sum.inl i) => i.val % 2 = j.val % 2
  symm := ⟨fun u v h => by
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some v => cases v <;> exact h
    | some u =>
      cases v with
      | none => cases u <;> exact h
      | some v =>
        cases u <;> cases v <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · exact ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some u =>
      cases u with
      | inl i => simp only at h; omega
      | inr i => exact h.1 rfl⟩

private def imperfectPsi (n : ℕ) :
    Option (Fin (2 * n) ⊕ Fin (2 * n)) ≃ Option (Fin (2 * n) ⊕ Fin (2 * n)) :=
  Equiv.optionCongr (splitPhi n)

private lemma imperfectGraph_selfComp (n : ℕ) :
    IsSelfComplementary (imperfectGraph n) := by
  have hnone : imperfectPsi n none = none := rfl
  have hinl : ∀ i : Fin (2 * n), imperfectPsi n (some (Sum.inl i)) = some (Sum.inr i) :=
    fun _ => rfl
  have hinr : ∀ i : Fin (2 * n), imperfectPsi n (some (Sum.inr i)) = some (Sum.inl (revFin i)) :=
    fun _ => rfl
  refine ⟨{
    toEquiv := imperfectPsi n
    map_rel_iff' := fun {u v} => by
      cases u with
      | none =>
        cases v with
        | none => simp [hnone, imperfectGraph]
        | some v =>
          cases v with
          | inl i =>
            simp only [hnone, hinl, SimpleGraph.compl_adj, imperfectGraph, ne_eq, reduceCtorEq,
              not_false_eq_true, true_and, not_not]
          | inr i =>
            simp only [hnone, hinr, SimpleGraph.compl_adj, imperfectGraph, ne_eq, reduceCtorEq,
              not_false_eq_true, true_and, revFin]
            have hi := i.isLt
            constructor <;> intro h <;> omega
      | some u =>
        cases v with
        | none =>
          cases u with
          | inl i =>
            simp only [hnone, hinl, SimpleGraph.compl_adj, imperfectGraph, ne_eq, reduceCtorEq,
              not_false_eq_true, true_and, not_not]
          | inr i =>
            simp only [hnone, hinr, SimpleGraph.compl_adj, imperfectGraph, ne_eq, reduceCtorEq,
              not_false_eq_true, true_and, revFin]
            have hi := i.isLt
            constructor <;> intro h <;> omega
        | some v =>
          cases u with
          | inl i =>
            cases v with
            | inl j =>
              simp only [hinl, SimpleGraph.compl_adj, imperfectGraph, ne_eq, Option.some.injEq,
                Sum.inr.injEq, not_and, not_not]
              constructor
              · rintro ⟨hne, himp⟩
                exact himp hne
              · intro h
                refine ⟨by intro heq; subst heq; omega, fun _ => h⟩
            | inr j =>
              simp only [hinl, hinr, SimpleGraph.compl_adj, imperfectGraph, ne_eq, Option.some.injEq,
                reduceCtorEq, not_false_eq_true, true_and, revFin]
              have hj := j.isLt
              constructor <;> intro h <;> omega
          | inr i =>
            cases v with
            | inl j =>
              simp only [hinl, hinr, SimpleGraph.compl_adj, imperfectGraph, ne_eq, Option.some.injEq,
                reduceCtorEq, not_false_eq_true, true_and, revFin]
              have hi := i.isLt
              constructor <;> intro h <;> omega
            | inr j =>
              simp only [hinr, SimpleGraph.compl_adj, imperfectGraph, ne_eq, Option.some.injEq,
                Sum.inl.injEq, revFin]
              have hi := i.isLt
              have hj := j.isLt
              constructor
              · rintro ⟨hne, hnot⟩
                have hij : i ≠ j := fun h => hne (by simp [h])
                exact ⟨hij, fun h => hnot (by omega)⟩
              · rintro ⟨hij, hnot⟩
                refine ⟨?_, ?_⟩
                · intro hEq
                  apply hij
                  have := congr_arg Fin.val hEq
                  dsimp only at this
                  exact Fin.ext (by omega)
                · intro h
                  apply hnot
                  omega
  }⟩

private lemma imperfectGraph_has_oddCycle (n : ℕ) (hn : 2 ≤ n) :
    HasInducedCopy (oddCycleGraph n) (imperfectGraph n) := by
  let f : Fin (2 * n + 1) → Option (Fin (2 * n) ⊕ Fin (2 * n)) := fun t =>
    if ht : t.val = 0 then none else some (Sum.inl ⟨t.val - 1, by omega⟩)
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
  · intro a b
    rw [oddCycle_adj_step hn]
    dsimp only [f]
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · simp only [ha, hb, ↓reduceDIte, imperfectGraph]
      constructor
      · intro h; exact h.elim
      · rintro ((h | ⟨h1, _⟩) | (h | ⟨h1, _⟩)) <;> omega
    · simp only [ha, hb, ↓reduceDIte, imperfectGraph]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨by omega, trivial⟩)
      · rintro ((h | ⟨h1, _⟩) | (h | ⟨h1, _⟩))
        · exact Or.inl (by omega)
        · omega
        · omega
        · exact Or.inr (by omega)
    · simp only [ha, hb, ↓reduceDIte, imperfectGraph]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (Or.inr ⟨by omega, trivial⟩)
      · rintro ((h | ⟨h1, _⟩) | (h | ⟨h1, _⟩))
        · omega
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
        · omega
    · simp only [ha, hb, ↓reduceDIte, imperfectGraph]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
      · rintro ((h | ⟨_, h2⟩) | (h | ⟨_, h2⟩))
        · exact Or.inl (by omega)
        · exact h2.elim
        · exact Or.inr (by omega)
        · exact h2.elim

/-- Theorem 3: For every `n ≥ 2`, there exists a self-complementary graph on `4 * n + 1`
vertices that is neither Berge nor perfect. -/
private lemma theorem3 (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin (4 * n + 1)),
      IsSelfComplementary G ∧ ¬ IsBerge G ∧ ¬ IsPerfect G := by
  let e : Option (Fin (2 * n) ⊕ Fin (2 * n)) ≃ Fin (4 * n + 1) :=
    Fintype.equivOfCardEq (by simp; omega)
  let G := SimpleGraph.comap e.symm (imperfectGraph n)
  have hiso := transportIso e (imperfectGraph n)
  have hSC : IsSelfComplementary G := iso_selfComp hiso (imperfectGraph_selfComp n)
  have hcyc : HasInducedCopy (oddCycleGraph n) G :=
    (iso_hasInducedCopy hiso).mp (imperfectGraph_has_oddCycle n hn)
  have hnotB : ¬ IsBerge G := fun hB => (hB n hn).1 hcyc
  have hnotP : ¬ IsPerfect G := fun hP =>
    not_hasInducedCopy_oddCycle_of_isPerfect hP n hn hcyc
  exact ⟨G, hSC, hnotB, hnotP⟩

/-! ### Section 4: Theorem 4 — Almost All Self-Complementary Graphs Are Imperfect -/

private def rot4Equiv (n : ℕ) : (Fin n × ZMod 4) ≃ (Fin n × ZMod 4) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (1 : ZMod 4))

private lemma phiSelfComp_isSelfComp (n : ℕ) (G : SimpleGraph (Fin n × ZMod 4))
    (hG : IsPhiSelfComp n G) : IsSelfComplementary G := by
  refine ⟨{
    toEquiv := rot4Equiv n
    map_rel_iff' := fun {u v} => by
      by_cases huv : u = v
      · subst huv
        simp
      · simp only [SimpleGraph.compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, huv,
          not_false_eq_true, true_and]
        have hrot : G.Adj (rot4 u) (rot4 v) ↔ ¬ G.Adj u v := hG u v huv
        have h' : (rot4Equiv n u) = rot4 u := rfl
        have h'' : (rot4Equiv n v) = rot4 v := rfl
        rw [h', h'']
        tauto
  }⟩

private def evenZ4 (r : ZMod 4) : Bool :=
  (r == 0) || (r == 2)

private lemma evenZ4_add_one (r : ZMod 4) : evenZ4 (r + 1) = !(evenZ4 r) := by
  fin_cases r <;> decide

private abbrev PairLT (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private abbrev OrbitBits (n : ℕ) :=
  (Fin n → Bool) × (Fin n → Bool) × (PairLT n → ZMod 4 → Bool)

private def phiAdjSame (a d : Bool) (r₁ r₂ : ZMod 4) : Bool :=
  if r₂ - r₁ == 1 then
    if evenZ4 r₁ then a else !a
  else if r₁ - r₂ == 1 then
    if evenZ4 r₂ then a else !a
  else if r₂ - r₁ == 2 then
    if evenZ4 r₁ then d else !d
  else
    false

private lemma phiAdjSame_symm (a d : Bool) (r₁ r₂ : ZMod 4) :
    phiAdjSame a d r₁ r₂ = phiAdjSame a d r₂ r₁ := by
  fin_cases r₁ <;> fin_cases r₂ <;> cases a <;> cases d <;> decide

private lemma phiAdjSame_self (a d : Bool) (r : ZMod 4) :
    phiAdjSame a d r r = false := by
  fin_cases r <;> cases a <;> cases d <;> decide

private lemma phiAdjSame_rot (a d : Bool) (r₁ r₂ : ZMod 4) (h : r₁ ≠ r₂) :
    phiAdjSame a d (r₁ + 1) (r₂ + 1) = !(phiAdjSame a d r₁ r₂) := by
  fin_cases r₁ <;> fin_cases r₂ <;> first | exact (h rfl).elim | (cases a <;> cases d <;> decide)

private def phiAdjBool {n : ℕ} (bits : OrbitBits n) (u v : Fin n × ZMod 4) : Bool :=
  if hlt : u.1 < v.1 then
    if evenZ4 u.2 then bits.2.2 ⟨(u.1, v.1), hlt⟩ (v.2 - u.2)
    else !(bits.2.2 ⟨(u.1, v.1), hlt⟩ (v.2 - u.2))
  else if hgt : v.1 < u.1 then
    if evenZ4 v.2 then bits.2.2 ⟨(v.1, u.1), hgt⟩ (u.2 - v.2)
    else !(bits.2.2 ⟨(v.1, u.1), hgt⟩ (u.2 - v.2))
  else
    phiAdjSame (bits.1 u.1) (bits.2.1 u.1) u.2 v.2

private lemma phiAdjBool_symm {n : ℕ} (bits : OrbitBits n) (u v : Fin n × ZMod 4) :
    phiAdjBool bits u v = phiAdjBool bits v u := by
  unfold phiAdjBool
  by_cases hlt : u.1 < v.1
  · have hgt : ¬ (v.1 < u.1) := lt_asymm hlt
    simp only [hlt, hgt, ↓reduceDIte]
  · by_cases hgt : v.1 < u.1
    · simp only [hlt, hgt, ↓reduceDIte]
    · have heq : u.1 = v.1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      simp only [hlt, hgt, ↓reduceDIte]
      rw [heq]
      exact phiAdjSame_symm _ _ _ _

private lemma phiAdjBool_self {n : ℕ} (bits : OrbitBits n) (u : Fin n × ZMod 4) :
    phiAdjBool bits u u = false := by
  unfold phiAdjBool
  simp only [lt_self_iff_false, ↓reduceDIte]
  exact phiAdjSame_self _ _ _

private lemma phiAdjBool_rot4 {n : ℕ} (bits : OrbitBits n) (u v : Fin n × ZMod 4) (huv : u ≠ v) :
    phiAdjBool bits (rot4 u) (rot4 v) = !(phiAdjBool bits u v) := by
  unfold phiAdjBool rot4
  dsimp only
  by_cases hlt : u.1 < v.1
  · simp only [hlt, ↓reduceDIte, add_sub_add_right_eq_sub, evenZ4_add_one]
    cases evenZ4 u.2 <;> simp
  · by_cases hgt : v.1 < u.1
    · simp only [hlt, hgt, ↓reduceDIte, add_sub_add_right_eq_sub, evenZ4_add_one]
      cases evenZ4 v.2 <;> simp
    · have heq : u.1 = v.1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      have hrne : u.2 ≠ v.2 := fun hr => huv (Prod.ext heq hr)
      simp only [hlt, hgt, ↓reduceDIte]
      exact phiAdjSame_rot _ _ u.2 v.2 hrne

private def mkPhiGraph (n : ℕ) (bits : OrbitBits n) : SimpleGraph (Fin n × ZMod 4) where
  Adj u v := phiAdjBool bits u v = true
  symm := ⟨fun u v h => by rw [phiAdjBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [phiAdjBool_self] at h; exact Bool.false_ne_true h⟩

private lemma mkPhiGraph_isPhiSelfComp (n : ℕ) (bits : OrbitBits n) :
    IsPhiSelfComp n (mkPhiGraph n bits) := by
  intro u v huv
  change (phiAdjBool bits (rot4 u) (rot4 v) = true) ↔ ¬ (phiAdjBool bits u v = true)
  rw [phiAdjBool_rot4 bits u v huv]
  cases phiAdjBool bits u v <;> simp

private noncomputable def bitsOfPhiGraph (n : ℕ) (G : SimpleGraph (Fin n × ZMod 4)) : OrbitBits n :=
  (fun b => decide (G.Adj (b, 0) (b, 1)),
   fun b => decide (G.Adj (b, 0) (b, 2)),
   fun p δ => decide (G.Adj (p.1.1, 0) (p.1.2, δ)))

private lemma bitsOf_mkPhiGraph (n : ℕ) (bits : OrbitBits n) :
    bitsOfPhiGraph n (mkPhiGraph n bits) = bits := by
  rcases bits with ⟨a, d, e⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext b
    unfold bitsOfPhiGraph mkPhiGraph phiAdjBool
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hsame : phiAdjSame (a b) (d b) 0 1 = a b := by cases a b <;> cases d b <;> decide
    rw [hsame]
    cases a b <;> simp
  · funext b
    unfold bitsOfPhiGraph mkPhiGraph phiAdjBool
    simp only [lt_self_iff_false, ↓reduceDIte]
    have hsame : phiAdjSame (a b) (d b) 0 2 = d b := by cases a b <;> cases d b <;> decide
    rw [hsame]
    cases d b <;> simp
  · funext p δ
    rcases p with ⟨⟨b₁, b₂⟩, hlt⟩
    unfold bitsOfPhiGraph mkPhiGraph phiAdjBool
    have he0 : evenZ4 0 = true := by decide
    simp only [hlt, ↓reduceDIte, he0, ↓reduceIte, sub_zero]
    cases e ⟨(b₁, b₂), hlt⟩ δ <;> simp

private lemma phiSelfComp_shift {n : ℕ} {G : SimpleGraph (Fin n × ZMod 4)}
    (hG : IsPhiSelfComp n G) (u v : Fin n × ZMod 4) (huv : u ≠ v) :
    (G.Adj (u.1, u.2 + 1) (v.1, v.2 + 1) ↔ ¬ G.Adj u v) ∧
    (G.Adj (u.1, u.2 + 2) (v.1, v.2 + 2) ↔ G.Adj u v) ∧
    (G.Adj (u.1, u.2 + 3) (v.1, v.2 + 3) ↔ ¬ G.Adj u v) := by
  have h1 : G.Adj (u.1, u.2 + 1) (v.1, v.2 + 1) ↔ ¬ G.Adj u v := hG u v huv
  have huv1 : (u.1, u.2 + 1) ≠ (v.1, v.2 + 1) := by
    intro h
    apply huv
    have hfst : u.1 = v.1 := (Prod.mk.inj h).1
    have hsnd : u.2 + 1 = v.2 + 1 := (Prod.mk.inj h).2
    exact Prod.ext hfst (add_right_cancel hsnd)
  have h2 : G.Adj (u.1, u.2 + 2) (v.1, v.2 + 2) ↔ G.Adj u v := by
    have := hG (u.1, u.2 + 1) (v.1, v.2 + 1) huv1
    have ha : u.2 + 1 + 1 = u.2 + 2 := by ring
    have hb : v.2 + 1 + 1 = v.2 + 2 := by ring
    simp only [rot4, ha, hb] at this
    tauto
  have huv2 : (u.1, u.2 + 2) ≠ (v.1, v.2 + 2) := by
    intro h
    apply huv
    have hfst : u.1 = v.1 := (Prod.mk.inj h).1
    have hsnd : u.2 + 2 = v.2 + 2 := (Prod.mk.inj h).2
    exact Prod.ext hfst (add_right_cancel hsnd)
  have h3 : G.Adj (u.1, u.2 + 3) (v.1, v.2 + 3) ↔ ¬ G.Adj u v := by
    have := hG (u.1, u.2 + 2) (v.1, v.2 + 2) huv2
    have ha : u.2 + 2 + 1 = u.2 + 3 := by ring
    have hb : v.2 + 2 + 1 = v.2 + 3 := by ring
    simp only [rot4, ha, hb] at this
    tauto
  exact ⟨h1, h2, h3⟩

private lemma zmod4_cases (r : ZMod 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma mkPhiGraph_bitsOf (n : ℕ) (G : SimpleGraph (Fin n × ZMod 4))
    (hG : IsPhiSelfComp n G) :
    mkPhiGraph n (bitsOfPhiGraph n G) = G := by
  ext ⟨b₁, r₁⟩ ⟨b₂, r₂⟩
  change (phiAdjBool (bitsOfPhiGraph n G) (b₁, r₁) (b₂, r₂) = true) ↔ G.Adj (b₁, r₁) (b₂, r₂)
  unfold phiAdjBool bitsOfPhiGraph
  dsimp only
  by_cases hlt : b₁ < b₂
  · simp only [hlt, ↓reduceDIte]
    have hne : ∀ δ : ZMod 4, (b₁, (0 : ZMod 4)) ≠ (b₂, δ) := by
      intro δ h
      exact (ne_of_lt hlt) (congr_arg Prod.fst h)
    have hsh := phiSelfComp_shift hG (b₁, 0) (b₂, r₂ - r₁) (hne _)
    dsimp only at hsh
    rcases zmod4_cases r₁ with rfl | rfl | rfl | rfl
    · have he0 : evenZ4 0 = true := by decide
      simp [he0]
    · have he1 : evenZ4 1 = false := by decide
      have h1 : G.Adj (b₁, 1) (b₂, r₂) ↔ ¬ G.Adj (b₁, 0) (b₂, r₂ - 1) := by
        simpa [sub_add_cancel] using hsh.1
      simp [he1, h1]
    · have he2 : evenZ4 2 = true := by decide
      have h2 : G.Adj (b₁, 2) (b₂, r₂) ↔ G.Adj (b₁, 0) (b₂, r₂ - 2) := by
        simpa [sub_add_cancel] using hsh.2.1
      simp [he2, h2]
    · have he3 : evenZ4 3 = false := by decide
      have h3 : G.Adj (b₁, 3) (b₂, r₂) ↔ ¬ G.Adj (b₁, 0) (b₂, r₂ - 3) := by
        simpa [sub_add_cancel] using hsh.2.2
      simp [he3, h3]
  · by_cases hgt : b₂ < b₁
    · simp only [hlt, hgt, ↓reduceDIte]
      have hne : ∀ δ : ZMod 4, (b₂, (0 : ZMod 4)) ≠ (b₁, δ) := by
        intro δ h
        exact (ne_of_lt hgt) (congr_arg Prod.fst h)
      have hsh := phiSelfComp_shift hG (b₂, 0) (b₁, r₁ - r₂) (hne _)
      dsimp only at hsh
      rw [G.adj_comm (b₁, r₁) (b₂, r₂)]
      rcases zmod4_cases r₂ with rfl | rfl | rfl | rfl
      · have he0 : evenZ4 0 = true := by decide
        simp [he0]
      · have he1 : evenZ4 1 = false := by decide
        have h1 : G.Adj (b₂, 1) (b₁, r₁) ↔ ¬ G.Adj (b₂, 0) (b₁, r₁ - 1) := by
          simpa [sub_add_cancel] using hsh.1
        simp [he1, h1]
      · have he2 : evenZ4 2 = true := by decide
        have h2 : G.Adj (b₂, 2) (b₁, r₁) ↔ G.Adj (b₂, 0) (b₁, r₁ - 2) := by
          simpa [sub_add_cancel] using hsh.2.1
        simp [he2, h2]
      · have he3 : evenZ4 3 = false := by decide
        have h3 : G.Adj (b₂, 3) (b₁, r₁) ↔ ¬ G.Adj (b₂, 0) (b₁, r₁ - 3) := by
          simpa [sub_add_cancel] using hsh.2.2
        simp [he3, h3]
    · have heq : b₁ = b₂ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      simp only [hlt, ↓reduceDIte]
      have hne01 : (b₁, (0 : ZMod 4)) ≠ (b₁, 1) := by
        intro h; have h2 : (0 : ZMod 4) = 1 := congr_arg Prod.snd h; exact absurd h2 (by decide)
      have hne02 : (b₁, (0 : ZMod 4)) ≠ (b₁, 2) := by
        intro h; have h2 : (0 : ZMod 4) = 2 := congr_arg Prod.snd h; exact absurd h2 (by decide)
      have hsh1 := phiSelfComp_shift hG (b₁, 0) (b₁, 1) hne01
      have hsh2 := phiSelfComp_shift hG (b₁, 0) (b₁, 2) hne02
      dsimp only at hsh1 hsh2
      have h01 : G.Adj (b₁, 1) (b₁, 2) ↔ ¬ G.Adj (b₁, 0) (b₁, 1) := by
        have := hsh1.1
        rw [show (0 : ZMod 4) + 1 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide] at this
        exact this
      have h02 : G.Adj (b₁, 2) (b₁, 3) ↔ G.Adj (b₁, 0) (b₁, 1) := by
        have := hsh1.2.1
        rw [show (0 : ZMod 4) + 2 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide] at this
        exact this
      have h03 : G.Adj (b₁, 3) (b₁, 0) ↔ ¬ G.Adj (b₁, 0) (b₁, 1) := by
        have := hsh1.2.2
        rw [show (0 : ZMod 4) + 3 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide] at this
        exact this
      have h13 : G.Adj (b₁, 1) (b₁, 3) ↔ ¬ G.Adj (b₁, 0) (b₁, 2) := by
        have := hsh2.1
        rw [show (0 : ZMod 4) + 1 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide] at this
        exact this
      rcases zmod4_cases r₁ with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases r₂ with rfl | rfl | rfl | rfl
      · simp [phiAdjSame_self]
      · have hs : ∀ a d : Bool, phiAdjSame a d 0 1 = a := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp
      · have hs : ∀ a d : Bool, phiAdjSame a d 0 2 = d := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp
      · have hs : ∀ a d : Bool, phiAdjSame a d 0 3 = !a := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 0) (b₁, 3)]; simp [h03]
      · have hs : ∀ a d : Bool, phiAdjSame a d 1 0 = a := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 1) (b₁, 0)]; simp
      · simp [phiAdjSame_self]
      · have hs : ∀ a d : Bool, phiAdjSame a d 1 2 = !a := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp [h01]
      · have hs : ∀ a d : Bool, phiAdjSame a d 1 3 = !d := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp [h13]
      · have hs : ∀ a d : Bool, phiAdjSame a d 2 0 = d := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 2) (b₁, 0)]; simp
      · have hs : ∀ a d : Bool, phiAdjSame a d 2 1 = !a := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 2) (b₁, 1)]; simp [h01]
      · simp [phiAdjSame_self]
      · have hs : ∀ a d : Bool, phiAdjSame a d 2 3 = a := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp [h02]
      · have hs : ∀ a d : Bool, phiAdjSame a d 3 0 = !a := by intro a d; cases a <;> cases d <;> decide
        rw [hs]; simp [h03]
      · have hs : ∀ a d : Bool, phiAdjSame a d 3 1 = !d := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 3) (b₁, 1)]; simp [h13]
      · have hs : ∀ a d : Bool, phiAdjSame a d 3 2 = a := by intro a d; cases a <;> cases d <;> decide
        rw [hs, G.adj_comm (b₁, 3) (b₁, 2)]; simp [h02]
      · simp [phiAdjSame_self]

private noncomputable def orbitEquiv (n : ℕ) :
    OrbitBits n ≃ {G : SimpleGraph (Fin n × ZMod 4) // IsPhiSelfComp n G} where
  toFun bits := ⟨mkPhiGraph n bits, mkPhiGraph_isPhiSelfComp n bits⟩
  invFun G := bitsOfPhiGraph n G.1
  left_inv bits := bitsOf_mkPhiGraph n bits
  right_inv G := Subtype.ext (mkPhiGraph_bitsOf n G.1 G.2)

private lemma two_mul_card_pairLT (n : ℕ) : 2 * Fintype.card (PairLT n) = n * (n - 1) := by
  have h1 : Fintype.card (Fin n × Fin n) =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} +
      Fintype.card {p : Fin n × Fin n // p.1 = p.2} +
      Fintype.card {p : Fin n × Fin n // p.2 < p.1} := by
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)).card =
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
      have hunion : (Finset.univ : Finset (Fin n × Fin n)) =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
           Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪
          Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
        ext p
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hd1 : Disjoint
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (ne_of_lt (Finset.mem_filter.mp hp1).2) (Finset.mem_filter.mp hp2).2
      have hd2 : Disjoint
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
           Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hgt := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with hp | hp
        · exact lt_asymm (Finset.mem_filter.mp hp).2 hgt
        · exact (ne_of_lt hgt).symm (Finset.mem_filter.mp hp).2
      calc (Finset.univ : Finset (Fin n × Fin n)).card
          = ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
              Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪
             Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
            rw [← hunion]
        _ = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card +
            (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card +
            (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    simpa [Fintype.card_subtype] using hsplit
  have hsym : Fintype.card {p : Fin n × Fin n // p.2 < p.1} =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
    refine Fintype.card_congr ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨⟨b, a⟩, h⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨b, a⟩, h⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    have e : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
      ⟨fun ⟨⟨a, _⟩, _⟩ => a, fun a => ⟨⟨a, a⟩, rfl⟩,
       fun ⟨⟨a, b⟩, h⟩ => by dsimp at h; subst h; rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hsq : Fintype.card (Fin n × Fin n) = n * n := by simp
  rw [hsq, hsym, hdiag] at h1
  cases n with
  | zero => simp at h1 ⊢
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    change 2 * Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} = (m + 1) * m
    omega

private lemma card_phiSelfCompGraphs (n : ℕ) :
    (phiSelfCompGraphs n).card = 2 ^ (2 * n ^ 2) := by
  have hcard1 : (phiSelfCompGraphs n).card =
      Fintype.card {G : SimpleGraph (Fin n × ZMod 4) // IsPhiSelfComp n G} := by
    unfold phiSelfCompGraphs
    rw [Fintype.card_subtype]
  rw [hcard1, ← Fintype.card_congr (orbitEquiv n)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h2 := two_mul_card_pairLT n
  have hmul : 4 * Fintype.card (PairLT n) = 2 * (n * (n - 1)) := by omega
  cases n with
  | zero => simp at hmul ⊢
  | succ m =>
    have hsq : 2 * (m + 1) ^ 2 = (m + 1) + (m + 1) + 2 * ((m + 1) * m) := by ring
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hmul
    omega

private def embed5 (n : ℕ) : Fin (n / 5) × PairLT 5 → PairLT n × ZMod 4 :=
  fun ⟨t, ⟨⟨j₁, j₂⟩, hj⟩⟩ =>
    (⟨(⟨5 * t.val + j₁.val, by have := t.isLt; have := j₁.isLt; omega⟩,
       ⟨5 * t.val + j₂.val, by have := t.isLt; have := j₂.isLt; omega⟩), by
      have hj' : j₁.val < j₂.val := hj
      exact Fin.mk_lt_mk.mpr (by omega)⟩, (0 : ZMod 4))

private lemma embed5_injective (n : ℕ) : Function.Injective (embed5 n) := by
  rintro ⟨t₁, ⟨⟨a₁, b₁⟩, h₁⟩⟩ ⟨t₂, ⟨⟨a₂, b₂⟩, h₂⟩⟩ heq
  have hp := congr_arg (fun x : PairLT n × ZMod 4 => x.1.1) heq
  have hfst : 5 * t₁.val + a₁.val = 5 * t₂.val + a₂.val :=
    congr_arg (fun p : Fin n × Fin n => p.1.val) hp
  have hsnd : 5 * t₁.val + b₁.val = 5 * t₂.val + b₂.val :=
    congr_arg (fun p : Fin n × Fin n => p.2.val) hp
  have ht : t₁ = t₂ := Fin.ext (by omega)
  have ha : a₁ = a₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  subst ht; subst ha; subst hb
  rfl

private def c5Pattern : PairLT 5 → Bool :=
  fun ⟨⟨j₁, j₂⟩, _⟩ => decide ((j₁.val + 1) % 5 = j₂.val ∨ (j₂.val + 1) % 5 = j₁.val)

private lemma card_pairLT5 : Fintype.card (PairLT 5) = 10 := by
  have h := two_mul_card_pairLT 5
  omega

private lemma has_c5_of_pattern (n : ℕ) (bits : OrbitBits n) (t : Fin (n / 5))
    (hpat : ∀ q : PairLT 5, bits.2.2 (embed5 n (t, q)).1 (embed5 n (t, q)).2 = c5Pattern q) :
    HasInducedCopy (oddCycleGraph 2) (mkPhiGraph n bits) := by
  let f : Fin 5 → Fin n × ZMod 4 := fun j => (⟨5 * t.val + j.val, by omega⟩, (0 : ZMod 4))
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    have hval : 5 * t.val + a.val = 5 * t.val + b.val :=
      congr_arg (fun p : Fin n × ZMod 4 => p.1.val) hab
    exact Fin.ext (by omega)
  · intro a b
    change (phiAdjBool bits (f a) (f b) = true) ↔ (oddCycleGraph 2).Adj a b
    have he0 : evenZ4 0 = true := by decide
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hlt' : (f a).1 < (f b).1 := Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hlt; omega)
      have hsub : (f b).2 - (f a).2 = 0 := by simp [f]
      unfold phiAdjBool
      simp only [hlt', ↓reduceDIte, hsub, f, he0, ↓reduceIte]
      have hq := hpat ⟨(a, b), hlt⟩
      dsimp only [embed5, c5Pattern] at hq
      rw [hq]
      unfold oddCycleGraph
      simp [ne_of_lt hlt]
    · rw [phiAdjBool_self]
      simp
    · have hgt' : (f b).1 < (f a).1 := Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hgt; omega)
      have hnotlt' : ¬ ((f a).1 < (f b).1) := lt_asymm hgt'
      have hsub : (f a).2 - (f b).2 = 0 := by simp [f]
      unfold phiAdjBool
      simp only [hnotlt', hgt', ↓reduceDIte, hsub, f, he0, ↓reduceIte]
      have hq := hpat ⟨(b, a), hgt⟩
      dsimp only [embed5, c5Pattern] at hq
      rw [hq]
      unfold oddCycleGraph
      simp only [decide_eq_true_eq, ne_of_gt hgt, ne_eq, not_false_eq_true, true_and]
      tauto

private lemma card_c5_free_phiSelfComp (n : ℕ) :
    (((phiSelfCompGraphs n).filter (fun G => ¬ HasInducedCopy (oddCycleGraph 2) G)).card : ℝ) ≤
      (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ) := by
  let S_spec : Finset (PairLT n × ZMod 4) := Finset.univ.image (embed5 n)
  let RestIdx := {x : PairLT n × ZMod 4 // x ∉ S_spec}
  let splitIdx : (PairLT n × ZMod 4) ≃ (Fin (n / 5) × PairLT 5) ⊕ RestIdx :=
    (Equiv.sumCompl (· ∈ S_spec)).symm.trans
      (Equiv.sumCongr
        ((Equiv.ofInjective (embed5 n) (embed5_injective n)).trans
          (Equiv.subtypeEquivRight (by
            intro x
            simp [S_spec]))).symm
        (Equiv.refl RestIdx))
  let e_edge : (PairLT n → ZMod 4 → Bool) ≃
      ((Fin (n / 5) → PairLT 5 → Bool) × (RestIdx → Bool)) :=
    (Equiv.curry (PairLT n) (ZMod 4) Bool).symm.trans
      ((Equiv.arrowCongr splitIdx (Equiv.refl Bool)).trans
        ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
          (Equiv.prodCongr (Equiv.curry (Fin (n / 5)) (PairLT 5) Bool)
            (Equiv.refl _))))
  let e_bits : OrbitBits n ≃
      (Fin (n / 5) → PairLT 5 → Bool) × ((Fin n → Bool) × (Fin n → Bool) × (RestIdx → Bool)) :=
    { toFun := fun ⟨a, d, e⟩ => ((e_edge e).1, (a, d, (e_edge e).2))
      invFun := fun ⟨f, a, d, r⟩ => (a, d, e_edge.symm (f, r))
      left_inv := fun ⟨a, d, e⟩ => by simp
      right_inv := fun ⟨f, a, d, r⟩ => by simp }
  let proj (bits : OrbitBits n) : Fin (n / 5) → PairLT 5 → Bool := (e_bits bits).1
  have hproj_eq : ∀ (bits : OrbitBits n) (t : Fin (n / 5)) (q : PairLT 5),
      proj bits t q = bits.2.2 (embed5 n (t, q)).1 (embed5 n (t, q)).2 := by
    intro ⟨a, d, e⟩ t q
    change (e_edge e).1 t q = e (embed5 n (t, q)).1 (embed5 n (t, q)).2
    have hsplit : splitIdx.symm (Sum.inl (t, q)) = embed5 n (t, q) := by
      simp [splitIdx]
    have hval : (e_edge e).1 t q =
        ((Equiv.curry (PairLT n) (ZMod 4) Bool).symm e) (splitIdx.symm (Sum.inl (t, q))) := rfl
    rw [hval, hsplit]
    rfl
  let F := (phiSelfCompGraphs n).filter (fun G => ¬ HasInducedCopy (oddCycleGraph 2) G)
  let GoodTuple : Finset (Fin (n / 5) → PairLT 5 → Bool) :=
    Finset.univ.filter (fun f => ∀ t : Fin (n / 5), f t ≠ c5Pattern)
  let RestSet : Finset ((Fin n → Bool) × (Fin n → Bool) × (RestIdx → Bool)) := Finset.univ
  have hF_le : F.card ≤ GoodTuple.card * RestSet.card := by
    let ι : {G : SimpleGraph (Fin n × ZMod 4) // G ∈ F} →
        (Fin (n / 5) → PairLT 5 → Bool) × ((Fin n → Bool) × (Fin n → Bool) × (RestIdx → Bool)) :=
      fun ⟨G, _⟩ => e_bits (bitsOfPhiGraph n G)
    have hι_inj : Function.Injective ι := by
      rintro ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩ heq
      have hSC₁ : IsPhiSelfComp n G₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).2
      have hSC₂ : IsPhiSelfComp n G₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₂).1).2
      have hbits := e_bits.injective heq
      apply Subtype.ext
      dsimp only
      rw [← mkPhiGraph_bitsOf n G₁ hSC₁, ← mkPhiGraph_bitsOf n G₂ hSC₂, hbits]
    have hι_mem : ∀ x, ι x ∈ GoodTuple ×ˢ RestSet := by
      rintro ⟨G, hG⟩
      have hSC : IsPhiSelfComp n G := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
      have hnoC5 : ¬ HasInducedCopy (oddCycleGraph 2) G := (Finset.mem_filter.mp hG).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      intro t hEq
      apply hnoC5
      rw [← mkPhiGraph_bitsOf n G hSC]
      refine has_c5_of_pattern n (bitsOfPhiGraph n G) t fun q => ?_
      rw [← hproj_eq]
      exact congr_fun hEq q
    have h1 : F.card = Fintype.card {G // G ∈ F} := (Fintype.card_coe F).symm
    have h2 : Fintype.card {G // G ∈ F} ≤ (GoodTuple ×ˢ RestSet).card := by
      rw [← Finset.card_univ]
      calc (Finset.univ : Finset {G // G ∈ F}).card
          = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hι_inj).symm
        _ ≤ (GoodTuple ×ˢ RestSet).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hι_mem x)
    rw [h1, ← Finset.card_product]
    exact h2
  have hGood_card : GoodTuple.card = 1023 ^ (n / 5) := by
    have hbij : GoodTuple.card = Fintype.card (Fin (n / 5) → {p : PairLT 5 → Bool // p ≠ c5Pattern}) := by
      rw [← Fintype.card_coe GoodTuple]
      refine Fintype.card_congr
        ⟨fun ⟨f, hf⟩ t => ⟨f t, (Finset.mem_filter.mp hf).2 t⟩,
         fun g => ⟨fun t => (g t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => (g t).2⟩⟩,
         fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [hbij, Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card {p : PairLT 5 → Bool // p ≠ c5Pattern} = 1023 := by
      have h2 : Fintype.card (PairLT 5 → Bool) = 1024 := by
        rw [Fintype.card_fun, Fintype.card_bool, card_pairLT5]
        norm_num
      have h3 : Fintype.card {p : PairLT 5 → Bool // p ≠ c5Pattern} =
          Fintype.card (PairLT 5 → Bool) - Fintype.card {p : PairLT 5 → Bool // p = c5Pattern} :=
        Fintype.card_subtype_compl (fun p : PairLT 5 → Bool => p = c5Pattern)
      rw [h3, h2, Fintype.card_unique]
    rw [hsub]
  have hTotal_card : (phiSelfCompGraphs n).card = 1024 ^ (n / 5) * RestSet.card := by
    have h1 : (phiSelfCompGraphs n).card = Fintype.card (OrbitBits n) := by
      unfold phiSelfCompGraphs
      rw [← Fintype.card_subtype, ← Fintype.card_congr (orbitEquiv n)]
    rw [h1, Fintype.card_congr e_bits, Fintype.card_prod]
    have h2 : Fintype.card (Fin (n / 5) → PairLT 5 → Bool) = 1024 ^ (n / 5) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, card_pairLT5, Fintype.card_fin]
      norm_num
    rw [h2, Finset.card_univ]
  rw [hGood_card] at hF_le
  have hF_real : (F.card : ℝ) ≤ (1023 : ℝ) ^ (n / 5) * (RestSet.card : ℝ) := by
    exact_mod_cast hF_le
  have hTotal_real : ((phiSelfCompGraphs n).card : ℝ) =
      (1024 : ℝ) ^ (n / 5) * (RestSet.card : ℝ) := by
    exact_mod_cast hTotal_card
  have hcalc : (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ) =
      (1023 : ℝ) ^ (n / 5) * (RestSet.card : ℝ) := by
    rw [hTotal_real, div_pow, div_mul_eq_mul_div, mul_comm ((1023 : ℝ) ^ (n / 5)),
      mul_assoc, mul_div_cancel_left₀ _ (by positivity), mul_comm]
  rw [hcalc]
  exact hF_real

private lemma theorem4 :
    (∀ n : ℕ, ∀ G ∈ phiSelfCompGraphs n, IsSelfComplementary G) ∧
    (∀ n : ℕ, (phiSelfCompGraphs n).card = 2 ^ (2 * n ^ 2)) ∧
    (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) ≤
      (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
    (∀ n : ℕ, (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) ≤
      (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ)) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hSC : ∀ n : ℕ, ∀ G ∈ phiSelfCompGraphs n, IsSelfComplementary G := by
    intro n G hG
    exact phiSelfComp_isSelfComp n G (Finset.mem_filter.mp hG).2
  have hcard : ∀ n : ℕ, (phiSelfCompGraphs n).card = 2 ^ (2 * n ^ 2) := card_phiSelfCompGraphs
  have hBerge_le : ∀ n : ℕ, (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) ≤
      (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ) := by
    intro n
    have hsub : (phiSelfCompGraphs n).filter IsBerge ⊆
        (phiSelfCompGraphs n).filter (fun G => ¬ HasInducedCopy (oddCycleGraph 2) G) := by
      intro G hG
      rcases Finset.mem_filter.mp hG with ⟨h1, hB⟩
      exact Finset.mem_filter.mpr ⟨h1, (hB 2 le_rfl).1⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (card_c5_free_phiSelfComp n)
  have hPerf_le : ∀ n : ℕ, (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) ≤
      (1023 / 1024 : ℝ) ^ (n / 5) * ((phiSelfCompGraphs n).card : ℝ) := by
    intro n
    have hsub : (phiSelfCompGraphs n).filter IsPerfect ⊆
        (phiSelfCompGraphs n).filter (fun G => ¬ HasInducedCopy (oddCycleGraph 2) G) := by
      intro G hG
      rcases Finset.mem_filter.mp hG with ⟨h1, hP⟩
      exact Finset.mem_filter.mpr ⟨h1, not_hasInducedCopy_oddCycle_of_isPerfect hP 2 le_rfl⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (card_c5_free_phiSelfComp n)
  have hdiv_tendsto : Filter.Tendsto (fun n : ℕ => n / 5) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨5 * b, fun n hn => by omega⟩
  have hpow_zero : Filter.Tendsto (fun n : ℕ => (1023 / 1024 : ℝ) ^ (n / 5))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv_tendsto
  have hBerge_tendsto : Filter.Tendsto
      (fun n : ℕ =>
        (((phiSelfCompGraphs n).filter IsBerge).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hpow_zero
    have hpos : (0 : ℝ) < ((phiSelfCompGraphs n).card : ℝ) := by
      rw [hcard n]; positivity
    exact (div_le_iff₀ hpos).mpr (hBerge_le n)
  have hPerf_tendsto : Filter.Tendsto
      (fun n : ℕ =>
        (((phiSelfCompGraphs n).filter IsPerfect).card : ℝ) / ((phiSelfCompGraphs n).card : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hpow_zero
    have hpos : (0 : ℝ) < ((phiSelfCompGraphs n).card : ℝ) := by
      rw [hcard n]; positivity
    exact (div_le_iff₀ hpos).mpr (hPerf_le n)
  exact ⟨hSC, hcard, hBerge_le, hPerf_le, hBerge_tendsto, hPerf_tendsto⟩

end OMA.P_mo_452045

theorem OMA.solution : type_of% @OMA.S_mo_452045.main :=
  ⟨fun _ G hSC => OMA.P_mo_452045.selfComp_berge_iff G hSC,
   OMA.P_mo_452045.theorem2,
   OMA.P_mo_452045.theorem3,
   OMA.P_mo_452045.theorem4⟩
