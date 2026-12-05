import OMAStatements.S_mo_293884

-- Problem: Importance of the 2^tau(G) <= A(n, g(G)) conjecture
-- Upstream: formal-conjectures statements/mo-293884.lean:0 (declaration OMA.S_mo_293884.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)


-- ==================== Mod1_BFS.lean ====================

namespace MO293884.BFS

open OMA.S_mo_293884

/-- G has no directed cycle of length strictly less than g. -/
def HasGirthAtLeast {n : ℕ} (G : Digraph (Fin n)) (g : ℕ) : Prop :=
  ∀ k c, IsCycleAvoiding G ∅ k c → g ≤ k

/-- Maximum size of an induced acyclic subgraph, defined as n - tau G. -/
noncomputable def alpha {n : ℕ} (G : Digraph (Fin n)) : ℕ :=
  n - tau G

/-- Induced digraph on a Finset F of vertices, indexed by Fin F.card via F.equivFin.symm. -/
noncomputable def inducedFinset {n : ℕ} (G : Digraph (Fin n)) (F : Finset (Fin n)) :
    Digraph (Fin F.card) where
  Adj u v := G.Adj (F.equivFin.symm u).1 (F.equivFin.symm v).1

lemma acyclicOff_univ {n : ℕ} (G : Digraph (Fin n)) :
    AcyclicOff G (Set.univ : Set (Fin n)) := by
  intro k c hc
  exact hc.2.2.1 0 hc.1 (Set.mem_univ _)

lemma tau_le_card_of_acyclicOff {n : ℕ} {G : Digraph (Fin n)} {I : Finset (Fin n)}
    (hI : AcyclicOff G (I : Set (Fin n))) : tau G ≤ I.card :=
  Nat.sInf_le ⟨I, rfl, hI⟩

lemma tau_le_n {n : ℕ} (G : Digraph (Fin n)) : tau G ≤ n := by
  have h : AcyclicOff G ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    simpa using acyclicOff_univ G
  simpa using tau_le_card_of_acyclicOff h

lemma tau_add_alpha {n : ℕ} (G : Digraph (Fin n)) : tau G + alpha G = n := by
  unfold alpha
  exact Nat.add_sub_of_le (tau_le_n G)

lemma exists_fvs_card_eq_tau {n : ℕ} (G : Digraph (Fin n)) :
    ∃ I : Finset (Fin n), I.card = tau G ∧ AcyclicOff G (I : Set (Fin n)) := by
  have hne : {m | ∃ I : Finset (Fin n), I.card = m ∧ AcyclicOff G (I : Set (Fin n))}.Nonempty :=
    ⟨n, Finset.univ, by simp, by simpa using acyclicOff_univ G⟩
  exact Nat.sInf_mem hne

lemma card_le_alpha_of_acyclic {n : ℕ} {G : Digraph (Fin n)} {A : Finset (Fin n)}
    (hA : AcyclicOff G ((Aᶜ : Finset (Fin n)) : Set (Fin n))) : A.card ≤ alpha G := by
  have htau : tau G ≤ Aᶜ.card := tau_le_card_of_acyclicOff hA
  have hcompl : A.card + Aᶜ.card = n := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at this
    exact this
  unfold alpha
  omega

lemma exists_acyclic_card_eq_alpha {n : ℕ} (G : Digraph (Fin n)) :
    ∃ A : Finset (Fin n), A.card = alpha G ∧
      AcyclicOff G ((Aᶜ : Finset (Fin n)) : Set (Fin n)) := by
  obtain ⟨I, hIcard, hIac⟩ := exists_fvs_card_eq_tau G
  refine ⟨Iᶜ, ?_, ?_⟩
  · have hcompl : I.card + Iᶜ.card = n := by
      have := Finset.card_add_card_compl I
      rw [Fintype.card_fin] at this
      exact this
    unfold alpha
    omega
  · simp [hIac]

lemma hasGirthAtLeast_girth {n : ℕ} (G : Digraph (Fin n)) :
    HasGirthAtLeast G (girth G) := by
  intro k c hc
  unfold girth
  split_ifs with h
  · exact absurd hc (h k c)
  · exact Nat.sInf_le ⟨c, hc⟩

lemma girth_pos {n : ℕ} (G : Digraph (Fin n)) : 1 ≤ girth G := by
  unfold girth
  split_ifs with h
  · omega
  · have hne : {k | ∃ c, IsCycleAvoiding G ∅ k c}.Nonempty := by
      by_contra hempty
      apply h
      intro k c hc
      exact hempty ⟨k, c, hc⟩
    obtain ⟨c, hc⟩ := Nat.sInf_mem hne
    exact hc.1

lemma hasGirthAtLeast_inducedFinset {n g : ℕ} {G : Digraph (Fin n)} (F : Finset (Fin n))
    (hg : HasGirthAtLeast G g) : HasGirthAtLeast (inducedFinset G F) g := by
  intro k c hc
  refine hg k (fun i => (F.equivFin.symm (c i)).1) ⟨hc.1, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    apply hc.2.1 i hi j hj
    apply (F.equivFin.symm).injective
    exact Subtype.ext heq
  · intro i _
    exact Set.notMem_empty _
  · intro i hi
    exact hc.2.2.2 i hi

lemma alpha_inducedFinset_mono {n : ℕ} (G : Digraph (Fin n)) {F1 F2 : Finset (Fin n)}
    (hsub : F1 ⊆ F2) : alpha (inducedFinset G F1) ≤ alpha (inducedFinset G F2) := by
  obtain ⟨A1, hA1card, hA1ac⟩ := exists_acyclic_card_eq_alpha (inducedFinset G F1)
  let emb : Fin F1.card → Fin F2.card := fun u =>
    F2.equivFin ⟨(F1.equivFin.symm u).1, hsub (F1.equivFin.symm u).2⟩
  have hemb_inj : Function.Injective emb := by
    intro u v h
    have h1 := F2.equivFin.injective h
    have h2 : (F1.equivFin.symm u).1 = (F1.equivFin.symm v).1 := by
      simpa using congrArg Subtype.val h1
    exact F1.equivFin.symm.injective (Subtype.ext h2)
  have hval : ∀ u, (F2.equivFin.symm (emb u)).1 = (F1.equivFin.symm u).1 := by
    intro u
    simp [emb]
  let A2 : Finset (Fin F2.card) := A1.image emb
  have hA2card : A2.card = alpha (inducedFinset G F1) := by
    rw [Finset.card_image_of_injective _ hemb_inj, hA1card]
  rw [← hA2card]
  apply card_le_alpha_of_acyclic
  intro k c hc
  have hmemA2 : ∀ i < k, c i ∈ A2 := by
    intro i hi
    have hnot := hc.2.2.1 i hi
    simpa [Finset.mem_compl] using hnot
  have hex : ∀ i, ∃ u : Fin F1.card, i < k → u ∈ A1 ∧ emb u = c i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hmemA2 i hi)
      exact ⟨u, fun _ => ⟨hu, heq⟩⟩
    · have hne : Nonempty (Fin F1.card) := by
        obtain ⟨u, _, _⟩ := Finset.mem_image.mp (hmemA2 0 hc.1)
        exact ⟨u⟩
      exact ⟨Classical.arbitrary _, fun h => absurd h hi⟩
  choose c1 hc1 using hex
  apply hA1ac k c1
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    apply hc.2.1 i hi j hj
    rw [← (hc1 i hi).2, ← (hc1 j hj).2, heq]
  · intro i hi
    have h1 := (hc1 i hi).1
    simpa [Finset.mem_compl] using h1
  · intro i hi
    have hi' : (i + 1) % k < k := Nat.mod_lt _ hc.1
    have hadj := hc.2.2.2 i hi
    change G.Adj (F2.equivFin.symm (c i)).1 (F2.equivFin.symm (c ((i + 1) % k))).1 at hadj
    rw [← (hc1 i hi).2, ← (hc1 ((i + 1) % k) hi').2, hval, hval] at hadj
    exact hadj

lemma alpha_inducedFinset_le_alpha {n : ℕ} (G : Digraph (Fin n)) (F : Finset (Fin n)) :
    alpha (inducedFinset G F) ≤ alpha G := by
  obtain ⟨AF, hAFcard, hAFac⟩ := exists_acyclic_card_eq_alpha (inducedFinset G F)
  let emb : Fin F.card → Fin n := fun u => (F.equivFin.symm u).1
  have hemb_inj : Function.Injective emb := by
    intro u v h
    exact F.equivFin.symm.injective (Subtype.ext h)
  let A : Finset (Fin n) := AF.image emb
  have hAcard : A.card = alpha (inducedFinset G F) := by
    rw [Finset.card_image_of_injective _ hemb_inj, hAFcard]
  rw [← hAcard]
  apply card_le_alpha_of_acyclic
  intro k c hc
  have hmemA : ∀ i < k, c i ∈ A := by
    intro i hi
    have hnot := hc.2.2.1 i hi
    simpa [Finset.mem_compl] using hnot
  have hex : ∀ i, ∃ u : Fin F.card, i < k → u ∈ AF ∧ emb u = c i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hmemA i hi)
      exact ⟨u, fun _ => ⟨hu, heq⟩⟩
    · have hne : Nonempty (Fin F.card) := by
        obtain ⟨u, _, _⟩ := Finset.mem_image.mp (hmemA 0 hc.1)
        exact ⟨u⟩
      exact ⟨Classical.arbitrary _, fun h => absurd h hi⟩
  choose c1 hc1 using hex
  apply hAFac k c1
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    apply hc.2.1 i hi j hj
    rw [← (hc1 i hi).2, ← (hc1 j hj).2, heq]
  · intro i hi
    simpa [Finset.mem_compl] using (hc1 i hi).1
  · intro i hi
    have hi' : (i + 1) % k < k := Nat.mod_lt _ hc.1
    have hadj := hc.2.2.2 i hi
    rw [← (hc1 i hi).2, ← (hc1 ((i + 1) % k) hi').2] at hadj
    exact hadj

lemma cycle_length_le_card {n : ℕ} {G : Digraph (Fin n)} {A : Finset (Fin n)} {k : ℕ}
    {c : ℕ → Fin n} (hc : IsCycleAvoiding G ((Aᶜ : Finset (Fin n)) : Set (Fin n)) k c) :
    k ≤ A.card := by
  have himg : ((Finset.range k).image c) ⊆ A := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    have hnot := hc.2.2.1 i hi
    simpa using hnot
  have hcard : ((Finset.range k).image c).card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hc.2.1 i hi j hj heq
  calc k = ((Finset.range k).image c).card := hcard.symm
    _ ≤ A.card := Finset.card_le_card himg

lemma acyclic_of_card_lt_girth {n g : ℕ} {G : Digraph (Fin n)} (hg : HasGirthAtLeast G g)
    {A : Finset (Fin n)} (hA : A.card < g) :
    AcyclicOff G ((Aᶜ : Finset (Fin n)) : Set (Fin n)) := by
  intro k c hc
  have hle : k ≤ A.card := cycle_length_le_card hc
  have hge : g ≤ k := hg k c ⟨hc.1, hc.2.1, fun _ _ => Set.notMem_empty _, hc.2.2.2⟩
  omega

lemma tau_eq_zero_of_lt_girth {n g : ℕ} (G : Digraph (Fin n)) (hg : HasGirthAtLeast G g)
    (h : n < g) : tau G = 0 := by
  have hac : AcyclicOff G ((∅ : Finset (Fin n)) : Set (Fin n)) := by
    have h1 := acyclic_of_card_lt_girth hg (A := Finset.univ) (by simpa using h)
    simpa using h1
  have hle := tau_le_card_of_acyclicOff hac
  simpa using hle

lemma min_n_pred_girth_le_alpha {n g : ℕ} (G : Digraph (Fin n)) (hg : HasGirthAtLeast G g) :
    min n (g - 1) ≤ alpha G := by
  by_cases hng : n < g
  · have htau := tau_eq_zero_of_lt_girth G hg hng
    unfold alpha
    omega
  · by_cases hg0 : g = 0
    · simp [hg0]
    · have hle : g - 1 ≤ (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hle
      have hAac : AcyclicOff G ((Aᶜ : Finset (Fin n)) : Set (Fin n)) :=
        acyclic_of_card_lt_girth hg (by omega)
      have h1 := card_le_alpha_of_acyclic hAac
      omega

lemma tau_le_pred_of_girth_ge_two {n g : ℕ} (G : Digraph (Fin n)) (hg2 : 2 ≤ g)
    (hg : HasGirthAtLeast G g) (hn : 1 ≤ n) : tau G ≤ n - 1 := by
  have h := min_n_pred_girth_le_alpha G hg
  have hta := tau_add_alpha G
  omega

/-- Helper: shortcut a walk `w : ℕ → Fin n` of length `L ≥ 1` with `w 0 = v`, `w L = u`, `u ≠ v`,
    and `G.Adj u v`, to a simple cycle of length at most `L + 1`. -/
private lemma exists_cycle_of_walk_to_start {n : ℕ} {G : Digraph (Fin n)} :
    ∀ L : ℕ, ∀ w : ℕ → Fin n, 1 ≤ L →
      (∀ t < L, G.Adj (w t) (w (t + 1))) → G.Adj (w L) (w 0) →
      ∃ k c, k ≤ L + 1 ∧ IsCycleAvoiding G ∅ k c := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro w hL hadj hclose
    by_cases hinj : ∀ i < L + 1, ∀ j < L + 1, w i = w j → i = j
    · refine ⟨L + 1, w, le_rfl, ?_⟩
      refine ⟨by omega, hinj, fun _ _ => Set.notMem_empty _, ?_⟩
      intro i hi
      by_cases hiL : i < L
      · have hmod : (i + 1) % (L + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        exact hadj i hiL
      · have hi_eq : i = L := by omega
        subst hi_eq
        have hmod : (i + 1) % (i + 1) = 0 := Nat.mod_self _
        rw [hmod]
        exact hclose
    · push Not at hinj
      obtain ⟨i, hi, j, hj, heq, hne⟩ := hinj
      wlog hlt : i < j generalizing i j
      · exact this j hj i hi heq.symm hne.symm (by omega)
      by_cases hfull : i = 0 ∧ j = L
      · refine ⟨1, fun _ => w 0, by omega, ?_⟩
        refine ⟨by omega, fun a ha b hb _ => by omega, fun _ _ => Set.notMem_empty _, ?_⟩
        intro a ha
        have ha0 : a = 0 := by omega
        subst ha0
        have hwl : w L = w 0 := by rw [← hfull.2, ← heq, hfull.1]
        rw [hwl] at hclose
        simpa using hclose
      · have hlen_lt : j - i < L := by omega
        by_cases h1 : j - i = 1
        · refine ⟨1, fun _ => w i, by omega, ?_⟩
          refine ⟨by omega, fun a ha b hb _ => by omega, fun _ _ => Set.notMem_empty _, ?_⟩
          intro a ha
          have ha0 : a = 0 := by omega
          subst ha0
          have hj_eq : j = i + 1 := by omega
          have hstep := hadj i (by omega)
          rw [← hj_eq, ← heq] at hstep
          simpa using hstep
        · have hd : 1 ≤ j - i - 1 := by omega
          have hd_lt : j - i - 1 < L := by omega
          obtain ⟨k, c, hk, hc⟩ := ih (j - i - 1) hd_lt (fun t => w (i + t)) hd
            (fun t ht => by
              have := hadj (i + t) (by omega)
              simpa [Nat.add_assoc] using this)
            (by
              have hstep := hadj (j - 1) (by omega)
              have hj1 : i + (j - i - 1) = j - 1 := by omega
              have hj2 : j - 1 + 1 = j := by omega
              rw [hj1, Nat.add_zero, heq]
              rwa [hj2] at hstep)
          exact ⟨k, c, by omega, hc⟩

/-- Out-neighborhood BFS ball of radius d from v. -/
noncomputable def bfsBall {n : ℕ} (G : Digraph (Fin n)) (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | d + 1 => by
      classical
      exact bfsBall G v d ∪ Finset.univ.filter (fun u => ∃ x ∈ bfsBall G v d, G.Adj x u)

lemma bfsBall_mono {n : ℕ} (G : Digraph (Fin n)) (v : Fin n) {d1 d2 : ℕ} (h : d1 ≤ d2) :
    bfsBall G v d1 ⊆ bfsBall G v d2 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    intro x hx
    exact Finset.mem_union_left _ (ih hx)

lemma mem_bfsBall_self {n : ℕ} (G : Digraph (Fin n)) (v : Fin n) (d : ℕ) :
    v ∈ bfsBall G v d := by
  have h0 : v ∈ bfsBall G v 0 := by simp [bfsBall]
  exact bfsBall_mono G v (Nat.zero_le d) h0

lemma adj_mem_bfsBall_succ {n : ℕ} {G : Digraph (Fin n)} {v x y : Fin n} {d : ℕ}
    (hx : x ∈ bfsBall G v d) (hxy : G.Adj x y) : y ∈ bfsBall G v (d + 1) := by
  classical
  simp only [bfsBall, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨Finset.mem_univ _, x, hx, hxy⟩

lemma exists_walk_of_mem_bfsBall {n : ℕ} {G : Digraph (Fin n)} {v : Fin n} :
    ∀ d u, u ∈ bfsBall G v d →
      ∃ L ≤ d, ∃ w : ℕ → Fin n, w 0 = v ∧ w L = u ∧ ∀ t < L, G.Adj (w t) (w (t + 1)) := by
  intro d
  induction d with
  | zero =>
    intro u hu
    simp [bfsBall] at hu
    subst hu
    exact ⟨0, le_rfl, fun _ => u, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro u hu
    classical
    simp only [bfsBall, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with hu | ⟨_, x, hx, hxu⟩
    · obtain ⟨L, hLd, w, hw0, hwL, hadj⟩ := ih u hu
      exact ⟨L, by omega, w, hw0, hwL, hadj⟩
    · obtain ⟨L, hLd, w, hw0, hwL, hadj⟩ := ih x hx
      refine ⟨L + 1, by omega, fun t => if t ≤ L then w t else u, ?_, ?_, ?_⟩
      · simp [hw0]
      · simp
      · intro t ht
        by_cases htL : t < L
        · have h1 : t ≤ L := by omega
          have h2 : t + 1 ≤ L := by omega
          simp [h1, h2, hadj t htL]
        · have ht_eq : t = L := by omega
          subst ht_eq
          simp [hwL, hxu]

lemma no_edge_bfsBall_to_root {n g : ℕ} {G : Digraph (Fin n)} (hg : HasGirthAtLeast G g)
    {v u : Fin n} {d : ℕ} (hd : d + 2 ≤ g) (hu : u ∈ bfsBall G v d) (huv : G.Adj u v) :
    False := by
  obtain ⟨L, hLd, w, hw0, hwL, hadj⟩ := exists_walk_of_mem_bfsBall d u hu
  by_cases hL0 : L = 0
  · subst hL0
    have hvu : v = u := hw0.symm.trans hwL
    subst hvu
    have hcyc : IsCycleAvoiding G ∅ 1 (fun _ => v) :=
      ⟨by omega, fun a ha b hb _ => by omega, fun _ _ => Set.notMem_empty _, by
        intro a ha
        have ha0 : a = 0 := by omega
        subst ha0
        simpa using huv⟩
    have hge := hg 1 _ hcyc
    omega
  · have hL1 : 1 ≤ L := by omega
    have hclose : G.Adj (w L) (w 0) := by rw [hwL, hw0]; exact huv
    obtain ⟨k, c, hk, hc⟩ := exists_cycle_of_walk_to_start L w hL1 hadj hclose
    have hge := hg k c hc
    omega

/-- One-sided BFS layer cut (I3):
    For any digraph G on n >= 1 vertices with girth >= g >= 2, there exist families
    U, W : N -> Finset (Fin n) such that:
    - U 1 = empty
    - U i is contained in U (i + 1) for all i >= 1
    - (U (i + 1)).card + (W i).card = n - 1 for all i >= 1
    - for every 1 <= i <= g - 1, 1 + alpha(G[U i]) + alpha(G[W i]) <= alpha G. -/
theorem bfs_layer_cut {n g : ℕ} (G : Digraph (Fin n)) (hg2 : 2 ≤ g) (hn : 1 ≤ n)
    (hg : HasGirthAtLeast G g) :
    ∃ (U W : ℕ → Finset (Fin n)),
      U 1 = ∅ ∧
      (∀ i, 1 ≤ i → U i ⊆ U (i + 1)) ∧
      (∀ i, 1 ≤ i → (U (i + 1)).card + (W i).card = n - 1) ∧
      (∀ i, 1 ≤ i → i ≤ g - 1 →
        1 + alpha (inducedFinset G (U i)) + alpha (inducedFinset G (W i)) ≤ alpha G) := by
  let v : Fin n := ⟨0, by omega⟩
  let U : ℕ → Finset (Fin n) := fun i => (bfsBall G v (i - 1)).erase v
  let W : ℕ → Finset (Fin n) := fun i => (bfsBall G v i)ᶜ
  refine ⟨U, W, ?_, ?_, ?_, ?_⟩
  · simp [U, bfsBall]
  · intro i hi
    apply Finset.erase_subset_erase
    apply bfsBall_mono G v
    omega
  · intro i hi
    have hv : v ∈ bfsBall G v i := mem_bfsBall_self G v i
    have herase : ((bfsBall G v i).erase v).card + 1 = (bfsBall G v i).card :=
      Finset.card_erase_add_one hv
    have hcompl : (bfsBall G v i).card + (bfsBall G v i)ᶜ.card = n := by
      have := Finset.card_add_card_compl (bfsBall G v i)
      rw [Fintype.card_fin] at this
      exact this
    change ((bfsBall G v (i + 1 - 1)).erase v).card + (bfsBall G v i)ᶜ.card = n - 1
    simp only [Nat.add_sub_cancel]
    omega
  · intro i hi hig
    obtain ⟨AU', hAU'card, hAU'ac⟩ := exists_acyclic_card_eq_alpha (inducedFinset G (U i))
    obtain ⟨AW', hAW'card, hAW'ac⟩ := exists_acyclic_card_eq_alpha (inducedFinset G (W i))
    let AU : Finset (Fin n) := AU'.image (fun u => ((U i).equivFin.symm u).1)
    let AW : Finset (Fin n) := AW'.image (fun u => ((W i).equivFin.symm u).1)
    have hAU_sub : AU ⊆ U i := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact ((U i).equivFin.symm u).2
    have hAW_sub : AW ⊆ W i := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact ((W i).equivFin.symm u).2
    have hAU_card : AU.card = alpha (inducedFinset G (U i)) := by
      rw [Finset.card_image_of_injective, hAU'card]
      intro a b h
      exact (U i).equivFin.symm.injective (Subtype.ext h)
    have hAW_card : AW.card = alpha (inducedFinset G (W i)) := by
      rw [Finset.card_image_of_injective, hAW'card]
      intro a b h
      exact (W i).equivFin.symm.injective (Subtype.ext h)
    have hv_not_AU : v ∉ AU := fun hv => (Finset.notMem_erase v _) (hAU_sub hv)
    have hv_not_AW : v ∉ AW := by
      intro hv
      have := hAW_sub hv
      simp [W, mem_bfsBall_self] at this
    have hdisj : Disjoint AU AW := by
      rw [Finset.disjoint_left]
      intro x hxU hxW
      have h1 : x ∈ bfsBall G v (i - 1) := Finset.mem_of_mem_erase (hAU_sub hxU)
      have h2 : x ∉ bfsBall G v i := by simpa [W] using hAW_sub hxW
      exact h2 (bfsBall_mono G v (by omega) h1)
    let A : Finset (Fin n) := insert v (AU ∪ AW)
    have hA_card : A.card = 1 + alpha (inducedFinset G (U i)) + alpha (inducedFinset G (W i)) := by
      have hv_not : v ∉ AU ∪ AW := by simp [hv_not_AU, hv_not_AW]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
        hAU_card, hAW_card]
      omega
    rw [← hA_card]
    apply card_le_alpha_of_acyclic
    intro k c hc
    have hmemA : ∀ t < k, c t ∈ A := by
      intro t ht
      have := hc.2.2.1 t ht
      simpa [Finset.mem_compl] using this
    -- Key topological order: AW < {v} < AU, no backward edges!
    have hno_to_W : ∀ x ∈ insert v AU, ∀ y ∈ AW, ¬ G.Adj x y := by
      intro x hx y hy hadj
      have hxB : x ∈ bfsBall G v (i - 1) := by
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact mem_bfsBall_self G v (i - 1)
        · exact Finset.mem_of_mem_erase (hAU_sub hxU)
      have hyB : y ∈ bfsBall G v i := by
        have hstep := adj_mem_bfsBall_succ hxB hadj
        have hsucc : i - 1 + 1 = i := by omega
        rwa [hsucc] at hstep
      have hyNotB : y ∉ bfsBall G v i := by simpa [W] using hAW_sub hy
      exact hyNotB hyB
    have hno_to_v : ∀ x ∈ insert v AU, ¬ G.Adj x v := by
      intro x hx hadj
      have hxB : x ∈ bfsBall G v (i - 1) := by
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact mem_bfsBall_self G v (i - 1)
        · exact Finset.mem_of_mem_erase (hAU_sub hxU)
      exact no_edge_bfsBall_to_root hg (by omega) hxB hadj
    -- Case 1: some vertex of the cycle lies in insert v AU -> all vertices must lie in insert v AU!
    by_cases hhit : ∃ t < k, c t ∈ insert v AU
    · have hall_in : ∀ t < k, c t ∈ insert v AU := by
        obtain ⟨t0, ht0, hct0⟩ := hhit
        -- By induction on d, c ((t0 + d) % k) ∈ insert v AU
        have hstep_in : ∀ d, c ((t0 + d) % k) ∈ insert v AU := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt ht0] using hct0
          | succ d ih =>
            have hidx : (t0 + d) % k < k := Nat.mod_lt _ hc.1
            have hadj := hc.2.2.2 ((t0 + d) % k) hidx
            have hmod : ((t0 + d) % k + 1) % k = (t0 + (d + 1)) % k := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rw [hmod] at hadj
            have hmem := hmemA ((t0 + (d + 1)) % k) (Nat.mod_lt _ hc.1)
            rcases Finset.mem_insert.mp hmem with hEq | hUorW
            · exact Finset.mem_insert.mpr (Or.inl hEq)
            · rcases Finset.mem_union.mp hUorW with hU | hW
              · exact Finset.mem_insert.mpr (Or.inr hU)
              · exact absurd hadj (hno_to_W _ ih _ hW)
        intro t ht
        let d := (t + k - t0) % k
        have heq : (t0 + d) % k = t := by
          have : t0 + d = t0 + (t + k - t0) % k := rfl
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : t0 + (t + k - t0) = t + k := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        rw [← heq]
        exact hstep_in d
      -- None of the cycle vertices can be v (since no edge in insert v AU goes into v)!
      have hall_AU : ∀ t < k, c t ∈ AU := by
        intro t ht
        rcases Finset.mem_insert.mp (hall_in t ht) with hEq | hU
        · -- predecessor of t has an edge to v!
          let p := (t + k - 1) % k
          have hp : p < k := Nat.mod_lt _ hc.1
          have hadj := hc.2.2.2 p hp
          have hp1 : (p + 1) % k = t := by
            dsimp [p]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : t + k - 1 + 1 = t + k := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
          rw [hp1, hEq] at hadj
          exact absurd hadj (hno_to_v _ (hall_in p hp))
        · exact hU
      -- Pull back cycle to AU' in inducedFinset G (U i)
      have hex : ∀ t, ∃ u : Fin (U i).card, t < k → u ∈ AU' ∧ ((U i).equivFin.symm u).1 = c t := by
        intro t
        by_cases ht : t < k
        · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hall_AU t ht)
          exact ⟨u, fun _ => ⟨hu, heq⟩⟩
        · have hne : Nonempty (Fin (U i).card) := by
            obtain ⟨u, _, _⟩ := Finset.mem_image.mp (hall_AU 0 hc.1)
            exact ⟨u⟩
          exact ⟨Classical.arbitrary _, fun h => absurd h ht⟩
      choose c1 hc1 using hex
      apply hAU'ac k c1
      refine ⟨hc.1, ?_, ?_, ?_⟩
      · intro a ha b hb heq
        apply hc.2.1 a ha b hb
        rw [← (hc1 a ha).2, ← (hc1 b hb).2, heq]
      · intro a ha
        simpa [Finset.mem_compl] using (hc1 a ha).1
      · intro a ha
        have ha' : (a + 1) % k < k := Nat.mod_lt _ hc.1
        have hadj := hc.2.2.2 a ha
        rw [← (hc1 a ha).2, ← (hc1 ((a + 1) % k) ha').2] at hadj
        exact hadj
    · push Not at hhit
      have hall_AW : ∀ t < k, c t ∈ AW := by
        intro t ht
        have hmem := hmemA t ht
        have hnot := hhit t ht
        rcases Finset.mem_insert.mp hmem with hEq | hUorW
        · exact absurd (hEq ▸ Finset.mem_insert_self v AU) hnot
        · rcases Finset.mem_union.mp hUorW with hU | hW
          · exact absurd (Finset.mem_insert_of_mem hU) hnot
          · exact hW
      have hex : ∀ t, ∃ u : Fin (W i).card, t < k → u ∈ AW' ∧ ((W i).equivFin.symm u).1 = c t := by
        intro t
        by_cases ht : t < k
        · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (hall_AW t ht)
          exact ⟨u, fun _ => ⟨hu, heq⟩⟩
        · have hne : Nonempty (Fin (W i).card) := by
            obtain ⟨u, _, _⟩ := Finset.mem_image.mp (hall_AW 0 hc.1)
            exact ⟨u⟩
          exact ⟨Classical.arbitrary _, fun h => absurd h ht⟩
      choose c1 hc1 using hex
      apply hAW'ac k c1
      refine ⟨hc.1, ?_, ?_, ?_⟩
      · intro a ha b hb heq
        apply hc.2.1 a ha b hb
        rw [← (hc1 a ha).2, ← (hc1 b hb).2, heq]
      · intro a ha
        simpa [Finset.mem_compl] using (hc1 a ha).1
      · intro a ha
        have ha' : (a + 1) % k < k := Nat.mod_lt _ hc.1
        have hadj := hc.2.2.2 a ha
        rw [← (hc1 a ha).2, ← (hc1 ((a + 1) % k) ha').2] at hadj
        exact hadj

/-- For girth >= 3, 2^(alpha G) >= n + 1 (10-line induction from BFS layer cut). -/
theorem girth_three_alpha_bound :
    ∀ n : ℕ, ∀ (G : Digraph (Fin n)), HasGirthAtLeast G 3 → n + 1 ≤ 2 ^ alpha G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hg
    by_cases hn0 : n = 0
    · subst hn0
      simp [alpha]
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨U, W, hU1, _, hcard, hcut⟩ := bfs_layer_cut G (by omega) hn1 hg
      have hcut1 := hcut 1 (by omega) (by omega)
      have hcut2 := hcut 2 (by omega) (by omega)
      have hcard1 : (U 2).card + (W 1).card = n - 1 := hcard 1 (by omega)
      have hW1_lt : (W 1).card < n := by omega
      have hU2_lt : (U 2).card < n := by omega
      have ihW1 := ih (W 1).card hW1_lt (inducedFinset G (W 1))
        (hasGirthAtLeast_inducedFinset (W 1) hg)
      have ihU2 := ih (U 2).card hU2_lt (inducedFinset G (U 2))
        (hasGirthAtLeast_inducedFinset (U 2) hg)
      have hpow1 : 2 * 2 ^ alpha (inducedFinset G (W 1)) ≤ 2 ^ alpha G := by
        have hle : 1 + alpha (inducedFinset G (W 1)) ≤ alpha G := by omega
        calc 2 * 2 ^ alpha (inducedFinset G (W 1))
            = 2 ^ (1 + alpha (inducedFinset G (W 1))) := by rw [pow_add, pow_one]
          _ ≤ 2 ^ alpha G := Nat.pow_le_pow_right (by omega) hle
      have hpow2 : 2 * 2 ^ alpha (inducedFinset G (U 2)) ≤ 2 ^ alpha G := by
        have hle : 1 + alpha (inducedFinset G (U 2)) ≤ alpha G := by omega
        calc 2 * 2 ^ alpha (inducedFinset G (U 2))
            = 2 ^ (1 + alpha (inducedFinset G (U 2))) := by rw [pow_add, pow_one]
          _ ≤ 2 ^ alpha G := Nat.pow_le_pow_right (by omega) hle
      omega

end MO293884.BFS

-- ==================== Mod2_GraphBounds.lean ====================

namespace MO293884.GraphBounds

open OMA.S_mo_293884

/-! ### Section 1: Directed walks, shortcutting, and acyclicity -/

private def IsWalk {n : ℕ} (G : Digraph (Fin n)) (S : Finset (Fin n)) (w : List (Fin n)) : Prop :=
  w ≠ [] ∧ (∀ v ∈ w, v ∈ S) ∧ ∀ i (hi : i + 1 < w.length), G.Adj w[i] w[i + 1]

private lemma IsWalk.length_pos {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G S w) : 0 < w.length :=
  List.length_pos_of_ne_nil hw.1

private lemma IsWalk.mono {n : ℕ} {G : Digraph (Fin n)} {S T : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G S w) (hST : S ⊆ T) : IsWalk G T w :=
  ⟨hw.1, fun v hv => hST (hw.2.1 v hv), hw.2.2⟩

private lemma IsWalk.singleton {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ S) : IsWalk G S [v] := by
  refine ⟨by simp, by simpa using hv, ?_⟩
  intro i hi
  simp at hi

private lemma IsWalk.pair {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : IsWalk G S [u, v] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using huv

private lemma IsWalk.slice {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G S w) {a len : ℕ} (hlen : 0 < len)
    (hbound : a + len ≤ w.length) :
    IsWalk G S ((w.drop a).take len) := by
  have hlen_eq : ((w.drop a).take len).length = len := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp [hlen_eq] at this
    omega
  · intro v hv
    exact hw.2.1 v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  · intro i hi
    rw [hlen_eq] at hi
    simp only [List.getElem_take, List.getElem_drop]
    have h1 : a + i + 1 < w.length := by omega
    simpa [Nat.add_assoc] using hw.2.2 (a + i) h1

private lemma IsWalk.take_prefix {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G S w) {len : ℕ} (hlen : 0 < len)
    (hbound : len ≤ w.length) :
    IsWalk G S (w.take len) := by
  simpa using hw.slice (a := 0) hlen (by omega)

private lemma IsWalk.drop_suffix {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G S w) {a : ℕ} (ha : a < w.length) :
    IsWalk G S (w.drop a) := by
  have h := hw.slice (a := a) (len := w.length - a) (by omega) (by omega)
  have htake : (w.drop a).take (w.length - a) = w.drop a :=
    List.take_of_length_le (by simp)
  rwa [htake] at h

private lemma IsWalk.append_of_adj {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w₁ w₂ : List (Fin n)} (hw₁ : IsWalk G S w₁) (hw₂ : IsWalk G S w₂)
    (hadj : G.Adj (w₁.getLast hw₁.1) (w₂.head hw₂.1)) :
    IsWalk G S (w₁ ++ w₂) := by
  refine ⟨by simp [hw₁.1], ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hw₁.2.1 v h
    · exact hw₂.2.1 v h
  · intro i hi
    simp only [List.length_append] at hi
    by_cases h1 : i + 1 < w₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hw₁.2.2 i h1
    · by_cases h2 : i < w₁.length
      · have hi_eq : i = w₁.length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hzero : i + 1 - w₁.length = 0 := by omega
        simp only [hzero]
        have hlast : w₁[i] = w₁.getLast hw₁.1 := by
          rw [List.getLast_eq_getElem]
          congr 1
        rw [hlast, ← List.head_eq_getElem_zero]
        exact hadj
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i + 1 - w₁.length = (i - w₁.length) + 1 := by omega
        simp only [hidx]
        exact hw₂.2.2 (i - w₁.length) (by omega)

private lemma IsWalk.splice {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w₁ w₂ : List (Fin n)} (hw₁ : IsWalk G S w₁) (hw₂ : IsWalk G S w₂)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < w₁.length) (hi₂ : i₂ < w₂.length)
    (heq : w₁[i₁] = w₂[i₂]) :
    IsWalk G S (w₁.take i₁ ++ w₂.drop i₂) := by
  by_cases h0 : i₁ = 0
  · subst h0
    simpa using hw₂.drop_suffix hi₂
  · have hpref : IsWalk G S (w₁.take i₁) := hw₁.take_prefix (by omega) (by omega)
    have hsuf : IsWalk G S (w₂.drop i₂) := hw₂.drop_suffix hi₂
    apply hpref.append_of_adj hsuf
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    have hlen : (w₁.take i₁).length = i₁ := List.length_take_of_le (by omega)
    simp only [List.getElem_take, List.getElem_drop, hlen, Nat.add_zero]
    rw [← heq]
    have hstep : (i₁ - 1) + 1 < w₁.length := by omega
    have hsub : (i₁ - 1) + 1 = i₁ := by omega
    simpa [hsub] using hw₁.2.2 (i₁ - 1) hstep

private lemma IsWalk.splice_head {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w₁ w₂ : List (Fin n)} (hw₁ : IsWalk G S w₁) (hw₂ : IsWalk G S w₂)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < w₁.length) (hi₂ : i₂ < w₂.length)
    (heq : w₁[i₁] = w₂[i₂]) :
    (w₁.take i₁ ++ w₂.drop i₂).head (hw₁.splice hw₂ hi₁ hi₂ heq).1 = w₁.head hw₁.1 := by
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
  by_cases h0 : i₁ = 0
  · subst h0
    simp only [List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
    exact heq.symm
  · have hlen : (w₁.take i₁).length = i₁ := List.length_take_of_le (by omega)
    rw [List.getElem_append_left (by omega)]
    simp

private lemma IsWalk.splice_getLast {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    {w₁ w₂ : List (Fin n)} (hw₁ : IsWalk G S w₁) (hw₂ : IsWalk G S w₂)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < w₁.length) (hi₂ : i₂ < w₂.length)
    (heq : w₁[i₁] = w₂[i₂]) :
    (w₁.take i₁ ++ w₂.drop i₂).getLast (hw₁.splice hw₂ hi₁ hi₂ heq).1 = w₂.getLast hw₂.1 := by
  have hdrop_ne : w₂.drop i₂ ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [List.getLast_append_of_ne_nil _ hdrop_ne]
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
  simp only [List.length_drop, List.getElem_drop]
  congr 1
  omega

private lemma exists_dup_indices {α : Type*} {w : List α} (hnd : ¬ w.Nodup) :
    ∃ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), i < j ∧ w[i] = w[j] := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hnd
  push Not at hnd
  rcases hnd with ⟨i, j, hi, hj, hij, heq⟩
  exact ⟨i, j, hi, hj, hij, heq⟩

private lemma closed_walk_to_cycle {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)} :
    ∀ L, ∀ w : List (Fin n), w.length = L →
      ∀ (hw : IsWalk G S w), G.Adj (w.getLast hw.1) (w.head hw.1) →
      ∃ m c, m ≤ L ∧ IsCycleAvoiding G (Sᶜ : Set (Fin n)) m c := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro w hlen hw hclose
    by_cases hnd : w.Nodup
    · refine ⟨w.length, fun i => w.getD i (w.head hw.1), by omega, hw.length_pos, ?_, ?_, ?_⟩
      · intro i hi j hj heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hj, Option.getD_some] at heq
        have hinj : (⟨i, hi⟩ : Fin w.length) = ⟨j, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) heq
        exact congrArg Fin.val hinj
      · intro i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          Set.mem_compl_iff, Finset.mem_coe, not_not]
        exact hw.2.1 _ (List.getElem_mem hi)
      · intro i hi
        have hmod : (i + 1) % w.length < w.length := Nat.mod_lt _ hw.length_pos
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hmod, Option.getD_some]
        by_cases hlast : i + 1 < w.length
        · simp only [Nat.mod_eq_of_lt hlast]
          exact hw.2.2 i hlast
        · have hi_eq : i = w.length - 1 := by omega
          have hzero : (i + 1) % w.length = 0 := by
            have : i + 1 = w.length := by omega
            rw [this, Nat.mod_self]
          simp only [hzero]
          have h1 : w[i] = w.getLast hw.1 := by
            rw [List.getLast_eq_getElem]; congr 1
          rw [h1, ← List.head_eq_getElem_zero]
          exact hclose
    · rcases exists_dup_indices hnd with ⟨i, j, hi, hj, hij, heq⟩
      let w' := (w.drop i).take (j - i)
      have hw' : IsWalk G S w' := hw.slice (a := i) (len := j - i) (by omega) (by omega)
      have hw'_len : w'.length = j - i := by
        simp only [w', List.length_take, List.length_drop]
        omega
      have hclose' : G.Adj (w'.getLast hw'.1) (w'.head hw'.1) := by
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
        simp only [w', hw'_len, List.getElem_take, List.getElem_drop, Nat.add_zero]
        rw [heq]
        have hstep : i + (j - i - 1) + 1 = j := by omega
        have hstep' : i + (j - i - 1) + 1 < w.length := by omega
        simpa [hstep] using hw.2.2 (i + (j - i - 1)) hstep'
      rcases ih w'.length (by omega) w' rfl hw' hclose' with ⟨m, c, hm, hcyc⟩
      exact ⟨m, c, by omega, hcyc⟩

private lemma no_closed_walk_of_acyclic {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    (hS : AcyclicOff G (Sᶜ : Set (Fin n))) {w : List (Fin n)} (hw : IsWalk G S w)
    (hclose : G.Adj (w.getLast hw.1) (w.head hw.1)) : False := by
  rcases closed_walk_to_cycle w.length w rfl hw hclose with ⟨m, c, _, hcyc⟩
  exact hS m c hcyc

private lemma IsWalk.nodup_of_acyclic {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    (hS : AcyclicOff G (Sᶜ : Set (Fin n))) {w : List (Fin n)} (hw : IsWalk G S w) :
    w.Nodup := by
  by_contra hnd
  rcases exists_dup_indices hnd with ⟨i, j, hi, hj, hij, heq⟩
  let w' := (w.drop i).take (j - i)
  have hw' : IsWalk G S w' := hw.slice (a := i) (len := j - i) (by omega) (by omega)
  have hw'_len : w'.length = j - i := by
    simp only [w', List.length_take, List.length_drop]; omega
  have hclose' : G.Adj (w'.getLast hw'.1) (w'.head hw'.1) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [w', hw'_len, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [heq]
    have hstep : i + (j - i - 1) + 1 = j := by omega
    simpa [hstep] using hw.2.2 (i + (j - i - 1)) (by omega)
  exact no_closed_walk_of_acyclic hS hw' hclose'

private lemma no_return_walk_of_acyclic {n : ℕ} {G : Digraph (Fin n)} {S : Finset (Fin n)}
    (hS : AcyclicOff G (Sᶜ : Set (Fin n))) {w : List (Fin n)} (hw : IsWalk G S w)
    (hlen : 2 ≤ w.length) (heq : w.head hw.1 = w.getLast hw.1) : False := by
  have hnd := hw.nodup_of_acyclic hS
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at heq
  have hinj : (⟨0, hw.length_pos⟩ : Fin w.length) = ⟨w.length - 1, by omega⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) heq
  have h0 : (0 : ℕ) = w.length - 1 := congrArg Fin.val hinj
  omega

private lemma tau_le_of_acyclicOff {n : ℕ} {G : Digraph (Fin n)} {I : Finset (Fin n)}
    (hI : AcyclicOff G (I : Set (Fin n))) : tau G ≤ I.card :=
  Nat.sInf_le ⟨I, rfl, hI⟩

/-! ### Section 2: Shortest cycle setup and cyclic arithmetic -/

private structure ShortestCycle {n : ℕ} (G : Digraph (Fin n)) where
  k : ℕ
  c : ℕ → Fin n
  hk3 : 3 ≤ k
  hc : IsCycleAvoiding G ∅ k c
  hmin : ∀ m d, IsCycleAvoiding G ∅ m d → k ≤ m

private def ShortestCycle.C {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G) :
    Finset (Fin n) :=
  (Finset.range sc.k).image sc.c

private def ShortestCycle.R {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G) :
    Finset (Fin n) :=
  Finset.univ \ sc.C

private lemma ShortestCycle.card_C {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G) :
    sc.C.card = sc.k := by
  unfold ShortestCycle.C
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range sc.k
  · intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact sc.hc.2.1 i hi j hj heq

private lemma ShortestCycle.k_le_n {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G) :
    sc.k ≤ n := by
  have h := Finset.card_le_univ sc.C
  simpa [sc.card_C] using h

private lemma ShortestCycle.card_R {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G) :
    sc.R.card = n - sc.k := by
  unfold ShortestCycle.R
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, sc.card_C]

private lemma ShortestCycle.acyclicOff_of_card_lt {n : ℕ} {G : Digraph (Fin n)}
    (sc : ShortestCycle G) {S : Finset (Fin n)} (hS : S.card < sc.k) :
    AcyclicOff G (Sᶜ : Set (Fin n)) := by
  intro m d hd
  have hkm : sc.k ≤ m := sc.hmin m d ⟨hd.1, hd.2.1, by simp, hd.2.2.2⟩
  have hsub : (Finset.range m).image d ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have := hd.2.2.1 i hi
    simpa using this
  have hcard : ((Finset.range m).image d).card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hd.2.1 i hi j hj heq
  have hmS : m ≤ S.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

private lemma nat_mod_of_ge {k x : ℕ} (h1 : k ≤ x) (h2 : x < 2 * k) : x % k = x - k := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma cyc_pos_add {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (a + (b + k - a) % k) % k = b := by
  by_cases hab : a ≤ b
  · have h1 : (b + k - a) % k = b - a := by
      rw [nat_mod_of_ge (by omega) (by omega)]; omega
    rw [h1]
    have : a + (b - a) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have h1 : (b + k - a) % k = b + k - a := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : a + (b + k - a) = b + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma cyc_pos_eq_zero_iff {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (b + k - a) % k = 0 ↔ b = a := by
  constructor
  · intro h
    have := cyc_pos_add ha hb
    rw [h, Nat.add_zero, Nat.mod_eq_of_lt ha] at this
    exact this.symm
  · intro h
    subst h
    have : b + k - b = k := by omega
    rw [this, Nat.mod_self]

private lemma cyc_pos_succ {k a b : ℕ} (ha : a < k) (hb : b < k) :
    ((b + 1) % k + k - a) % k = ((b + k - a) % k + 1) % k := by
  by_cases h : b + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : b + 1 + k - a = (b + k - a) + 1 := by omega
    rw [h1, Nat.mod_add_mod]
  · have hb_eq : b + 1 = k := by omega
    rw [hb_eq, Nat.mod_self]
    have h1 : 0 + k - a = k - a := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : b + k - a + 1 = (k - a) + k := by omega
    rw [h2, Nat.add_mod_right]

private lemma ShortestCycle.cArc_walk {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {a b : ℕ} (ha : a < sc.k) (hb : b < sc.k) (hab : a ≠ b) :
    let j := (b + sc.k - a) % sc.k
    let w := List.ofFn (fun t : Fin (sc.k - j + 1) => sc.c ((b + t.val) % sc.k))
    1 ≤ j ∧ j < sc.k ∧
    IsWalk G sc.C w ∧ w.length = sc.k - j + 1 ∧
    w.head (by simp [w]) = sc.c b ∧
    w.getLast (by simp [w]) = sc.c a := by
  intro j w
  have hk : 0 < sc.k := by have := sc.hk3; omega
  have hj_lt : j < sc.k := Nat.mod_lt _ hk
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    exact hab ((cyc_pos_eq_zero_iff ha hb).mp hj0).symm
  have hw_len : w.length = sc.k - j + 1 := List.length_ofFn
  have hw_ne : w ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hw_len] at this
  have hw : IsWalk G sc.C w := by
    refine ⟨hw_ne, ?_, ?_⟩
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨t, rfl⟩
      exact Finset.mem_image.mpr ⟨(b + t.val) % sc.k, Finset.mem_range.mpr (Nat.mod_lt _ hk), rfl⟩
    · intro i hi
      rw [hw_len] at hi
      simp only [w, List.getElem_ofFn]
      have hmod : (b + (i + 1)) % sc.k = ((b + i) % sc.k + 1) % sc.k := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      rw [hmod]
      exact sc.hc.2.2.2 _ (Nat.mod_lt _ hk)
  refine ⟨hj_pos, hj_lt, hw, hw_len, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero]
    simp only [w, List.getElem_ofFn, Nat.add_zero, Nat.mod_eq_of_lt hb]
  · rw [List.getLast_eq_getElem]
    simp only [w, hw_len, List.getElem_ofFn]
    have hsub : sc.k - j + 1 - 1 = sc.k - j := by omega
    rw [hsub]
    have hba : (b + (sc.k - j)) % sc.k = a := by
      have h1 : (a + j) % sc.k = b := cyc_pos_add ha hb
      have h2 : (b + (sc.k - j)) % sc.k = ((a + j) % sc.k + (sc.k - j)) % sc.k := by rw [h1]
      rw [h2, Nat.mod_add_mod]
      have h3 : a + j + (sc.k - j) = a + sc.k := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    rw [hba]

private lemma ShortestCycle.no_chords {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {a b : ℕ} (ha : a < sc.k) (hb : b < sc.k) (hadj : G.Adj (sc.c a) (sc.c b)) :
    b = (a + 1) % sc.k := by
  by_cases hab : a = b
  · subst hab
    have hw : IsWalk G Finset.univ [sc.c a] := IsWalk.singleton (Finset.mem_univ _)
    rcases closed_walk_to_cycle 1 [sc.c a] rfl hw (by simpa using hadj) with ⟨m, d, hm, hcyc⟩
    have hkm : sc.k ≤ m := sc.hmin m d ⟨hcyc.1, hcyc.2.1, by simp, hcyc.2.2.2⟩
    have := sc.hk3
    omega
  · rcases sc.cArc_walk ha hb hab with ⟨hj_pos, hj_lt, hw, hw_len, hhead, hlast⟩
    set j := (b + sc.k - a) % sc.k
    have hclose : G.Adj ((List.ofFn (fun t : Fin (sc.k - j + 1) => sc.c ((b + t.val) % sc.k))).getLast hw.1)
        ((List.ofFn (fun t : Fin (sc.k - j + 1) => sc.c ((b + t.val) % sc.k))).head hw.1) := by
      rw [hlast, hhead]
      exact hadj
    rcases closed_walk_to_cycle (sc.k - j + 1) _ hw_len (hw.mono (Finset.subset_univ _)) hclose with
      ⟨m, d, hm, hcyc⟩
    have hkm : sc.k ≤ m := sc.hmin m d ⟨hcyc.1, hcyc.2.1, by simp, hcyc.2.2.2⟩
    have hj1 : j = 1 := by omega
    have := cyc_pos_add ha hb
    rw [show (b + sc.k - a) % sc.k = 1 from hj1] at this
    exact this.symm

private lemma ShortestCycle.walk_jump_bound {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {a b : ℕ} (ha : a < sc.k) (hb : b < sc.k) (hab : a ≠ b)
    {S : Finset (Fin n)} {w : List (Fin n)} (hw : IsWalk G S w)
    (hstart : G.Adj (sc.c a) (w.head hw.1)) (hend : G.Adj (w.getLast hw.1) (sc.c b)) :
    (b + sc.k - a) % sc.k - 1 ≤ w.length := by
  rcases sc.cArc_walk ha hb hab with ⟨hj_pos, hj_lt, harc, harc_len, harc_head, harc_last⟩
  set j := (b + sc.k - a) % sc.k
  set arc := List.ofFn (fun t : Fin (sc.k - j + 1) => sc.c ((b + t.val) % sc.k))
  have hw' : IsWalk G Finset.univ (w ++ arc) :=
    (hw.mono (Finset.subset_univ _)).append_of_adj (harc.mono (Finset.subset_univ _)) (by
      rw [harc_head]; exact hend)
  have hclose : G.Adj ((w ++ arc).getLast hw'.1) ((w ++ arc).head hw'.1) := by
    rw [List.getLast_append_of_ne_nil _ harc.1, List.head_append_of_ne_nil hw.1, harc_last]
    exact hstart
  rcases closed_walk_to_cycle (w.length + (sc.k - j + 1)) (w ++ arc)
      (by simp [harc_len]) hw' hclose with ⟨m, d, hm, hcyc⟩
  have hkm : sc.k ≤ m := sc.hmin m d ⟨hcyc.1, hcyc.2.1, by simp, hcyc.2.2.2⟩
  omega

/-! ### Section 3: Sublemma 2a (Two-Detour Theorem) -/

private structure Detour {n : ℕ} (G : Digraph (Fin n)) (k : ℕ) (c : ℕ → Fin n)
    (R' : Finset (Fin n)) where
  a : ℕ
  b : ℕ
  ha : a < k
  hb : b < k
  w : List (Fin n)
  hw : IsWalk G R' w
  hstart : G.Adj (c a) (w.head hw.1)
  hend : G.Adj (w.getLast hw.1) (c b)

private def Detour.jump {n : ℕ} {G : Digraph (Fin n)} {k : ℕ} {c : ℕ → Fin n}
    {R' : Finset (Fin n)} (P : Detour G k c R') : ℕ :=
  (P.b + k - P.a) % k

private def Detour.arc {n : ℕ} {G : Digraph (Fin n)} {k : ℕ} {c : ℕ → Fin n}
    {R' : Finset (Fin n)} (P : Detour G k c R') : Finset ℕ :=
  (Finset.range k).filter (fun i => 0 < (i + k - P.a) % k ∧ (i + k - P.a) % k < P.jump)

private lemma Detour.mem_arc {n : ℕ} {G : Digraph (Fin n)} {k : ℕ} {c : ℕ → Fin n}
    {R' : Finset (Fin n)} {P : Detour G k c R'} {i : ℕ} :
    i ∈ P.arc ↔ i < k ∧ 0 < (i + k - P.a) % k ∧ (i + k - P.a) % k < P.jump := by
  simp [Detour.arc]

private lemma Detour.a_ne_b {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (hcard : R'.card ≤ sc.k - 2) (P : Detour G sc.k sc.c R') :
    P.a ≠ P.b := by
  intro hab
  have hcard' : (insert (sc.c P.a) R').card < sc.k := by
    have h1 := Finset.card_insert_le (sc.c P.a) R'
    have := sc.hk3
    omega
  have hacyc := sc.acyclicOff_of_card_lt hcard'
  have hw1 : IsWalk G (insert (sc.c P.a) R') [sc.c P.a] :=
    IsWalk.singleton (Finset.mem_insert_self _ _)
  have hw2 : IsWalk G (insert (sc.c P.a) R') P.w :=
    P.hw.mono (Finset.subset_insert _ _)
  have hwalk : IsWalk G (insert (sc.c P.a) R') ([sc.c P.a] ++ P.w) :=
    hw1.append_of_adj hw2 (by simpa using P.hstart)
  have hclose : G.Adj (([sc.c P.a] ++ P.w).getLast hwalk.1) (([sc.c P.a] ++ P.w).head hwalk.1) := by
    rw [List.getLast_append_of_ne_nil _ P.hw.1]
    simp only [List.cons_append, List.nil_append, List.head_cons]
    rw [hab]
    exact P.hend
  exact no_closed_walk_of_acyclic hacyc hwalk hclose

private lemma cyc_pos_add_cancel {k a t : ℕ} (ha : a < k) (ht : t < k) :
    ((a + t) % k + k - a) % k = t := by
  by_cases hsum : a + t < k
  · rw [Nat.mod_eq_of_lt hsum, nat_mod_of_ge (by omega) (by omega)]
    omega
  · have hmod : (a + t) % k = a + t - k := nat_mod_of_ge (by omega) (by omega)
    rw [hmod]
    have : a + t - k + k - a = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]

private lemma Detour.card_arc {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (hcard : R'.card ≤ sc.k - 2) (P : Detour G sc.k sc.c R') :
    P.arc.card = P.jump - 1 := by
  have hk : 0 < sc.k := by have := sc.hk3; omega
  have hab := P.a_ne_b sc hcard
  have hj_pos : 1 ≤ P.jump := by
    by_contra h0
    have : P.jump = 0 := by omega
    exact hab ((cyc_pos_eq_zero_iff P.ha P.hb).mp this).symm
  have hj_lt : P.jump < sc.k := Nat.mod_lt _ hk
  have hbij : P.arc.card = (Finset.Ioo 0 P.jump).card := by
    refine Finset.card_bij (fun i _ => (i + sc.k - P.a) % sc.k) ?_ ?_ ?_
    · intro i hi
      rw [Detour.mem_arc] at hi
      exact Finset.mem_Ioo.mpr ⟨hi.2.1, hi.2.2⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Detour.mem_arc] at hi₁ hi₂
      have h1 := cyc_pos_add P.ha hi₁.1
      have h2 := cyc_pos_add P.ha hi₂.1
      rw [heq] at h1
      exact h1.symm.trans h2
    · intro t ht
      rw [Finset.mem_Ioo] at ht
      refine ⟨(P.a + t) % sc.k, ?_, cyc_pos_add_cancel P.ha (by omega)⟩
      rw [Detour.mem_arc, cyc_pos_add_cancel P.ha (by omega)]
      exact ⟨Nat.mod_lt _ hk, ht.1, ht.2⟩
  rw [hbij, Nat.card_Ioo]
  omega

private lemma Detour.card_arc_le_toFinset {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (hcard : R'.card ≤ sc.k - 2) (P : Detour G sc.k sc.c R') :
    P.arc.card ≤ P.w.toFinset.card := by
  have hacyc := sc.acyclicOff_of_card_lt (show R'.card < sc.k by have := sc.hk3; omega)
  have hnd := P.hw.nodup_of_acyclic hacyc
  rw [P.card_arc sc hcard, List.toFinset_card_of_nodup hnd]
  exact sc.walk_jump_bound P.ha P.hb (P.a_ne_b sc hcard) P.hw P.hstart P.hend

private lemma cyc_pos_diff {k z a b : ℕ} (hz : z < k) (ha : a < k) (hb : b < k) :
    (b + k - a) % k = ((b + k - z) % k + k - (a + k - z) % k) % k := by
  set pa := (a + k - z) % k
  set pb := (b + k - z) % k
  have hpa : pa < k := Nat.mod_lt _ (by omega)
  have hpb : pb < k := Nat.mod_lt _ (by omega)
  have ha_eq : (z + pa) % k = a := cyc_pos_add hz ha
  have hb_eq : (z + pb) % k = b := cyc_pos_add hz hb
  have hsum : (a + (pb + k - pa) % k) % k = b := by
    calc (a + (pb + k - pa) % k) % k
        = ((z + pa) % k + (pb + k - pa) % k) % k := by rw [ha_eq]
      _ = (z + pa + (pb + k - pa) % k) % k := by rw [Nat.mod_add_mod]
      _ = (z + (pa + (pb + k - pa) % k)) % k := by rw [Nat.add_assoc]
      _ = (z + (pa + (pb + k - pa) % k) % k) % k := by rw [Nat.add_mod_mod]
      _ = (z + pb) % k := by rw [cyc_pos_add hpa hpb]
      _ = b := hb_eq
  have hsum2 : (a + (b + k - a) % k) % k = b := cyc_pos_add ha hb
  have hlt1 : (b + k - a) % k < k := Nat.mod_lt _ (by omega)
  have hlt2 : (pb + k - pa) % k < k := Nat.mod_lt _ (by omega)
  set d1 := (b + k - a) % k
  set d2 := (pb + k - pa) % k
  have hmod_eq : (a + d1) % k = (a + d2) % k := hsum2.trans hsum.symm
  by_cases h1 : a + d1 < k <;> by_cases h2 : a + d2 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
  · rw [Nat.mod_eq_of_lt h1, nat_mod_of_ge (by omega) (by omega)] at hmod_eq; omega
  · rw [nat_mod_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at hmod_eq; omega
  · rw [nat_mod_of_ge (by omega) (by omega), nat_mod_of_ge (by omega) (by omega)] at hmod_eq; omega

private lemma mem_arc_of_pos_gt {k i a b : ℕ} (hi : i < k) (ha : a < k) (hb : b < k)
    (hpb_pos : 0 < (b + k - i) % k) (hlt : (b + k - i) % k < (a + k - i) % k) :
    0 < (i + k - a) % k ∧ (i + k - a) % k < (b + k - a) % k := by
  set pa := (a + k - i) % k
  set pb := (b + k - i) % k
  have hpa : pa < k := Nat.mod_lt _ (by omega)
  have h1 : (i + k - a) % k = k - pa := by
    rw [cyc_pos_diff hi ha hi]
    have hzi : (i + k - i) % k = 0 := by
      have : i + k - i = k := by omega
      rw [this, Nat.mod_self]
    rw [hzi, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : (b + k - a) % k = k - pa + pb := by
    rw [cyc_pos_diff hi ha hb]
    have : pb + k - pa = k - pa + pb := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  omega

private lemma exists_detour_covering {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (_hR' : R' ⊆ sc.R) (hcard : R'.card ≤ sc.k - 2)
    {i : ℕ} (hi : i < sc.k)
    (hnot : ¬ AcyclicOff G ((((sc.R \ R') ∪ {sc.c i} : Finset (Fin n)) : Set (Fin n)))) :
    ∃ P : Detour G sc.k sc.c R', i ∈ P.arc := by
  classical
  unfold AcyclicOff at hnot
  push Not at hnot
  rcases hnot with ⟨m, d, hd⟩
  have hacycR' := sc.acyclicOff_of_card_lt (show R'.card < sc.k by have := sc.hk3; omega)
  have hmem_CR' : ∀ t < m, d t ∈ sc.C ∨ d t ∈ R' := by
    intro t ht
    have havoid := hd.2.2.1 t ht
    simp only [Finset.coe_union, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_union,
      Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, not_or] at havoid
    by_cases hC : d t ∈ sc.C
    · exact Or.inl hC
    · right
      have hR : d t ∈ sc.R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hC⟩
      by_contra hnotR'
      exact havoid.1 ⟨hR, hnotR'⟩
  have hne_ci : ∀ t < m, d t ≠ sc.c i := by
    intro t ht
    have havoid := hd.2.2.1 t ht
    simp only [Finset.coe_union, Finset.coe_sdiff, Finset.coe_singleton, Set.mem_union,
      Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, not_or] at havoid
    exact havoid.2
  let T : Finset ℕ := (Finset.range m).filter (fun t => d t ∈ sc.C)
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcycR' : IsCycleAvoiding G (R'ᶜ : Set (Fin n)) m d := by
      refine ⟨hd.1, hd.2.1, ?_, hd.2.2.2⟩
      intro t ht
      have hnotC : d t ∉ sc.C := by
        intro hC
        have : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hC⟩
        rw [hemp] at this
        simp at this
      simpa using (hmem_CR' t ht).resolve_left hnotC
    exact hacycR' m d hcycR'
  let idx : Fin n → ℕ := fun v =>
    if hv : v ∈ sc.C then Classical.choose (Finset.mem_image.mp hv) else 0
  have hidx_lt : ∀ v, v ∈ sc.C → idx v < sc.k := by
    intro v hv
    simp only [idx, dif_pos hv]
    exact Finset.mem_range.mp (Classical.choose_spec (Finset.mem_image.mp hv)).1
  have hidx_eq : ∀ v, v ∈ sc.C → sc.c (idx v) = v := by
    intro v hv
    simp only [idx, dif_pos hv]
    exact (Classical.choose_spec (Finset.mem_image.mp hv)).2
  let pos : ℕ → ℕ := fun t => (idx (d t) + sc.k - i) % sc.k
  rcases T.exists_max_image pos hT_ne with ⟨t₀, ht₀T, ht₀max⟩
  have ht₀_lt : t₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp ht₀T).1
  have ht₀_C : d t₀ ∈ sc.C := (Finset.mem_filter.mp ht₀T).2
  have hex_s : ∃ s, 1 ≤ s ∧ d ((t₀ + s) % m) ∈ sc.C := by
    refine ⟨m, hd.1, ?_⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht₀_lt]
    exact ht₀_C
  let s := Nat.find hex_s
  have hs_spec : 1 ≤ s ∧ d ((t₀ + s) % m) ∈ sc.C := Nat.find_spec hex_s
  have hs_min : ∀ r, 1 ≤ r → r < s → d ((t₀ + r) % m) ∉ sc.C := by
    intro r hr1 hlt hC
    exact Nat.find_min hex_s hlt ⟨hr1, hC⟩
  let t₁ := (t₀ + s) % m
  have ht₁_lt : t₁ < m := Nat.mod_lt _ hd.1
  have ht₁_C : d t₁ ∈ sc.C := hs_spec.2
  have ht₁T : t₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₁_lt, ht₁_C⟩
  have hpos_le : pos t₁ ≤ pos t₀ := ht₀max t₁ ht₁T
  set a := idx (d t₀)
  set b := idx (d t₁)
  have ha : a < sc.k := hidx_lt _ ht₀_C
  have hb : b < sc.k := hidx_lt _ ht₁_C
  have hca : sc.c a = d t₀ := hidx_eq _ ht₀_C
  have hcb : sc.c b = d t₁ := hidx_eq _ ht₁_C
  have ha_ne_i : a ≠ i := by intro h; exact hne_ci t₀ ht₀_lt (by rw [← hca, h])
  have hb_ne_i : b ≠ i := by intro h; exact hne_ci t₁ ht₁_lt (by rw [← hcb, h])
  have hpa_pos : 0 < (a + sc.k - i) % sc.k := by
    by_contra h0
    have : (a + sc.k - i) % sc.k = 0 := by omega
    exact ha_ne_i ((cyc_pos_eq_zero_iff hi ha).mp this)
  have hpb_pos : 0 < (b + sc.k - i) % sc.k := by
    by_contra h0
    have : (b + sc.k - i) % sc.k = 0 := by omega
    exact hb_ne_i ((cyc_pos_eq_zero_iff hi hb).mp this)
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt2
    have hs1 : s = 1 := by omega
    have hadj : G.Adj (sc.c a) (sc.c b) := by
      rw [hca, hcb]
      simpa [t₁, hs1] using hd.2.2.2 t₀ ht₀_lt
    have hb_eq : b = (a + 1) % sc.k := sc.no_chords ha hb hadj
    have hpos_b : (b + sc.k - i) % sc.k = ((a + sc.k - i) % sc.k + 1) % sc.k := by
      rw [hb_eq, cyc_pos_succ hi ha]
    have hpa_lt : (a + sc.k - i) % sc.k < sc.k := Nat.mod_lt _ (by have := sc.hk3; omega)
    have hpa_ne : (a + sc.k - i) % sc.k + 1 ≠ sc.k := by
      intro heq
      have : (b + sc.k - i) % sc.k = 0 := by rw [hpos_b, heq, Nat.mod_self]
      omega
    have hpos_b' : (b + sc.k - i) % sc.k = (a + sc.k - i) % sc.k + 1 := by
      rw [hpos_b, Nat.mod_eq_of_lt (by omega)]
    have : pos t₁ = pos t₀ + 1 := hpos_b'
    omega
  let w : List (Fin n) := List.ofFn (fun r : Fin (s - 1) => d ((t₀ + 1 + r.val) % m))
  have hw_len : w.length = s - 1 := List.length_ofFn
  have hw_ne : w ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hw_len] at this
    omega
  have hw : IsWalk G R' w := by
    refine ⟨hw_ne, ?_, ?_⟩
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨r, rfl⟩
      have hnotC : d ((t₀ + 1 + r.val) % m) ∉ sc.C := by
        have h1 : t₀ + 1 + r.val = t₀ + (1 + r.val) := by omega
        rw [h1]
        exact hs_min (1 + r.val) (by omega) (by omega)
      exact (hmem_CR' _ (Nat.mod_lt _ hd.1)).resolve_left hnotC
    · intro r hr
      rw [hw_len] at hr
      simp only [w, List.getElem_ofFn]
      have hmod : (t₀ + 1 + (r + 1)) % m = ((t₀ + 1 + r) % m + 1) % m := by
        have : t₀ + 1 + (r + 1) = (t₀ + 1 + r) + 1 := by omega
        rw [this, Nat.mod_add_mod]
      rw [hmod]
      exact hd.2.2.2 _ (Nat.mod_lt _ hd.1)
  have hstart : G.Adj (sc.c a) (w.head hw.1) := by
    rw [hca, List.head_eq_getElem_zero]
    simp only [w, List.getElem_ofFn, Nat.add_zero]
    exact hd.2.2.2 t₀ ht₀_lt
  have hend : G.Adj (w.getLast hw.1) (sc.c b) := by
    rw [hcb, List.getLast_eq_getElem]
    simp only [w, hw_len, List.getElem_ofFn]
    have hmod : t₁ = ((t₀ + 1 + (s - 1 - 1)) % m + 1) % m := by
      have : t₀ + s = (t₀ + 1 + (s - 1 - 1)) + 1 := by omega
      dsimp only [t₁]
      rw [this, Nat.mod_add_mod]
    rw [hmod]
    exact hd.2.2.2 _ (Nat.mod_lt _ hd.1)
  let P : Detour G sc.k sc.c R' := ⟨a, b, ha, hb, w, hw, hstart, hend⟩
  have hab : a ≠ b := P.a_ne_b sc hcard
  have hpos_ne : pos t₁ ≠ pos t₀ := by
    intro heq
    have h1 := cyc_pos_add hi ha
    have h2 := cyc_pos_add hi hb
    change (b + sc.k - i) % sc.k = (a + sc.k - i) % sc.k at heq
    rw [heq] at h2
    exact hab (h1.symm.trans h2)
  have hpos_lt : (b + sc.k - i) % sc.k < (a + sc.k - i) % sc.k := by
    change pos t₁ < pos t₀; omega
  refine ⟨P, ?_⟩
  rw [Detour.mem_arc]
  exact ⟨hi, mem_arc_of_pos_gt hi ha hb hpb_pos hpos_lt⟩

private lemma detour_arc_linearize {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (hcard : R'.card ≤ sc.k - 2)
    (P : Detour G sc.k sc.c R') {z : ℕ} (hz : z < sc.k) (hzP : z ∉ P.arc) :
    let L := fun u => (u + sc.k - z) % sc.k
    let s := L P.a
    let e := if P.b = z then sc.k else L P.b
    s < e ∧ ∀ u < sc.k, u ∈ P.arc ↔ s < L u ∧ L u < e := by
  intro L s e
  have hk : 0 < sc.k := by have := sc.hk3; omega
  have hab : P.a ≠ P.b := P.a_ne_b sc hcard
  have hs_lt : s < sc.k := Nat.mod_lt _ hk
  have hjump_eq : P.jump = e - s ∧ s < e := by
    by_cases hbz : P.b = z
    · have haz : P.a ≠ z := by intro h; exact hab (h.trans hbz.symm)
      have hs_pos : 0 < s := by
        by_contra h0
        have : s = 0 := by omega
        exact haz ((cyc_pos_eq_zero_iff hz P.ha).mp this)
      have he_eq : e = sc.k := if_pos hbz
      have hj : P.jump = sc.k - s := by
        unfold Detour.jump
        rw [hbz, cyc_pos_diff hz P.ha hz]
        have hzz : (z + sc.k - z) % sc.k = 0 := by
          have : z + sc.k - z = sc.k := by omega
          rw [this, Nat.mod_self]
        rw [hzz, Nat.zero_add, Nat.mod_eq_of_lt (by change sc.k - s < sc.k; omega)]
      exact ⟨by rw [hj, he_eq], by rw [he_eq]; omega⟩
    · have he_eq : e = L P.b := if_neg hbz
      have he_lt : e < sc.k := by rw [he_eq]; exact Nat.mod_lt _ hk
      have he_pos : 0 < e := by
        rw [he_eq]
        by_contra h0
        have : L P.b = 0 := by omega
        exact hbz ((cyc_pos_eq_zero_iff hz P.hb).mp this)
      have hse_ne : s ≠ e := by
        rw [he_eq]
        intro heq
        have h1 := cyc_pos_add hz P.ha
        have h2 := cyc_pos_add hz P.hb
        change (P.a + sc.k - z) % sc.k = (P.b + sc.k - z) % sc.k at heq
        rw [heq] at h1
        exact hab (h1.symm.trans h2)
      have hse_lt : s < e := by
        by_contra hge
        have hlt : (P.b + sc.k - z) % sc.k < (P.a + sc.k - z) % sc.k := by
          change L P.b < L P.a; rw [← he_eq]; omega
        have hpos_b : 0 < (P.b + sc.k - z) % sc.k := by
          change 0 < L P.b; rw [← he_eq]; exact he_pos
        have hmem := mem_arc_of_pos_gt hz P.ha P.hb hpos_b hlt
        apply hzP
        rw [Detour.mem_arc]
        exact ⟨hz, hmem⟩
      have hj : P.jump = e - s := by
        unfold Detour.jump
        rw [cyc_pos_diff hz P.ha P.hb]
        have : L P.b + sc.k - L P.a = (e - s) + sc.k := by rw [← he_eq]; omega
        change (L P.b + sc.k - L P.a) % sc.k = e - s
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hj, hse_lt⟩
  refine ⟨hjump_eq.2, ?_⟩
  intro u hu
  have hLu_lt : L u < sc.k := Nat.mod_lt _ hk
  have hdiff : (u + sc.k - P.a) % sc.k = (L u + sc.k - s) % sc.k := cyc_pos_diff hz P.ha hu
  rw [Detour.mem_arc, hdiff, hjump_eq.1]
  simp only [hu, true_and]
  have he_le : e ≤ sc.k := by
    dsimp only [e]
    split_ifs
    · exact le_refl _
    · exact le_of_lt (Nat.mod_lt _ hk)
  by_cases h1 : s < L u
  · have hmod : (L u + sc.k - s) % sc.k = L u - s := by
      rw [nat_mod_of_ge (by omega) (by omega)]; omega
    rw [hmod]
    omega
  · by_cases h2 : L u = s
    · rw [h2]
      have : s + sc.k - s = sc.k := by omega
      rw [this, Nat.mod_self]
      omega
    · have hmod : (L u + sc.k - s) % sc.k = L u + sc.k - s := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega

private lemma two_detour_theorem {n : ℕ} {G : Digraph (Fin n)} (sc : ShortestCycle G)
    {R' : Finset (Fin n)} (hR' : R' ⊆ sc.R) (hcard : R'.card ≤ sc.k - 2)
    (hnot : ∀ i < sc.k, ¬ AcyclicOff G ((((sc.R \ R') ∪ {sc.c i} : Finset (Fin n)) : Set (Fin n)))) :
    ∃ P₁ P₂ : Detour G sc.k sc.c R', Finset.range sc.k ⊆ P₁.arc ∪ P₂.arc := by
  classical
  have hex_det : ∀ i < sc.k, ∃ P : Detour G sc.k sc.c R', i ∈ P.arc :=
    fun i hi => exists_detour_covering sc hR' hcard hi (hnot i hi)
  have hex_cover : ∃ m, ∃ F : Finset (Detour G sc.k sc.c R'),
      F.card = m ∧ Finset.range sc.k ⊆ F.biUnion Detour.arc := by
    let f : ℕ → Detour G sc.k sc.c R' := fun i =>
      if hi : i < sc.k then Classical.choose (hex_det i hi)
      else Classical.choose (hex_det 0 (by have := sc.hk3; omega))
    let F₀ := (Finset.range sc.k).image f
    refine ⟨F₀.card, F₀, rfl, ?_⟩
    intro i hi
    have hi' : i < sc.k := Finset.mem_range.mp hi
    refine Finset.mem_biUnion.mpr ⟨f i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    simp only [f, dif_pos hi']
    exact Classical.choose_spec (hex_det i hi')
  rcases Nat.find_spec hex_cover with ⟨F, hFcard, hFcov⟩
  have hFmin : ∀ F' : Finset (Detour G sc.k sc.c R'),
      Finset.range sc.k ⊆ F'.biUnion Detour.arc → F.card ≤ F'.card := by
    intro F' hcov'
    rw [hFcard]
    exact Nat.find_min' hex_cover ⟨F', rfl, hcov'⟩
  have hex_share : ∃ P₁ ∈ F, ∃ P₂ ∈ F, P₁ ≠ P₂ ∧ ∃ x, x ∈ P₁.w ∧ x ∈ P₂.w := by
    by_contra hdisj
    push Not at hdisj
    have hpw : Set.PairwiseDisjoint (F : Set (Detour G sc.k sc.c R')) (fun P => P.w.toFinset) := by
      intro P₁ hP₁ P₂ hP₂ hne
      change Disjoint P₁.w.toFinset P₂.w.toFinset
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hdisj P₁ hP₁ P₂ hP₂ hne x (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hx₂)
    have h1 : sc.k ≤ (F.biUnion Detour.arc).card :=
      calc sc.k = (Finset.range sc.k).card := (Finset.card_range sc.k).symm
        _ ≤ (F.biUnion Detour.arc).card := Finset.card_le_card hFcov
    have h2 : (F.biUnion Detour.arc).card ≤ ∑ P ∈ F, P.arc.card := Finset.card_biUnion_le
    have h3 : ∑ P ∈ F, P.arc.card ≤ ∑ P ∈ F, P.w.toFinset.card :=
      Finset.sum_le_sum (fun P _ => P.card_arc_le_toFinset sc hcard)
    have h4 : ∑ P ∈ F, P.w.toFinset.card = (F.biUnion (fun P => P.w.toFinset)).card :=
      (Finset.card_biUnion hpw).symm
    have h5 : (F.biUnion (fun P => P.w.toFinset)).card ≤ R'.card := by
      apply Finset.card_le_card
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨P, _, hPv⟩
      exact P.hw.2.1 v (List.mem_toFinset.mp hPv)
    have := sc.hk3
    omega
  rcases hex_share with ⟨P₁, hP₁F, P₂, hP₂F, hne, x, hx₁, hx₂⟩
  refine ⟨P₁, P₂, ?_⟩
  by_contra hnotcov
  rw [Finset.subset_iff] at hnotcov
  push Not at hnotcov
  rcases hnotcov with ⟨z, hz_range, hz_not⟩
  have hz : z < sc.k := Finset.mem_range.mp hz_range
  rw [Finset.mem_union, not_or] at hz_not
  rcases hz_not with ⟨hzP₁, hzP₂⟩
  have hnot_sub : ∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ → ¬ (Q₁.arc ⊆ Q₂.arc) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hQne hsub
    have hcov' : Finset.range sc.k ⊆ (F.erase Q₁).biUnion Detour.arc := by
      intro u hu
      rcases Finset.mem_biUnion.mp (hFcov hu) with ⟨P, hPF, huP⟩
      by_cases hPQ : P = Q₁
      · subst hPQ
        exact Finset.mem_biUnion.mpr ⟨Q₂, Finset.mem_erase.mpr ⟨hQne.symm, hQ₂⟩, hsub huP⟩
      · exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_erase.mpr ⟨hPQ, hPF⟩, huP⟩
    have hle := hFmin (F.erase Q₁) hcov'
    have hlt := Finset.card_erase_lt_of_mem hQ₁
    omega
  let L := fun u => (u + sc.k - z) % sc.k
  have hlin₁ := detour_arc_linearize sc hcard P₁ hz hzP₁
  have hlin₂ := detour_arc_linearize sc hcard P₂ hz hzP₂
  set s₁ := L P₁.a
  set e₁ := if P₁.b = z then sc.k else L P₁.b
  set s₂ := L P₂.a
  set e₂ := if P₂.b = z then sc.k else L P₂.b
  have hmerge : ∀ (Q₁ Q₂ : Detour G sc.k sc.c R'),
      Q₁ ∈ F → Q₂ ∈ F → Q₁ ≠ Q₂ → x ∈ Q₁.w → x ∈ Q₂.w →
      z ∉ Q₁.arc → z ∉ Q₂.arc →
      L Q₁.a < L Q₂.a →
      (if Q₁.b = z then sc.k else L Q₁.b) < (if Q₂.b = z then sc.k else L Q₂.b) →
      False := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQne hxQ₁ hxQ₂ hzQ₁ hzQ₂ hs_lt he_lt
    rcases List.getElem_of_mem hxQ₁ with ⟨i₁, hi₁, hEq₁⟩
    rcases List.getElem_of_mem hxQ₂ with ⟨i₂, hi₂, hEq₂⟩
    have heq12 : Q₁.w[i₁] = Q₂.w[i₂] := hEq₁.trans hEq₂.symm
    let w' := Q₁.w.take i₁ ++ Q₂.w.drop i₂
    have hw' : IsWalk G R' w' := Q₁.hw.splice Q₂.hw hi₁ hi₂ heq12
    have hstart' : G.Adj (sc.c Q₁.a) (w'.head hw'.1) := by
      rw [Q₁.hw.splice_head Q₂.hw hi₁ hi₂ heq12]; exact Q₁.hstart
    have hend' : G.Adj (w'.getLast hw'.1) (sc.c Q₂.b) := by
      rw [Q₁.hw.splice_getLast Q₂.hw hi₁ hi₂ heq12]; exact Q₂.hend
    let Q : Detour G sc.k sc.c R' := ⟨Q₁.a, Q₂.b, Q₁.ha, Q₂.hb, w', hw', hstart', hend'⟩
    have hQ₁_lin := detour_arc_linearize sc hcard Q₁ hz hzQ₁
    have hQ₂_lin := detour_arc_linearize sc hcard Q₂ hz hzQ₂
    have hk : 0 < sc.k := by have := sc.hk3; omega
    have hzQ : z ∉ Q.arc := by
      intro hzmem
      rw [Detour.mem_arc] at hzmem
      rcases hzmem with ⟨_, hpos, hlt⟩
      change 0 < (z + sc.k - Q₁.a) % sc.k at hpos
      change (z + sc.k - Q₁.a) % sc.k < (Q₂.b + sc.k - Q₁.a) % sc.k at hlt
      by_cases hbz : Q₂.b = z
      · rw [hbz] at hlt
        omega
      · have hLb_lt : L Q₂.b < sc.k := Nat.mod_lt _ hk
        have hLa_lt : L Q₁.a < sc.k := Nat.mod_lt _ hk
        have hL_lt : L Q₁.a < L Q₂.b := by
          have : L Q₂.a < L Q₂.b := by simpa [if_neg hbz] using hQ₂_lin.1
          omega
        have hjump : (Q₂.b + sc.k - Q₁.a) % sc.k = L Q₂.b - L Q₁.a := by
          rw [cyc_pos_diff hz Q₁.ha Q₂.hb]
          change (L Q₂.b + sc.k - L Q₁.a) % sc.k = L Q₂.b - L Q₁.a
          rw [nat_mod_of_ge (by omega) (by omega)]
          omega
        have hza : (z + sc.k - Q₁.a) % sc.k = (0 + sc.k - L Q₁.a) % sc.k := by
          rw [cyc_pos_diff hz Q₁.ha hz]
          have : (z + sc.k - z) % sc.k = 0 := by
            have : z + sc.k - z = sc.k := by omega
            rw [this, Nat.mod_self]
          rw [this]
        have hLa_pos : 0 < L Q₁.a := by
          by_contra h0
          have hLa0 : L Q₁.a = 0 := by omega
          have h00 : (z + sc.k - Q₁.a) % sc.k = 0 := by
            rw [hza, hLa0]; simp
          omega
        have hza' : (z + sc.k - Q₁.a) % sc.k = sc.k - L Q₁.a := by
          rw [hza, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hza', hjump] at hlt
        omega
    have hQ_lin := detour_arc_linearize sc hcard Q hz hzQ
    have hsub₁ : Q₁.arc ⊆ Q.arc := by
      intro u hu
      have hu_lt : u < sc.k := (Detour.mem_arc.mp hu).1
      rw [hQ₁_lin.2 u hu_lt] at hu
      rw [hQ_lin.2 u hu_lt]
      exact ⟨hu.1, lt_trans hu.2 he_lt⟩
    have hsub₂ : Q₂.arc ⊆ Q.arc := by
      intro u hu
      have hu_lt : u < sc.k := (Detour.mem_arc.mp hu).1
      rw [hQ₂_lin.2 u hu_lt] at hu
      rw [hQ_lin.2 u hu_lt]
      exact ⟨lt_trans hs_lt hu.1, hu.2⟩
    let F' := insert Q ((F.erase Q₁).erase Q₂)
    have hcov' : Finset.range sc.k ⊆ F'.biUnion Detour.arc := by
      intro u hu
      rcases Finset.mem_biUnion.mp (hFcov hu) with ⟨P, hPF, huP⟩
      by_cases h1 : P = Q₁
      · subst h1
        exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_insert_self _ _, hsub₁ huP⟩
      · by_cases h2 : P = Q₂
        · subst h2
          exact Finset.mem_biUnion.mpr ⟨Q, Finset.mem_insert_self _ _, hsub₂ huP⟩
        · exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hPF⟩⟩), huP⟩
    have hle := hFmin F' hcov'
    have hQ₂_er : Q₂ ∈ F.erase Q₁ := Finset.mem_erase.mpr ⟨hQne.symm, hQ₂⟩
    have hc1 : ((F.erase Q₁).erase Q₂).card + 1 = (F.erase Q₁).card :=
      Finset.card_erase_add_one hQ₂_er
    have hc2 : (F.erase Q₁).card + 1 = F.card := Finset.card_erase_add_one hQ₁
    have hc3 : F'.card ≤ ((F.erase Q₁).erase Q₂).card + 1 := Finset.card_insert_le _ _
    omega
  have h12 : ¬ (s₁ ≤ s₂ ∧ e₂ ≤ e₁) := by
    rintro ⟨hs, he⟩
    apply hnot_sub P₂ hP₂F P₁ hP₁F hne.symm
    intro u hu
    have hu_lt : u < sc.k := (Detour.mem_arc.mp hu).1
    rw [hlin₂.2 u hu_lt] at hu
    rw [hlin₁.2 u hu_lt]
    exact ⟨lt_of_le_of_lt hs hu.1, lt_of_lt_of_le hu.2 he⟩
  have h21 : ¬ (s₂ ≤ s₁ ∧ e₁ ≤ e₂) := by
    rintro ⟨hs, he⟩
    apply hnot_sub P₁ hP₁F P₂ hP₂F hne
    intro u hu
    have hu_lt : u < sc.k := (Detour.mem_arc.mp hu).1
    rw [hlin₁.2 u hu_lt] at hu
    rw [hlin₂.2 u hu_lt]
    exact ⟨lt_of_le_of_lt hs hu.1, lt_of_lt_of_le hu.2 he⟩
  by_cases hlt : s₁ < s₂
  · exact hmerge P₁ P₂ hP₁F hP₂F hne hx₁ hx₂ hzP₁ hzP₂ hlt (by omega)
  · by_cases hgt : s₂ < s₁
    · exact hmerge P₂ P₁ hP₂F hP₁F hne.symm hx₂ hx₁ hzP₂ hzP₁ hgt (by omega)
    · omega

/-! ### Section 4: Lemma A (`tau_le_one_of_three_girth_gt_two_n`) -/

theorem tau_le_one_of_three_girth_gt_two_n {n g : ℕ} (G : Digraph (Fin n))
    (hg3 : 3 ≤ g) (hg : ∀ k c, OMA.S_mo_293884.IsCycleAvoiding G ∅ k c → g ≤ k)
    (h : 2 * n < 3 * g) : OMA.S_mo_293884.tau G ≤ 1 := by
  by_cases hacyc : AcyclicOff G ∅
  · have h0 : tau G ≤ (∅ : Finset (Fin n)).card := tau_le_of_acyclicOff (by simpa using hacyc)
    simp at h0
    omega
  · unfold AcyclicOff at hacyc
    push Not at hacyc
    have hne : {m | ∃ c, IsCycleAvoiding G ∅ m c}.Nonempty := by
      rcases hacyc with ⟨m, c, hc⟩
      exact ⟨m, c, hc⟩
    let k := sInf {m | ∃ c, IsCycleAvoiding G ∅ m c}
    rcases Nat.sInf_mem hne with ⟨c, hc⟩
    have hmin : ∀ m d, IsCycleAvoiding G ∅ m d → k ≤ m :=
      fun m d hd => Nat.sInf_le ⟨d, hd⟩
    have hgk : g ≤ k := hg k c hc
    let sc : ShortestCycle G := ⟨k, c, by omega, hc, hmin⟩
    have hsc_k : sc.k = k := rfl
    have hk_le_n : k ≤ n := sc.k_le_n
    have hRcard : sc.R.card = n - k := sc.card_R
    have h2R : 2 * sc.R.card < k := by omega
    have hRle : sc.R.card ≤ sc.k - 2 := by omega
    by_contra hgt1
    have hnot : ∀ i < sc.k, ¬ AcyclicOff G ((((sc.R \ sc.R) ∪ {sc.c i} : Finset (Fin n)) : Set (Fin n))) := by
      intro i _ hA
      have hset : (((sc.R \ sc.R) ∪ {sc.c i} : Finset (Fin n)) : Set (Fin n)) =
          (({sc.c i} : Finset (Fin n)) : Set (Fin n)) := by
        simp
      rw [hset] at hA
      have htau := tau_le_of_acyclicOff hA
      simp at htau
      omega
    rcases two_detour_theorem sc (Finset.Subset.refl _) hRle hnot with ⟨P₁, P₂, hcov⟩
    have h1 : sc.k ≤ (P₁.arc ∪ P₂.arc).card :=
      calc sc.k = (Finset.range sc.k).card := (Finset.card_range sc.k).symm
        _ ≤ (P₁.arc ∪ P₂.arc).card := Finset.card_le_card hcov
    have h2 : (P₁.arc ∪ P₂.arc).card ≤ P₁.arc.card + P₂.arc.card := Finset.card_union_le _ _
    have h3 : P₁.arc.card ≤ P₁.w.toFinset.card := P₁.card_arc_le_toFinset sc hRle
    have h4 : P₂.arc.card ≤ P₂.w.toFinset.card := P₂.card_arc_le_toFinset sc hRle
    have h5 : P₁.w.toFinset.card ≤ sc.R.card :=
      Finset.card_le_card (fun v hv => P₁.hw.2.1 v (List.mem_toFinset.mp hv))
    have h6 : P₂.w.toFinset.card ≤ sc.R.card :=
      Finset.card_le_card (fun v hv => P₂.hw.2.1 v (List.mem_toFinset.mp hv))
    omega

/-! ### Section 5: Sublemma 2b (DAG Geodesic-Hitting Theorem) -/

private def ReachIn {n : ℕ} (G : Digraph (Fin n)) (R : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ w, ∃ hw : IsWalk G R w, w.head hw.1 = u ∧ w.getLast hw.1 = v

private noncomputable def distIn {n : ℕ} (G : Digraph (Fin n)) (R : Finset (Fin n))
    (u v : Fin n) : ℕ :=
  sInf {d | ∃ w, ∃ hw : IsWalk G R w, w.head hw.1 = u ∧ w.getLast hw.1 = v ∧ w.length - 1 = d}

private def IsLong {n : ℕ} (G : Digraph (Fin n)) (R : Finset (Fin n)) (M : ℕ)
    (u v : Fin n) : Prop :=
  ReachIn G R u v ∧ M ≤ distIn G R u v

private lemma distIn_le_of_walk {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {w : List (Fin n)} (hw : IsWalk G R w) {u v : Fin n}
    (hu : w.head hw.1 = u) (hv : w.getLast hw.1 = v) :
    distIn G R u v ≤ w.length - 1 :=
  Nat.sInf_le ⟨w, hw, hu, hv, rfl⟩

private lemma ReachIn.exists_shortest {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {u v : Fin n} (h : ReachIn G R u v) :
    ∃ w, ∃ hw : IsWalk G R w, w.head hw.1 = u ∧ w.getLast hw.1 = v ∧
      w.length - 1 = distIn G R u v := by
  rcases h with ⟨w, hw, hu, hv⟩
  have hne : {d | ∃ w, ∃ hw : IsWalk G R w, w.head hw.1 = u ∧ w.getLast hw.1 = v ∧
      w.length - 1 = d}.Nonempty := ⟨w.length - 1, w, hw, hu, hv, rfl⟩
  exact Nat.sInf_mem hne

private lemma ReachIn.trans_dist {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {u v z : Fin n} (h1 : ReachIn G R u v) (h2 : ReachIn G R v z) :
    ReachIn G R u z ∧ distIn G R u z ≤ distIn G R u v + distIn G R v z := by
  rcases h1.exists_shortest with ⟨w₁, hw₁, hu₁, hv₁, hd₁⟩
  rcases h2.exists_shortest with ⟨w₂, hw₂, hv₂, hz₂, hd₂⟩
  have hi₁ : w₁.length - 1 < w₁.length := by have := hw₁.length_pos; omega
  have hi₂ : 0 < w₂.length := hw₂.length_pos
  have heq : w₁[w₁.length - 1] = w₂[0] := by
    rw [← List.getLast_eq_getElem hw₁.1, ← List.head_eq_getElem_zero hw₂.1, hv₁, hv₂]
  let w := w₁.take (w₁.length - 1) ++ w₂.drop 0
  have hw : IsWalk G R w := hw₁.splice hw₂ hi₁ hi₂ heq
  have hhead : w.head hw.1 = u := by rw [hw₁.splice_head hw₂ hi₁ hi₂ heq, hu₁]
  have hlast : w.getLast hw.1 = z := by rw [hw₁.splice_getLast hw₂ hi₁ hi₂ heq, hz₂]
  have hlen : w.length - 1 = (w₁.length - 1) + (w₂.length - 1) := by
    have h1 := hw₁.length_pos
    have h2 := hw₂.length_pos
    simp only [w, List.length_append, List.length_take, List.length_drop]
    omega
  refine ⟨⟨w, hw, hhead, hlast⟩, ?_⟩
  have hle := distIn_le_of_walk hw hhead hlast
  omega

private lemma no_nonempty_mutual_reach {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    (hR : AcyclicOff G (Rᶜ : Set (Fin n))) {w₁ w₂ : List (Fin n)}
    (hw₁ : IsWalk G R w₁) (hw₂ : IsWalk G R w₂)
    (hlen₁ : 2 ≤ w₁.length)
    (h12 : w₁.getLast hw₁.1 = w₂.head hw₂.1)
    (h21 : w₂.getLast hw₂.1 = w₁.head hw₁.1) : False := by
  have hi₁ : w₁.length - 1 < w₁.length := by omega
  have hi₂ : 0 < w₂.length := hw₂.length_pos
  have heq : w₁[w₁.length - 1] = w₂[0] := by
    rw [← List.getLast_eq_getElem hw₁.1, ← List.head_eq_getElem_zero hw₂.1, h12]
  let w := w₁.take (w₁.length - 1) ++ w₂.drop 0
  have hw : IsWalk G R w := hw₁.splice hw₂ hi₁ hi₂ heq
  have hhead : w.head hw.1 = w₁.head hw₁.1 := hw₁.splice_head hw₂ hi₁ hi₂ heq
  have hlast : w.getLast hw.1 = w₂.getLast hw₂.1 := hw₁.splice_getLast hw₂ hi₁ hi₂ heq
  have hlen : 2 ≤ w.length := by
    have := hw₂.length_pos
    simp only [w, List.length_append, List.length_take, List.length_drop]
    omega
  exact no_return_walk_of_acyclic hR hw hlen (by rw [hhead, hlast, h21])

private lemma card_sum_le_of_disjoint2 {α : Type*} [DecidableEq α] {E A B : Finset α}
    (hA : A ⊆ E) (hB : B ⊆ E) (hAB : Disjoint A B) : A.card + B.card ≤ E.card := by
  rw [← Finset.card_union_of_disjoint hAB]
  exact Finset.card_le_card (Finset.union_subset hA hB)

private lemma card_sum_le_of_disjoint3 {α : Type*} [DecidableEq α] {E A B C : Finset α}
    (hA : A ⊆ E) (hB : B ⊆ E) (hC : C ⊆ E)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    A.card + B.card + C.card ≤ E.card := by
  have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint h1]
  exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hA hB) hC)

private lemma card_sum_le_of_disjoint4 {α : Type*} [DecidableEq α] {E A B C D : Finset α}
    (hA : A ⊆ E) (hB : B ⊆ E) (hC : C ⊆ E) (hD : D ⊆ E)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    A.card + B.card + C.card + D.card ≤ E.card := by
  have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h2 : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint h1,
    ← Finset.card_union_of_disjoint h2]
  exact Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (Finset.union_subset hA hB) hC) hD)

private lemma card_sum_le_of_disjoint5 {α : Type*} [DecidableEq α] {E A B C D F : Finset α}
    (hA : A ⊆ E) (hB : B ⊆ E) (hC : C ⊆ E) (hD : D ⊆ E) (hF : F ⊆ E)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAF : Disjoint A F)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBF : Disjoint B F)
    (hCD : Disjoint C D) (hCF : Disjoint C F) (hDF : Disjoint D F) :
    A.card + B.card + C.card + D.card + F.card ≤ E.card := by
  have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have h2 : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have h3 : Disjoint (A ∪ B ∪ C ∪ D) F :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAF, hBF⟩, hCF⟩, hDF⟩
  rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint h1,
    ← Finset.card_union_of_disjoint h2, ← Finset.card_union_of_disjoint h3]
  exact Finset.card_le_card
    (Finset.union_subset
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hA hB) hC) hD) hF)

private structure DAGGeo {n : ℕ} (G : Digraph (Fin n)) (R : Finset (Fin n)) (M : ℕ) where
  hR : AcyclicOff G (Rᶜ : Set (Fin n))
  hM : 1 ≤ M
  hs : 2 * R.card < 3 * (M + 1)
  w₀ : List (Fin n)
  hw₀ : IsWalk G R w₀
  hshort : w₀.length - 1 = distIn G R (w₀.head hw₀.1) (w₀.getLast hw₀.1)
  hL : M ≤ w₀.length - 1

private def DAGGeo.L {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : ℕ :=
  dg.w₀.length - 1

private def DAGGeo.x {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) (i : ℕ) : Fin n :=
  dg.w₀.getD i (dg.w₀.head dg.hw₀.1)

private def DAGGeo.V₀ {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : Finset (Fin n) :=
  dg.w₀.toFinset

private def DAGGeo.E {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : Finset (Fin n) :=
  R \ dg.V₀

private lemma DAGGeo.len_eq {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.w₀.length = dg.L + 1 := by
  have := dg.hw₀.length_pos
  dsimp only [DAGGeo.L]
  omega

private lemma DAGGeo.nodup {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.w₀.Nodup :=
  dg.hw₀.nodup_of_acyclic dg.hR

private lemma DAGGeo.x_eq {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i : ℕ} (hi : i ≤ dg.L) :
    dg.x i = dg.w₀[i]'(by have := dg.len_eq; omega) := by
  have hlt : i < dg.w₀.length := by have := dg.len_eq; omega
  simp only [DAGGeo.x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private lemma DAGGeo.x_inj {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i j : ℕ} (hi : i ≤ dg.L) (hj : j ≤ dg.L) (heq : dg.x i = dg.x j) :
    i = j := by
  rw [dg.x_eq hi, dg.x_eq hj] at heq
  have hi' : i < dg.w₀.length := by have := dg.len_eq; omega
  have hj' : j < dg.w₀.length := by have := dg.len_eq; omega
  have hinj : (⟨i, hi'⟩ : Fin dg.w₀.length) = ⟨j, hj'⟩ :=
    (List.nodup_iff_injective_getElem.mp dg.nodup) heq
  exact congrArg Fin.val hinj

private lemma DAGGeo.x_mem_V₀ {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i : ℕ} (hi : i ≤ dg.L) : dg.x i ∈ dg.V₀ := by
  rw [dg.x_eq hi]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

private lemma DAGGeo.x_mem_R {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i : ℕ} (hi : i ≤ dg.L) : dg.x i ∈ R :=
  dg.hw₀.2.1 _ (List.mem_toFinset.mp (dg.x_mem_V₀ hi))

private lemma DAGGeo.mem_V₀_iff {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {v : Fin n} : v ∈ dg.V₀ ↔ ∃ i ≤ dg.L, dg.x i = v := by
  constructor
  · intro hv
    rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨i, hi, rfl⟩
    have hle : i ≤ dg.L := by have := dg.len_eq; omega
    exact ⟨i, hle, dg.x_eq hle⟩
  · rintro ⟨i, hi, rfl⟩
    exact dg.x_mem_V₀ hi

private lemma DAGGeo.V₀_sub_R {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.V₀ ⊆ R :=
  fun v hv => dg.hw₀.2.1 v (List.mem_toFinset.mp hv)

private lemma DAGGeo.E_sub_R {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.E ⊆ R :=
  Finset.sdiff_subset

private lemma DAGGeo.not_mem_V₀_of_mem_E {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {v : Fin n} (hv : v ∈ dg.E) : v ∉ dg.V₀ :=
  (Finset.mem_sdiff.mp hv).2

private lemma DAGGeo.card_V₀ {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.V₀.card = dg.L + 1 := by
  rw [DAGGeo.V₀, List.toFinset_card_of_nodup dg.nodup, dg.len_eq]

private lemma DAGGeo.card_E_add {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : dg.E.card + (dg.L + 1) = R.card := by
  have hle : dg.V₀.card ≤ R.card := Finset.card_le_card dg.V₀_sub_R
  have hsdiff : dg.E.card = R.card - dg.V₀.card := by
    unfold DAGGeo.E
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr dg.V₀_sub_R]
  rw [dg.card_V₀] at hle hsdiff
  omega

private lemma DAGGeo.two_card_E_le {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) : 2 * dg.E.card ≤ M := by
  have h1 := dg.card_E_add
  have h2 := dg.hs
  have h3 : M ≤ dg.L := dg.hL
  omega

private lemma DAGGeo.geo_seg {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ dg.L) :
    let seg := (dg.w₀.drop i).take (j - i + 1)
    ∃ hseg : IsWalk G R seg,
      seg.length = j - i + 1 ∧
      seg.head hseg.1 = dg.x i ∧
      seg.getLast hseg.1 = dg.x j ∧
      ∀ v ∈ seg, ∃ r, i ≤ r ∧ r ≤ j ∧ v = dg.x r := by
  intro seg
  have hlen0 := dg.len_eq
  have hseg : IsWalk G R seg := dg.hw₀.slice (a := i) (len := j - i + 1) (by omega) (by omega)
  have hlen : seg.length = j - i + 1 := by
    simp only [seg, List.length_take, List.length_drop]; omega
  refine ⟨hseg, hlen, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, dg.x_eq (by omega)]
    simp only [seg, List.getElem_take, List.getElem_drop, Nat.add_zero]
  · rw [List.getLast_eq_getElem, dg.x_eq hj]
    simp only [seg, hlen, List.getElem_take, List.getElem_drop]
    congr 1; omega
  · intro v hv
    rcases List.getElem_of_mem hv with ⟨t, ht, rfl⟩
    rw [hlen] at ht
    refine ⟨i + t, by omega, by omega, ?_⟩
    rw [dg.x_eq (by omega)]
    simp only [seg, List.getElem_take, List.getElem_drop]

private lemma DAGGeo.reach_x {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ dg.L) :
    ReachIn G R (dg.x i) (dg.x j) ∧ distIn G R (dg.x i) (dg.x j) = j - i := by
  rcases dg.geo_seg hij hj with ⟨hseg, hlen, hhead, hlast, _⟩
  have hreach : ReachIn G R (dg.x i) (dg.x j) := ⟨_, hseg, hhead, hlast⟩
  have hle : distIn G R (dg.x i) (dg.x j) ≤ j - i := by
    have := distIn_le_of_walk hseg hhead hlast
    omega
  refine ⟨hreach, le_antisymm hle ?_⟩
  rcases dg.geo_seg (Nat.zero_le i) (by omega) with ⟨hseg1, hlen1, hhead1, hlast1, _⟩
  rcases dg.geo_seg hj (le_refl dg.L) with ⟨hseg3, hlen3, hhead3, hlast3, _⟩
  have hr1 : ReachIn G R (dg.x 0) (dg.x i) := ⟨_, hseg1, hhead1, hlast1⟩
  have hd1 : distIn G R (dg.x 0) (dg.x i) ≤ i := by
    have := distIn_le_of_walk hseg1 hhead1 hlast1; omega
  have hr3 : ReachIn G R (dg.x j) (dg.x dg.L) := ⟨_, hseg3, hhead3, hlast3⟩
  have hd3 : distIn G R (dg.x j) (dg.x dg.L) ≤ dg.L - j := by
    have := distIn_le_of_walk hseg3 hhead3 hlast3; omega
  have h12 := hr1.trans_dist hreach
  have h123 := h12.1.trans_dist hr3
  have h0 : dg.x 0 = dg.w₀.head dg.hw₀.1 := by
    rw [dg.x_eq (Nat.zero_le _), List.head_eq_getElem_zero]
  have hL : dg.x dg.L = dg.w₀.getLast dg.hw₀.1 := by
    rw [dg.x_eq (le_refl _), List.getLast_eq_getElem]; rfl
  have hdist0L : distIn G R (dg.x 0) (dg.x dg.L) = dg.L := by
    rw [h0, hL]; exact dg.hshort.symm
  omega

private lemma DAGGeo.idx_lt_of_walk {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i j : ℕ} (hi : i ≤ dg.L) (_hj : j ≤ dg.L)
    {w : List (Fin n)} (hw : IsWalk G R w) (hlen : 2 ≤ w.length)
    (h1 : w.head hw.1 = dg.x i) (h2 : w.getLast hw.1 = dg.x j) : i < j := by
  by_contra hge
  have hji : j ≤ i := by omega
  rcases dg.geo_seg hji hi with ⟨hseg, _, hhead, hlast, _⟩
  exact no_nonempty_mutual_reach dg.hR hw hseg hlen (by rw [h2, hhead]) (by rw [hlast, h1])

private lemma DAGGeo.idx_le_of_walk {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) {i j : ℕ} (hi : i ≤ dg.L) (hj : j ≤ dg.L)
    {w : List (Fin n)} (hw : IsWalk G R w)
    (h1 : w.head hw.1 = dg.x i) (h2 : w.getLast hw.1 = dg.x j) : i ≤ j := by
  by_cases hlen : 2 ≤ w.length
  · exact le_of_lt (dg.idx_lt_of_walk hi hj hw hlen h1 h2)
  · have hlen1 : w.length = 1 := by have := hw.length_pos; omega
    have heq : dg.x i = dg.x j := by
      rw [← h1, ← h2, List.head_eq_getElem_zero, List.getLast_eq_getElem]
      congr 1; omega
    exact le_of_eq (dg.x_inj hi hj heq)

private structure WalkDecomp {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) (w : List (Fin n)) (hw : IsWalk G R w) where
  tFirst : ℕ
  tLast : ℕ
  p : ℕ
  q : ℕ
  htFirst : tFirst < w.length
  htLast : tLast < w.length
  ht_le : tFirst ≤ tLast
  hp : p ≤ dg.L
  hq : q ≤ dg.L
  hpq : p ≤ q
  hwFirst : w[tFirst] = dg.x p
  hwLast : w[tLast] = dg.x q
  hpre_E : ∀ t (ht : t < tFirst), w[t]'(by omega) ∈ dg.E
  hsuf_E : ∀ t (ht : t < w.length), tLast < t → w[t] ∈ dg.E
  hbounds : ∀ t (ht : t < w.length) i, i ≤ dg.L → w[t] = dg.x i → p ≤ i ∧ i ≤ q

private def WalkDecomp.pre {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : Finset (Fin n) :=
  (w.take wd.tFirst).toFinset

private def WalkDecomp.suf {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : Finset (Fin n) :=
  (w.drop (wd.tLast + 1)).toFinset

private lemma WalkDecomp.pre_sub {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : wd.pre ⊆ dg.E := by
  intro v hv
  rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨t, ht, rfl⟩
  have ht_lt : t < wd.tFirst := by
    rw [List.length_take_of_le (le_of_lt wd.htFirst)] at ht; exact ht
  simpa using wd.hpre_E t ht_lt

private lemma WalkDecomp.suf_sub {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : wd.suf ⊆ dg.E := by
  intro v hv
  rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨t, ht, rfl⟩
  simp only [List.length_drop] at ht
  simp only [List.getElem_drop]
  exact wd.hsuf_E (wd.tLast + 1 + t) (by omega) (by omega)

private lemma WalkDecomp.card_pre {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : wd.pre.card = wd.tFirst := by
  have hnd : (w.take wd.tFirst).Nodup := (hw.nodup_of_acyclic dg.hR).take
  rw [WalkDecomp.pre, List.toFinset_card_of_nodup hnd, List.length_take_of_le (le_of_lt wd.htFirst)]

private lemma WalkDecomp.card_suf {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : wd.suf.card = w.length - 1 - wd.tLast := by
  have hnd : (w.drop (wd.tLast + 1)).Nodup := (hw.nodup_of_acyclic dg.hR).drop
  rw [WalkDecomp.suf, List.toFinset_card_of_nodup hnd, List.length_drop]
  omega

private lemma WalkDecomp.disjoint_pre_suf {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) : Disjoint wd.pre wd.suf := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases List.getElem_of_mem (List.mem_toFinset.mp hv1) with ⟨t1, ht1, hEq1⟩
  rcases List.getElem_of_mem (List.mem_toFinset.mp hv2) with ⟨t2, ht2, hEq2⟩
  have ht1' : t1 < wd.tFirst := by
    rw [List.length_take_of_le (le_of_lt wd.htFirst)] at ht1; exact ht1
  simp only [List.length_drop] at ht2
  simp only [List.getElem_take] at hEq1
  simp only [List.getElem_drop] at hEq2
  have hnd := hw.nodup_of_acyclic dg.hR
  have h1 : t1 < w.length := by have := wd.htFirst; omega
  have h2 : wd.tLast + 1 + t2 < w.length := by omega
  have hinj : (⟨t1, h1⟩ : Fin w.length) = ⟨wd.tLast + 1 + t2, h2⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (hEq1.trans hEq2.symm)
  have hval : t1 = wd.tLast + 1 + t2 := congrArg Fin.val hinj
  have := wd.ht_le
  omega

private lemma WalkDecomp.mem_pre_iff {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) {y : Fin n} :
    y ∈ wd.pre ↔ ∃ (t : ℕ) (ht : t < wd.tFirst), w[t]'(by have := wd.htFirst; omega) = y := by
  constructor
  · intro hy
    rcases List.getElem_of_mem (List.mem_toFinset.mp hy) with ⟨t, ht, hEq⟩
    have ht' : t < wd.tFirst := by
      rw [List.length_take_of_le (le_of_lt wd.htFirst)] at ht; exact ht
    exact ⟨t, ht', by simpa using hEq⟩
  · rintro ⟨t, ht, rfl⟩
    rw [WalkDecomp.pre, List.mem_toFinset]
    have hlt : t < (w.take wd.tFirst).length := by
      rw [List.length_take_of_le (le_of_lt wd.htFirst)]; exact ht
    have hmem := List.getElem_mem hlt
    simpa using hmem

private lemma WalkDecomp.mem_suf_iff {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) {y : Fin n} :
    y ∈ wd.suf ↔ ∃ (t : ℕ) (ht : t < w.length), wd.tLast < t ∧ w[t] = y := by
  constructor
  · intro hy
    rcases List.getElem_of_mem (List.mem_toFinset.mp hy) with ⟨t, ht, hEq⟩
    simp only [List.length_drop] at ht
    simp only [List.getElem_drop] at hEq
    exact ⟨wd.tLast + 1 + t, by omega, by omega, hEq⟩
  · rintro ⟨t, ht, hgt, rfl⟩
    rw [WalkDecomp.suf, List.mem_toFinset]
    have hlt : t - (wd.tLast + 1) < (w.drop (wd.tLast + 1)).length := by
      simp only [List.length_drop]; omega
    have hmem := List.getElem_mem hlt
    simp only [List.getElem_drop] at hmem
    have hidx : wd.tLast + 1 + (t - (wd.tLast + 1)) = t := by omega
    simpa [hidx] using hmem

private lemma WalkDecomp.reach_head_xp {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) :
    ReachIn G R (w.head hw.1) (dg.x wd.p) ∧
      distIn G R (w.head hw.1) (dg.x wd.p) ≤ wd.pre.card := by
  have hpref : IsWalk G R (w.take (wd.tFirst + 1)) :=
    hw.take_prefix (by omega) (by have := wd.htFirst; omega)
  have hlen : (w.take (wd.tFirst + 1)).length = wd.tFirst + 1 :=
    List.length_take_of_le (by have := wd.htFirst; omega)
  have hhead : (w.take (wd.tFirst + 1)).head hpref.1 = w.head hw.1 := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
  have hlast : (w.take (wd.tFirst + 1)).getLast hpref.1 = dg.x wd.p := by
    rw [List.getLast_eq_getElem]
    simp only [hlen, List.getElem_take]
    simpa using wd.hwFirst
  refine ⟨⟨_, hpref, hhead, hlast⟩, ?_⟩
  have hle := distIn_le_of_walk hpref hhead hlast
  rw [wd.card_pre]
  omega

private lemma WalkDecomp.reach_xq_last {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) :
    ReachIn G R (dg.x wd.q) (w.getLast hw.1) ∧
      distIn G R (dg.x wd.q) (w.getLast hw.1) ≤ wd.suf.card := by
  have hsuf : IsWalk G R (w.drop wd.tLast) := hw.drop_suffix wd.htLast
  have hhead : (w.drop wd.tLast).head hsuf.1 = dg.x wd.q := by
    rw [List.head_eq_getElem_zero]
    simp only [List.getElem_drop, Nat.add_zero]
    exact wd.hwLast
  have hlast : (w.drop wd.tLast).getLast hsuf.1 = w.getLast hw.1 := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [List.length_drop, List.getElem_drop]
    congr 1; have := wd.htLast; omega
  refine ⟨⟨_, hsuf, hhead, hlast⟩, ?_⟩
  have hle := distIn_le_of_walk hsuf hhead hlast
  rw [wd.card_suf, List.length_drop] at *
  have := wd.htLast
  omega

private lemma WalkDecomp.long_ineq {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1)) :
    M ≤ wd.pre.card + (wd.q - wd.p) + wd.suf.card := by
  have h1 := wd.reach_head_xp
  have h2 := dg.reach_x wd.hpq wd.hq
  have h3 := wd.reach_xq_last
  have h12 := h1.1.trans_dist h2.1
  have h123 := h12.1.trans_dist h3.1
  have hM := hlong.2
  omega

private lemma WalkDecomp.exists_walk_to_xp {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) {y : Fin n} (hy : y ∈ wd.pre) :
    ∃ w₁, ∃ hw₁ : IsWalk G R w₁, 2 ≤ w₁.length ∧
      w₁.head hw₁.1 = y ∧ w₁.getLast hw₁.1 = dg.x wd.p := by
  rcases wd.mem_pre_iff.mp hy with ⟨t, ht, hEq⟩
  let w₁ := (w.drop t).take (wd.tFirst - t + 1)
  have hw₁ : IsWalk G R w₁ := hw.slice (a := t) (len := wd.tFirst - t + 1)
    (by omega) (by have := wd.htFirst; omega)
  have hlen : w₁.length = wd.tFirst - t + 1 := by
    simp only [w₁, List.length_take, List.length_drop]; have := wd.htFirst; omega
  refine ⟨w₁, hw₁, by omega, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero]
    simp only [w₁, List.getElem_take, List.getElem_drop, Nat.add_zero]
    exact hEq
  · rw [List.getLast_eq_getElem]
    simp only [w₁, hlen, List.getElem_take, List.getElem_drop]
    have hidx : t + (wd.tFirst - t) = wd.tFirst := by omega
    simpa [hidx] using wd.hwFirst

private lemma WalkDecomp.exists_walk_from_xq {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} {dg : DAGGeo G R M} {w : List (Fin n)} {hw : IsWalk G R w}
    (wd : WalkDecomp dg w hw) {y : Fin n} (hy : y ∈ wd.suf) :
    ∃ w₁, ∃ hw₁ : IsWalk G R w₁, 2 ≤ w₁.length ∧
      w₁.head hw₁.1 = dg.x wd.q ∧ w₁.getLast hw₁.1 = y := by
  rcases wd.mem_suf_iff.mp hy with ⟨t, ht, hgt, hEq⟩
  let w₁ := (w.drop wd.tLast).take (t - wd.tLast + 1)
  have hw₁ : IsWalk G R w₁ := hw.slice (a := wd.tLast) (len := t - wd.tLast + 1)
    (by omega) (by omega)
  have hlen : w₁.length = t - wd.tLast + 1 := by
    simp only [w₁, List.length_take, List.length_drop]; omega
  refine ⟨w₁, hw₁, by omega, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero]
    simp only [w₁, List.getElem_take, List.getElem_drop, Nat.add_zero]
    exact wd.hwLast
  · rw [List.getLast_eq_getElem]
    simp only [w₁, hlen, List.getElem_take, List.getElem_drop]
    have hidx : wd.tLast + (t - wd.tLast) = t := by omega
    simpa [hidx] using hEq

private lemma DAGGeo.decompose_long_walk {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} (dg : DAGGeo G R M) {w : List (Fin n)} (hw : IsWalk G R w)
    (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1)) :
    Nonempty (WalkDecomp dg w hw) := by
  classical
  let hit : Finset ℕ := (Finset.range w.length).filter
    (fun t => if ht : t < w.length then w[t] ∈ dg.V₀ else False)
  have hhit_ne : hit.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : w.toFinset ⊆ dg.E := by
      intro v hv
      rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨t, ht, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨hw.2.1 _ (List.getElem_mem ht), ?_⟩
      intro hV₀
      have hmem : t ∈ hit := by
        simp only [hit, Finset.mem_filter, Finset.mem_range, dif_pos ht]
        exact ⟨ht, hV₀⟩
      rw [hemp] at hmem
      simp at hmem
    have hnd := hw.nodup_of_acyclic dg.hR
    have hcard : w.length ≤ dg.E.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card hsub
    have hdist := distIn_le_of_walk hw rfl rfl
    have hM := hlong.2
    have h2E := dg.two_card_E_le
    have hM1 := dg.hM
    omega
  let tFirst := hit.min' hhit_ne
  let tLast := hit.max' hhit_ne
  have htFirst_mem : tFirst ∈ hit := Finset.min'_mem hit hhit_ne
  have htLast_mem : tLast ∈ hit := Finset.max'_mem hit hhit_ne
  have htFirst : tFirst < w.length := Finset.mem_range.mp (Finset.mem_filter.mp htFirst_mem).1
  have htLast : tLast < w.length := Finset.mem_range.mp (Finset.mem_filter.mp htLast_mem).1
  have ht_le : tFirst ≤ tLast := Finset.min'_le hit tLast htLast_mem
  have hwFirst_V₀ : w[tFirst] ∈ dg.V₀ := by
    have := (Finset.mem_filter.mp htFirst_mem).2
    simpa [dif_pos htFirst] using this
  have hwLast_V₀ : w[tLast] ∈ dg.V₀ := by
    have := (Finset.mem_filter.mp htLast_mem).2
    simpa [dif_pos htLast] using this
  rcases dg.mem_V₀_iff.mp hwFirst_V₀ with ⟨p, hp, hxp⟩
  rcases dg.mem_V₀_iff.mp hwLast_V₀ with ⟨q, hq, hxq⟩
  have hle_between : ∀ (a b : ℕ) (ha : a < w.length) (hb : b < w.length) (ia ib : ℕ),
      a ≤ b → ia ≤ dg.L → ib ≤ dg.L → w[a] = dg.x ia → w[b] = dg.x ib → ia ≤ ib := by
    intro a b ha hb ia ib hab hia hib hwa hwb
    let seg := (w.drop a).take (b - a + 1)
    have hseg : IsWalk G R seg := hw.slice (a := a) (len := b - a + 1) (by omega) (by omega)
    have hlen : seg.length = b - a + 1 := by
      simp only [seg, List.length_take, List.length_drop]; omega
    have h1 : seg.head hseg.1 = dg.x ia := by
      rw [List.head_eq_getElem_zero]
      simp only [seg, List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact hwa
    have h2 : seg.getLast hseg.1 = dg.x ib := by
      rw [List.getLast_eq_getElem]
      simp only [seg, hlen, List.getElem_take, List.getElem_drop]
      have hidx : a + (b - a) = b := by omega
      simpa [hidx] using hwb
    exact dg.idx_le_of_walk hia hib hseg h1 h2
  have hpq : p ≤ q := hle_between tFirst tLast htFirst htLast p q ht_le hp hq hxp.symm hxq.symm
  refine ⟨⟨tFirst, tLast, p, q, htFirst, htLast, ht_le, hp, hq, hpq, hxp.symm, hxq.symm,
    ?_, ?_, ?_⟩⟩
  · intro t ht
    have ht_len : t < w.length := by omega
    refine Finset.mem_sdiff.mpr ⟨hw.2.1 _ (List.getElem_mem ht_len), ?_⟩
    intro hV₀
    have hmem : t ∈ hit := by
      simp only [hit, Finset.mem_filter, Finset.mem_range, dif_pos ht_len]
      exact ⟨ht_len, hV₀⟩
    have := Finset.min'_le hit t hmem
    omega
  · intro t ht hgt
    refine Finset.mem_sdiff.mpr ⟨hw.2.1 _ (List.getElem_mem ht), ?_⟩
    intro hV₀
    have hmem : t ∈ hit := by
      simp only [hit, Finset.mem_filter, Finset.mem_range, dif_pos ht]
      exact ⟨ht, hV₀⟩
    have := Finset.le_max' hit t hmem
    omega
  · intro t ht i hi hwi
    have hV₀ : w[t] ∈ dg.V₀ := by rw [hwi]; exact dg.x_mem_V₀ hi
    have hmem : t ∈ hit := by
      simp only [hit, Finset.mem_filter, Finset.mem_range, dif_pos ht]
      exact ⟨ht, hV₀⟩
    have h1 : tFirst ≤ t := Finset.min'_le hit t hmem
    have h2 : t ≤ tLast := Finset.le_max' hit t hmem
    exact ⟨hle_between tFirst t htFirst ht p i h1 hp hi hxp.symm hwi,
      hle_between t tLast ht htLast i q h2 hi hq hwi hxq.symm⟩

private structure Bypass {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (dg : DAGGeo G R M) where
  a : ℕ
  b : ℕ
  ha : a ≤ dg.L
  hb : b ≤ dg.L
  w : List (Fin n)
  hw : IsWalk G dg.E w
  hstart : G.Adj (dg.x a) (w.head hw.1)
  hend : G.Adj (w.getLast hw.1) (dg.x b)

private def Bypass.arc {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} (Q : Bypass dg) : Finset ℕ :=
  Finset.Ioo Q.a Q.b

private lemma Bypass.fullWalk {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} (Q : Bypass dg) :
    let fw := ([dg.x Q.a] ++ Q.w) ++ [dg.x Q.b]
    ∃ hfw : IsWalk G R fw, fw.length = Q.w.length + 2 ∧
      fw.head hfw.1 = dg.x Q.a ∧ fw.getLast hfw.1 = dg.x Q.b := by
  intro fw
  have hw1 : IsWalk G R [dg.x Q.a] := IsWalk.singleton (dg.x_mem_R Q.ha)
  have hw2 : IsWalk G R Q.w := Q.hw.mono dg.E_sub_R
  have hw12 : IsWalk G R ([dg.x Q.a] ++ Q.w) := hw1.append_of_adj hw2 (by simpa using Q.hstart)
  have hw3 : IsWalk G R [dg.x Q.b] := IsWalk.singleton (dg.x_mem_R Q.hb)
  have hfw : IsWalk G R fw := hw12.append_of_adj hw3 (by
    rw [List.getLast_append_of_ne_nil _ hw2.1]; simpa using Q.hend)
  refine ⟨hfw, by simp [fw], ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hw12.1]; simp
  · rw [List.getLast_append_of_ne_nil _ hw3.1]; simp

private lemma Bypass.a_lt_b {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} (Q : Bypass dg) : Q.a < Q.b := by
  rcases Q.fullWalk with ⟨hfw, hlen, hhead, hlast⟩
  exact dg.idx_lt_of_walk Q.ha Q.hb hfw (by omega) hhead hlast

private lemma Bypass.b_sub_a_le {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} (Q : Bypass dg) : Q.b - Q.a ≤ Q.w.length + 1 := by
  rcases Q.fullWalk with ⟨hfw, hlen, hhead, hlast⟩
  have hdist := (dg.reach_x (le_of_lt Q.a_lt_b) Q.hb).2
  have hle := distIn_le_of_walk hfw hhead hlast
  omega

private lemma Bypass.card_arc_le_toFinset {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} {dg : DAGGeo G R M} (Q : Bypass dg) : Q.arc.card ≤ Q.w.toFinset.card := by
  have hnd : Q.w.Nodup := (Q.hw.mono dg.E_sub_R).nodup_of_acyclic dg.hR
  rw [Bypass.arc, Nat.card_Ioo, List.toFinset_card_of_nodup hnd]
  have := Q.b_sub_a_le
  omega

private lemma Bypass.b_sub_a_le_E {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    {dg : DAGGeo G R M} (Q : Bypass dg) : Q.b - Q.a ≤ dg.E.card + 1 := by
  have hnd : Q.w.Nodup := (Q.hw.mono dg.E_sub_R).nodup_of_acyclic dg.hR
  have hlen : Q.w.length ≤ dg.E.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun v hv => Q.hw.2.1 v (List.mem_toFinset.mp hv))
  have := Q.b_sub_a_le
  omega

private lemma DAGGeo.exists_bypass_of_avoiding {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} (dg : DAGGeo G R M) {w : List (Fin n)} (hw : IsWalk G R w)
    (wd : WalkDecomp dg w hw) {i : ℕ} (_hi : i ≤ dg.L)
    (hp_le : wd.p ≤ i) (hi_le : i ≤ wd.q) (hnot : dg.x i ∉ w) :
    ∃ Q : Bypass dg, i ∈ Q.arc := by
  classical
  have hp_lt : wd.p < i := by
    by_contra h
    have heq : wd.p = i := by omega
    apply hnot
    rw [← heq, ← wd.hwFirst]
    exact List.getElem_mem wd.htFirst
  have hi_lt : i < wd.q := by
    by_contra h
    have heq : wd.q = i := by omega
    apply hnot
    rw [← heq, ← wd.hwLast]
    exact List.getElem_mem wd.htLast
  let hit : Finset ℕ := (Finset.range w.length).filter
    (fun t => if ht : t < w.length then w[t] ∈ dg.V₀ else False)
  let hitBefore : Finset ℕ := hit.filter
    (fun t => if ht : t < w.length then ∃ a ≤ dg.L, a < i ∧ w[t] = dg.x a else False)
  have hbef_ne : hitBefore.Nonempty := by
    refine ⟨wd.tFirst, ?_⟩
    simp only [hitBefore, hit, Finset.mem_filter, Finset.mem_range, dif_pos wd.htFirst]
    exact ⟨⟨wd.htFirst, by rw [wd.hwFirst]; exact dg.x_mem_V₀ wd.hp⟩, wd.p, wd.hp, hp_lt, wd.hwFirst⟩
  let ta := hitBefore.max' hbef_ne
  have hta_mem : ta ∈ hitBefore := Finset.max'_mem hitBefore hbef_ne
  have hta_lt : ta < w.length :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hta_mem).1).1
  have hta_spec : ∃ a ≤ dg.L, a < i ∧ w[ta] = dg.x a := by
    have := (Finset.mem_filter.mp hta_mem).2
    simpa [dif_pos hta_lt] using this
  rcases hta_spec with ⟨a, ha, ha_lt, hwa⟩
  let hitAfter : Finset ℕ := hit.filter (fun t => ta < t)
  have hta_lt_last : ta < wd.tLast := by
    by_contra hge
    have hle : wd.tLast ≤ ta := by omega
    let seg := (w.drop wd.tLast).take (ta - wd.tLast + 1)
    have hseg : IsWalk G R seg := hw.slice (a := wd.tLast) (len := ta - wd.tLast + 1)
      (by omega) (by omega)
    have hlen : seg.length = ta - wd.tLast + 1 := by
      simp only [seg, List.length_take, List.length_drop]; omega
    have h1 : seg.head hseg.1 = dg.x wd.q := by
      rw [List.head_eq_getElem_zero]
      simp only [seg, List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact wd.hwLast
    have h2 : seg.getLast hseg.1 = dg.x a := by
      rw [List.getLast_eq_getElem]
      simp only [seg, hlen, List.getElem_take, List.getElem_drop]
      have hidx : wd.tLast + (ta - wd.tLast) = ta := by omega
      simpa [hidx] using hwa
    have hqa := dg.idx_le_of_walk wd.hq ha hseg h1 h2
    omega
  have haft_ne : hitAfter.Nonempty := by
    refine ⟨wd.tLast, ?_⟩
    simp only [hitAfter, hit, Finset.mem_filter, Finset.mem_range, dif_pos wd.htLast]
    exact ⟨⟨wd.htLast, by rw [wd.hwLast]; exact dg.x_mem_V₀ wd.hq⟩, hta_lt_last⟩
  let tb := hitAfter.min' haft_ne
  have htb_mem : tb ∈ hitAfter := Finset.min'_mem hitAfter haft_ne
  have htb_hit : tb ∈ hit := (Finset.mem_filter.mp htb_mem).1
  have hta_lt_tb : ta < tb := (Finset.mem_filter.mp htb_mem).2
  have htb_lt : tb < w.length := Finset.mem_range.mp (Finset.mem_filter.mp htb_hit).1
  have htb_V₀ : w[tb] ∈ dg.V₀ := by
    have := (Finset.mem_filter.mp htb_hit).2
    simpa [dif_pos htb_lt] using this
  rcases dg.mem_V₀_iff.mp htb_V₀ with ⟨b, hb, hxb⟩
  have hb_ge_i : i ≤ b := by
    by_contra hlt
    have hmem : tb ∈ hitBefore := by
      simp only [hitBefore, Finset.mem_filter, dif_pos htb_lt]
      exact ⟨htb_hit, b, hb, by omega, hxb.symm⟩
    have := Finset.le_max' hitBefore tb hmem
    omega
  have hb_ne_i : b ≠ i := by
    intro heq
    apply hnot
    rw [← heq, hxb]
    exact List.getElem_mem htb_lt
  have hi_lt_b : i < b := by omega
  have hgap : ta + 1 < tb := by
    by_contra hle
    have heq : ta + 1 = tb := by omega
    have hadj : G.Adj (dg.x a) (dg.x b) := by
      rw [← hwa, hxb]
      simpa [heq] using hw.2.2 ta (by omega)
    have hpair : IsWalk G R [dg.x a, dg.x b] :=
      IsWalk.pair (dg.x_mem_R ha) (dg.x_mem_R hb) hadj
    have hdist_le : distIn G R (dg.x a) (dg.x b) ≤ 1 := by
      have := distIn_le_of_walk hpair rfl rfl
      simpa using this
    have hdist_eq := (dg.reach_x (by omega : a ≤ b) hb).2
    omega
  let q := (w.drop (ta + 1)).take (tb - (ta + 1))
  have hq_len : q.length = tb - (ta + 1) := by
    simp only [q, List.length_take, List.length_drop]; omega
  have hq_walk_R : IsWalk G R q := hw.slice (a := ta + 1) (len := tb - (ta + 1))
    (by omega) (by omega)
  have hq_walk_E : IsWalk G dg.E q := by
    refine ⟨hq_walk_R.1, ?_, hq_walk_R.2.2⟩
    intro v hv
    rcases List.getElem_of_mem hv with ⟨r, hr, rfl⟩
    rw [hq_len] at hr
    simp only [q, List.getElem_take, List.getElem_drop]
    have hidx_lt : ta + 1 + r < w.length := by omega
    refine Finset.mem_sdiff.mpr ⟨hw.2.1 _ (List.getElem_mem hidx_lt), ?_⟩
    intro hV₀
    have hmem : ta + 1 + r ∈ hitAfter := by
      simp only [hitAfter, hit, Finset.mem_filter, Finset.mem_range, dif_pos hidx_lt]
      exact ⟨⟨hidx_lt, hV₀⟩, by omega⟩
    have := Finset.min'_le hitAfter (ta + 1 + r) hmem
    omega
  have hstart : G.Adj (dg.x a) (q.head hq_walk_E.1) := by
    rw [← hwa, List.head_eq_getElem_zero]
    simp only [q, List.getElem_take, List.getElem_drop, Nat.add_zero]
    exact hw.2.2 ta (by omega)
  have hend : G.Adj (q.getLast hq_walk_E.1) (dg.x b) := by
    rw [hxb, List.getLast_eq_getElem]
    simp only [q, hq_len, List.getElem_take, List.getElem_drop]
    have hstep : ta + 1 + (tb - (ta + 1) - 1) + 1 = tb := by omega
    simpa [hstep] using hw.2.2 (ta + 1 + (tb - (ta + 1) - 1)) (by omega)
  refine ⟨⟨a, b, ha, hb, q, hq_walk_E, hstart, hend⟩, ?_⟩
  exact Finset.mem_Ioo.mpr ⟨ha_lt, hi_lt_b⟩

private lemma DAGGeo.bypass_disjoint_pre {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} (dg : DAGGeo G R M) {Q : Bypass dg} {i : ℕ} (_hi : i ≤ dg.L)
    (hiQ : i ∈ Q.arc)
    (hnotB1 : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
      ¬ ∀ j ≤ dg.L, dg.x j ∈ w → i < j)
    (hnotB2 : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
      ¬ ∀ j ≤ dg.L, dg.x j ∈ w → j < i)
    {w : List (Fin n)} (hw : IsWalk G R w)
    (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1))
    (wd : WalkDecomp dg w hw) :
    Disjoint Q.w.toFinset wd.pre := by
  rw [Finset.disjoint_left]
  intro y hyQ hyPre
  rcases Finset.mem_Ioo.mp hiQ with ⟨hQa_lt, hi_lt_Qb⟩
  have hp_le_i : wd.p ≤ i := by
    by_contra hlt
    apply hnotB1 w hw hlong
    intro j hj hxj
    rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
    have := (wd.hbounds t ht j hj hEq).1
    omega
  have hi_le_q : i ≤ wd.q := by
    by_contra hlt
    apply hnotB2 w hw hlong
    intro j hj hxj
    rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
    have := (wd.hbounds t ht j hj hEq).2
    omega
  rcases List.getElem_of_mem (List.mem_toFinset.mp hyQ) with ⟨j, hj, hQj⟩
  rcases wd.mem_pre_iff.mp hyPre with ⟨t, ht, hwt⟩
  have ht_len : t < w.length := by have := wd.htFirst; omega
  have hQa_lt_p : Q.a < wd.p := by
    have hw_a_y : IsWalk G R ([dg.x Q.a] ++ Q.w.take (j + 1)) := by
      have h1 : IsWalk G R [dg.x Q.a] := IsWalk.singleton (dg.x_mem_R Q.ha)
      have h2 : IsWalk G R (Q.w.take (j + 1)) :=
        (Q.hw.mono dg.E_sub_R).take_prefix (by omega) (by omega)
      apply h1.append_of_adj h2
      rw [List.head_eq_getElem_zero]
      simp only [List.getLast_singleton, List.getElem_take]
      rw [← List.head_eq_getElem_zero Q.hw.1]
      exact Q.hstart
    have hw_y_p : IsWalk G R ((w.drop t).take (wd.tFirst - t + 1)) :=
      hw.slice (a := t) (len := wd.tFirst - t + 1) (by omega) (by have := wd.htFirst; omega)
    have hlen1 : ([dg.x Q.a] ++ Q.w.take (j + 1)).length = j + 2 := by
      simp [List.length_take_of_le (show j + 1 ≤ Q.w.length by omega)]
    have hlen2 : ((w.drop t).take (wd.tFirst - t + 1)).length = wd.tFirst - t + 1 := by
      simp only [List.length_take, List.length_drop]; have := wd.htFirst; omega
    have heq_y : ([dg.x Q.a] ++ Q.w.take (j + 1))[j + 1]'(by omega) =
        ((w.drop t).take (wd.tFirst - t + 1))[0]'(by omega) := by
      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_take,
        List.getElem_drop, Nat.add_zero]
      exact hQj.trans hwt.symm
    let wap := ([dg.x Q.a] ++ Q.w.take (j + 1)).take (j + 1) ++
      ((w.drop t).take (wd.tFirst - t + 1)).drop 0
    have hwap : IsWalk G R wap := hw_a_y.splice hw_y_p (by omega) (by omega) heq_y
    have hwap_len : 2 ≤ wap.length := by
      simp only [wap, List.length_append, List.length_take, List.length_drop, hlen1, hlen2]
      omega
    have hwap_head : wap.head hwap.1 = dg.x Q.a := by
      rw [hw_a_y.splice_head hw_y_p (by omega) (by omega) heq_y]; simp
    have hwap_last : wap.getLast hwap.1 = dg.x wd.p := by
      rw [hw_a_y.splice_getLast hw_y_p (by omega) (by omega) heq_y, List.getLast_eq_getElem]
      simp only [hlen2, List.getElem_take, List.getElem_drop]
      have hidx : t + (wd.tFirst - t) = wd.tFirst := by omega
      simpa [hidx] using wd.hwFirst
    exact dg.idx_lt_of_walk Q.ha wd.hp hwap hwap_len hwap_head hwap_last
  have hQb_le_q : Q.b ≤ wd.q := by
    by_contra hgt
    have h1 := Q.b_sub_a_le_E
    have h2 := wd.long_ineq hlong
    have h3 := card_sum_le_of_disjoint2 wd.pre_sub wd.suf_sub wd.disjoint_pre_suf
    have h4 := dg.two_card_E_le
    omega
  let w1 := w.take t ++ Q.w.drop j
  have heq1 : w[t] = Q.w[j] := hwt.trans hQj.symm
  have hw1 : IsWalk G R w1 := hw.splice (Q.hw.mono dg.E_sub_R) ht_len hj heq1
  have hw1_head : w1.head hw1.1 = w.head hw.1 :=
    hw.splice_head (Q.hw.mono dg.E_sub_R) ht_len hj heq1
  have hw1_last : w1.getLast hw1.1 = Q.w.getLast Q.hw.1 :=
    hw.splice_getLast (Q.hw.mono dg.E_sub_R) ht_len hj heq1
  rcases dg.geo_seg hQb_le_q wd.hq with ⟨hseg, hseg_len, hseg_head, hseg_last, hseg_mem⟩
  set seg := (dg.w₀.drop Q.b).take (wd.q - Q.b + 1)
  have hseg_idx : wd.q - Q.b < seg.length := by omega
  have heq2 : seg[wd.q - Q.b] = w[wd.tLast]'wd.htLast := by
    have h1 : seg[wd.q - Q.b] = seg.getLast hseg.1 := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [h1, hseg_last, wd.hwLast]
  let w2 := seg.take (wd.q - Q.b) ++ w.drop wd.tLast
  have hw2 : IsWalk G R w2 := hseg.splice hw hseg_idx wd.htLast heq2
  have hw2_head : w2.head hw2.1 = dg.x Q.b := by
    rw [hseg.splice_head hw hseg_idx wd.htLast heq2, hseg_head]
  have hw2_last : w2.getLast hw2.1 = w.getLast hw.1 :=
    hseg.splice_getLast hw hseg_idx wd.htLast heq2
  let w' := w1 ++ w2
  have hw' : IsWalk G R w' := hw1.append_of_adj hw2 (by rw [hw1_last, hw2_head]; exact Q.hend)
  have hw'_head : w'.head hw'.1 = w.head hw.1 := by
    rw [List.head_append_of_ne_nil hw1.1, hw1_head]
  have hw'_last : w'.getLast hw'.1 = w.getLast hw.1 := by
    rw [List.getLast_append_of_ne_nil _ hw2.1, hw2_last]
  have hlong' : IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) := by
    rwa [hw'_head, hw'_last]
  apply hnotB1 w' hw' hlong'
  intro r hr hxr
  rcases List.mem_append.mp hxr with hm1 | hm2
  · exfalso
    have hE : dg.x r ∈ dg.E := by
      rcases List.mem_append.mp hm1 with hpre | hQ
      · rcases List.getElem_of_mem hpre with ⟨s, hs, hEq⟩
        have hs' : s < t := by rw [List.length_take_of_le (le_of_lt ht_len)] at hs; exact hs
        simp only [List.getElem_take] at hEq
        rw [← hEq]
        exact wd.hpre_E s (by omega)
      · exact Q.hw.2.1 _ (List.mem_of_mem_drop hQ)
    exact dg.not_mem_V₀_of_mem_E hE (dg.x_mem_V₀ hr)
  · rcases List.mem_append.mp hm2 with hsegm | hsufm
    · rcases hseg_mem _ (List.mem_of_mem_take hsegm) with ⟨r', hr'1, hr'2, hEq⟩
      have heq_r : r = r' := dg.x_inj hr (by have := wd.hq; omega) hEq
      omega
    · rcases List.getElem_of_mem hsufm with ⟨s, hs, hEq⟩
      simp only [List.length_drop] at hs
      simp only [List.getElem_drop] at hEq
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Nat.add_zero] at hEq
        have heq_r : r = wd.q := dg.x_inj hr wd.hq (hEq.symm.trans wd.hwLast)
        omega
      · exfalso
        have hE : dg.x r ∈ dg.E := by
          rw [← hEq]
          exact wd.hsuf_E (wd.tLast + s) (by omega) (by omega)
        exact dg.not_mem_V₀_of_mem_E hE (dg.x_mem_V₀ hr)

private lemma DAGGeo.bypass_disjoint_suf {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)}
    {M : ℕ} (dg : DAGGeo G R M) {Q : Bypass dg} {i : ℕ} (hi : i ≤ dg.L)
    (hiQ : i ∈ Q.arc)
    (hnotB1 : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
      ¬ ∀ j ≤ dg.L, dg.x j ∈ w → i < j)
    (hnotB2 : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
      ¬ ∀ j ≤ dg.L, dg.x j ∈ w → j < i)
    {w : List (Fin n)} (hw : IsWalk G R w)
    (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1))
    (wd : WalkDecomp dg w hw) :
    Disjoint Q.w.toFinset wd.suf := by
  rw [Finset.disjoint_left]
  intro y hyQ hySuf
  rcases Finset.mem_Ioo.mp hiQ with ⟨hQa_lt, hi_lt_Qb⟩
  have hp_le_i : wd.p ≤ i := by
    by_contra hlt
    apply hnotB1 w hw hlong
    intro j hj hxj
    rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
    have := (wd.hbounds t ht j hj hEq).1
    omega
  have hi_le_q : i ≤ wd.q := by
    by_contra hlt
    apply hnotB2 w hw hlong
    intro j hj hxj
    rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
    have := (wd.hbounds t ht j hj hEq).2
    omega
  rcases List.getElem_of_mem (List.mem_toFinset.mp hyQ) with ⟨j, hj, hQj⟩
  rcases wd.mem_suf_iff.mp hySuf with ⟨t, ht_len, hgt_last, hwt⟩
  have hq_lt_Qb : wd.q < Q.b := by
    have hw_q_y : IsWalk G R ((w.drop wd.tLast).take (t - wd.tLast + 1)) :=
      hw.slice (a := wd.tLast) (len := t - wd.tLast + 1) (by omega) (by omega)
    have hw_y_b : IsWalk G R (Q.w.drop j ++ [dg.x Q.b]) := by
      have h1 : IsWalk G R (Q.w.drop j) := (Q.hw.mono dg.E_sub_R).drop_suffix hj
      have h2 : IsWalk G R [dg.x Q.b] := IsWalk.singleton (dg.x_mem_R Q.hb)
      apply h1.append_of_adj h2
      have hlast : (Q.w.drop j).getLast h1.1 = Q.w.getLast Q.hw.1 := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.length_drop, List.getElem_drop]
        congr 1; omega
      rw [hlast]; simpa using Q.hend
    have hlen1 : ((w.drop wd.tLast).take (t - wd.tLast + 1)).length = t - wd.tLast + 1 := by
      simp only [List.length_take, List.length_drop]; omega
    have hlen2 : (Q.w.drop j ++ [dg.x Q.b]).length = Q.w.length - j + 1 := by
      simp only [List.length_append, List.length_drop, List.length_singleton]
    have heq_y : ((w.drop wd.tLast).take (t - wd.tLast + 1))[t - wd.tLast]'(by omega) =
        (Q.w.drop j ++ [dg.x Q.b])[0]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
      have hidx : wd.tLast + (t - wd.tLast) = t := by omega
      have hdrop_pos : 0 < (Q.w.drop j).length := by simp; omega
      rw [List.getElem_append_left hdrop_pos]
      simp only [List.getElem_drop, Nat.add_zero]
      simpa [hidx] using hwt.trans hQj.symm
    let wqb := ((w.drop wd.tLast).take (t - wd.tLast + 1)).take (t - wd.tLast) ++
      (Q.w.drop j ++ [dg.x Q.b]).drop 0
    have hwqb : IsWalk G R wqb := hw_q_y.splice hw_y_b (by omega) (by omega) heq_y
    have hwqb_len : 2 ≤ wqb.length := by
      simp only [wqb, List.length_append, List.length_take, List.length_drop, hlen1, hlen2]
      omega
    have hwqb_head : wqb.head hwqb.1 = dg.x wd.q := by
      rw [hw_q_y.splice_head hw_y_b (by omega) (by omega) heq_y, List.head_eq_getElem_zero]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact wd.hwLast
    have hwqb_last : wqb.getLast hwqb.1 = dg.x Q.b := by
      rw [hw_q_y.splice_getLast hw_y_b (by omega) (by omega) heq_y]
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      simp
    exact dg.idx_lt_of_walk wd.hq Q.hb hwqb hwqb_len hwqb_head hwqb_last
  have hp_le_Qa : wd.p ≤ Q.a := by
    by_contra hlt
    have h1 := Q.b_sub_a_le_E
    have h2 := wd.long_ineq hlong
    have h3 := card_sum_le_of_disjoint2 wd.pre_sub wd.suf_sub wd.disjoint_pre_suf
    have h4 := dg.two_card_E_le
    omega
  rcases dg.geo_seg hp_le_Qa Q.ha with ⟨hseg, hseg_len, hseg_head, hseg_last, hseg_mem⟩
  set seg := (dg.w₀.drop wd.p).take (Q.a - wd.p + 1)
  have heq1 : w[wd.tFirst]'wd.htFirst = seg[0]'(by omega) := by
    rw [wd.hwFirst, ← List.head_eq_getElem_zero hseg.1, hseg_head]
  let w1 := w.take wd.tFirst ++ seg.drop 0
  have hw1 : IsWalk G R w1 := hw.splice hseg wd.htFirst (by omega) heq1
  have hw1_head : w1.head hw1.1 = w.head hw.1 :=
    hw.splice_head hseg wd.htFirst (by omega) heq1
  have hw1_last : w1.getLast hw1.1 = dg.x Q.a := by
    rw [hw.splice_getLast hseg wd.htFirst (by omega) heq1, hseg_last]
  have heq2 : Q.w[j] = w[t] := hQj.trans hwt.symm
  let w2 := Q.w.take j ++ w.drop t
  have hw2 : IsWalk G R w2 := (Q.hw.mono dg.E_sub_R).splice hw hj ht_len heq2
  have hw2_head : w2.head hw2.1 = Q.w.head Q.hw.1 :=
    (Q.hw.mono dg.E_sub_R).splice_head hw hj ht_len heq2
  have hw2_last : w2.getLast hw2.1 = w.getLast hw.1 :=
    (Q.hw.mono dg.E_sub_R).splice_getLast hw hj ht_len heq2
  let w' := w1 ++ w2
  have hw' : IsWalk G R w' := hw1.append_of_adj hw2 (by rw [hw1_last, hw2_head]; exact Q.hstart)
  have hw'_head : w'.head hw'.1 = w.head hw.1 := by
    rw [List.head_append_of_ne_nil hw1.1, hw1_head]
  have hw'_last : w'.getLast hw'.1 = w.getLast hw.1 := by
    rw [List.getLast_append_of_ne_nil _ hw2.1, hw2_last]
  have hlong' : IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) := by
    rwa [hw'_head, hw'_last]
  apply hnotB2 w' hw' hlong'
  intro r hr hxr
  rcases List.mem_append.mp hxr with hm1 | hm2
  · rcases List.mem_append.mp hm1 with hprem | hsegm
    · exfalso
      rcases List.getElem_of_mem hprem with ⟨s, hs, hEq⟩
      have hs' : s < wd.tFirst := by
        rw [List.length_take_of_le (le_of_lt wd.htFirst)] at hs; exact hs
      simp only [List.getElem_take] at hEq
      exact dg.not_mem_V₀_of_mem_E (by rw [← hEq]; exact wd.hpre_E s hs') (dg.x_mem_V₀ hr)
    · rcases hseg_mem _ (List.mem_of_mem_drop hsegm) with ⟨r', hr'1, hr'2, hEq⟩
      have heq_r : r = r' := dg.x_inj hr (by have := Q.ha; omega) hEq
      omega
  · exfalso
    have hE : dg.x r ∈ dg.E := by
      rcases List.mem_append.mp hm2 with hQm | hsufm
      · exact Q.hw.2.1 _ (List.mem_of_mem_take hQm)
      · rcases List.getElem_of_mem hsufm with ⟨s, hs, hEq⟩
        simp only [List.length_drop] at hs
        simp only [List.getElem_drop] at hEq
        rw [← hEq]
        exact wd.hsuf_E (t + s) (by omega) (by omega)
    exact dg.not_mem_V₀_of_mem_E hE (dg.x_mem_V₀ hr)

private lemma dag_geodesic_hitting {n : ℕ} {G : Digraph (Fin n)} {R : Finset (Fin n)} {M : ℕ}
    (hR : AcyclicOff G (Rᶜ : Set (Fin n))) (hM : 1 ≤ M) (hs : 2 * R.card < 3 * (M + 1))
    (hex : ∃ u v, IsLong G R M u v) :
    ∃ r ∈ R, ∀ u v, IsLong G R M u v →
      ∀ w (hw : IsWalk G R w), w.head hw.1 = u → w.getLast hw.1 = v → r ∈ w := by
  classical
  rcases hex with ⟨u₀, v₀, hlong₀⟩
  rcases hlong₀.1.exists_shortest with ⟨w₀, hw₀, hu₀, hv₀, hshort₀⟩
  let dg : DAGGeo G R M := ⟨hR, hM, hs, w₀, hw₀, by rw [hu₀, hv₀]; exact hshort₀,
    by rw [hshort₀]; exact hlong₀.2⟩
  let B : Finset ℕ := (Finset.range (dg.L + 1)).filter
    (fun i => ∃ w, ∃ hw : IsWalk G R w, IsLong G R M (w.head hw.1) (w.getLast hw.1) ∧ dg.x i ∉ w)
  let B₁ : Finset ℕ := (Finset.range (dg.L + 1)).filter
    (fun i => ∃ w, ∃ hw : IsWalk G R w, IsLong G R M (w.head hw.1) (w.getLast hw.1) ∧
      ∀ j ≤ dg.L, dg.x j ∈ w → i < j)
  let B₂ : Finset ℕ := (Finset.range (dg.L + 1)).filter
    (fun i => ∃ w, ∃ hw : IsWalk G R w, IsLong G R M (w.head hw.1) (w.getLast hw.1) ∧
      ∀ j ≤ dg.L, dg.x j ∈ w → j < i)
  let B₃ : Finset ℕ := B \ (B₁ ∪ B₂)
  have hB₁_sub : B₁ ⊆ B := by
    intro i hi
    simp only [B₁, B, Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with ⟨hiL, w, hw, hlong, hall⟩
    exact ⟨hiL, w, hw, hlong, fun hmem => lt_irrefl i (hall i (by omega) hmem)⟩
  have hB₂_sub : B₂ ⊆ B := by
    intro i hi
    simp only [B₂, B, Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with ⟨hiL, w, hw, hlong, hall⟩
    exact ⟨hiL, w, hw, hlong, fun hmem => lt_irrefl i (hall i (by omega) hmem)⟩
  have hB_eq : B ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro i hi
    by_cases h12 : i ∈ B₁ ∪ B₂
    · exact Finset.mem_union_left _ h12
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h12⟩)
  -- Step 1: Minimum bypass cover of B₃
  have hex_byp : ∀ i ∈ B₃, ∃ Q : Bypass dg, i ∈ Q.arc := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiB, hi12⟩
    rw [Finset.mem_union, not_or] at hi12
    simp only [B, Finset.mem_filter, Finset.mem_range] at hiB
    rcases hiB with ⟨hiL, w, hw, hlong, hnot⟩
    rcases dg.decompose_long_walk hw hlong with ⟨wd⟩
    have hp_le : wd.p ≤ i := by
      by_contra hlt
      apply hi12.1
      simp only [B₁, Finset.mem_filter, Finset.mem_range]
      refine ⟨hiL, w, hw, hlong, ?_⟩
      intro j hj hxj
      rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
      have := (wd.hbounds t ht j hj hEq).1
      omega
    have hi_le : i ≤ wd.q := by
      by_contra hlt
      apply hi12.2
      simp only [B₂, Finset.mem_filter, Finset.mem_range]
      refine ⟨hiL, w, hw, hlong, ?_⟩
      intro j hj hxj
      rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
      have := (wd.hbounds t ht j hj hEq).2
      omega
    exact dg.exists_bypass_of_avoiding hw wd (by omega) hp_le hi_le hnot
  have hex_cov : ∃ m, ∃ 𝒬 : Finset (Bypass dg), 𝒬.card = m ∧ B₃ ⊆ 𝒬.biUnion Bypass.arc := by
    by_cases hne : B₃.Nonempty
    · rcases hne with ⟨i₀, hi₀⟩
      let f : ℕ → Bypass dg := fun i =>
        if hi : i ∈ B₃ then Classical.choose (hex_byp i hi)
        else Classical.choose (hex_byp i₀ hi₀)
      let 𝒬₀ := B₃.image f
      refine ⟨𝒬₀.card, 𝒬₀, rfl, ?_⟩
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨f i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
      simp only [f, dif_pos hi]
      exact Classical.choose_spec (hex_byp i hi)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, ∅, rfl, by simp [hne]⟩
  rcases Nat.find_spec hex_cov with ⟨𝒬, h𝒬card, h𝒬cov⟩
  have h𝒬min : ∀ 𝒬' : Finset (Bypass dg), B₃ ⊆ 𝒬'.biUnion Bypass.arc → 𝒬.card ≤ 𝒬'.card := by
    intro 𝒬' hcov'
    rw [h𝒬card]
    exact Nat.find_min' hex_cov ⟨𝒬', rfl, hcov'⟩
  have h𝒬_useful : ∀ Q ∈ 𝒬, ∃ i ∈ B₃, i ∈ Q.arc := by
    intro Q hQ
    by_contra hnone
    push Not at hnone
    have hcov' : B₃ ⊆ (𝒬.erase Q).biUnion Bypass.arc := by
      intro i hi
      rcases Finset.mem_biUnion.mp (h𝒬cov hi) with ⟨Q', hQ', hiQ'⟩
      have hne : Q' ≠ Q := by rintro rfl; exact hnone i hi hiQ'
      exact Finset.mem_biUnion.mpr ⟨Q', Finset.mem_erase.mpr ⟨hne, hQ'⟩, hiQ'⟩
    have hle := h𝒬min (𝒬.erase Q) hcov'
    have hlt := Finset.card_erase_lt_of_mem hQ
    omega
  have h𝒬_disj : Set.PairwiseDisjoint (𝒬 : Set (Bypass dg)) (fun Q => Q.w.toFinset) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint Q₁.w.toFinset Q₂.w.toFinset
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hnot_sub : ∀ P₁ ∈ 𝒬, ∀ P₂ ∈ 𝒬, P₁ ≠ P₂ → ¬ (P₁.arc ⊆ P₂.arc) := by
      intro P₁ hP₁ P₂ hP₂ hPne hsub
      have hcov' : B₃ ⊆ (𝒬.erase P₁).biUnion Bypass.arc := by
        intro i hi
        rcases Finset.mem_biUnion.mp (h𝒬cov hi) with ⟨P, hP, hiP⟩
        by_cases hPP₁ : P = P₁
        · subst hPP₁
          exact Finset.mem_biUnion.mpr ⟨P₂, Finset.mem_erase.mpr ⟨hPne.symm, hP₂⟩, hsub hiP⟩
        · exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_erase.mpr ⟨hPP₁, hP⟩, hiP⟩
      have hle := h𝒬min (𝒬.erase P₁) hcov'
      have hlt := Finset.card_erase_lt_of_mem hP₁
      omega
    have hmerge : ∀ (P₁ P₂ : Bypass dg), P₁ ∈ 𝒬 → P₂ ∈ 𝒬 → P₁ ≠ P₂ →
        y ∈ P₁.w → y ∈ P₂.w → P₁.a < P₂.a → P₁.b < P₂.b → False := by
      intro P₁ P₂ hP₁ hP₂ hPne hyP₁ hyP₂ ha_lt hb_lt
      rcases List.getElem_of_mem hyP₁ with ⟨i₁, hi₁, hEq₁⟩
      rcases List.getElem_of_mem hyP₂ with ⟨i₂, hi₂, hEq₂⟩
      have heq12 : P₁.w[i₁] = P₂.w[i₂] := hEq₁.trans hEq₂.symm
      let w' := P₁.w.take i₁ ++ P₂.w.drop i₂
      have hw' : IsWalk G dg.E w' := P₁.hw.splice P₂.hw hi₁ hi₂ heq12
      have hstart' : G.Adj (dg.x P₁.a) (w'.head hw'.1) := by
        rw [P₁.hw.splice_head P₂.hw hi₁ hi₂ heq12]; exact P₁.hstart
      have hend' : G.Adj (w'.getLast hw'.1) (dg.x P₂.b) := by
        rw [P₁.hw.splice_getLast P₂.hw hi₁ hi₂ heq12]; exact P₂.hend
      let P' : Bypass dg := ⟨P₁.a, P₂.b, P₁.ha, P₂.hb, w', hw', hstart', hend'⟩
      have hsub₁ : P₁.arc ⊆ P'.arc := by
        intro u hu
        rcases Finset.mem_Ioo.mp hu with ⟨h1, h2⟩
        exact Finset.mem_Ioo.mpr ⟨h1, lt_trans h2 hb_lt⟩
      have hsub₂ : P₂.arc ⊆ P'.arc := by
        intro u hu
        rcases Finset.mem_Ioo.mp hu with ⟨h1, h2⟩
        exact Finset.mem_Ioo.mpr ⟨lt_trans ha_lt h1, h2⟩
      let 𝒬' := insert P' ((𝒬.erase P₁).erase P₂)
      have hcov' : B₃ ⊆ 𝒬'.biUnion Bypass.arc := by
        intro u hu
        rcases Finset.mem_biUnion.mp (h𝒬cov hu) with ⟨P, hP, huP⟩
        by_cases h1 : P = P₁
        · subst h1; exact Finset.mem_biUnion.mpr ⟨P', Finset.mem_insert_self _ _, hsub₁ huP⟩
        · by_cases h2 : P = P₂
          · subst h2; exact Finset.mem_biUnion.mpr ⟨P', Finset.mem_insert_self _ _, hsub₂ huP⟩
          · exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hP⟩⟩), huP⟩
      have hle := h𝒬min 𝒬' hcov'
      have hP₂_er : P₂ ∈ 𝒬.erase P₁ := Finset.mem_erase.mpr ⟨hPne.symm, hP₂⟩
      have hc1 : ((𝒬.erase P₁).erase P₂).card + 1 = (𝒬.erase P₁).card :=
        Finset.card_erase_add_one hP₂_er
      have hc2 : (𝒬.erase P₁).card + 1 = 𝒬.card := Finset.card_erase_add_one hP₁
      have hc3 : 𝒬'.card ≤ ((𝒬.erase P₁).erase P₂).card + 1 := Finset.card_insert_le _ _
      omega
    have h12 : ¬ (Q₁.a ≤ Q₂.a ∧ Q₂.b ≤ Q₁.b) := by
      rintro ⟨ha, hb⟩
      apply hnot_sub Q₂ hQ₂ Q₁ hQ₁ hne.symm
      intro u hu
      rcases Finset.mem_Ioo.mp hu with ⟨h1, h2⟩
      exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb⟩
    have h21 : ¬ (Q₂.a ≤ Q₁.a ∧ Q₁.b ≤ Q₂.b) := by
      rintro ⟨ha, hb⟩
      apply hnot_sub Q₁ hQ₁ Q₂ hQ₂ hne
      intro u hu
      rcases Finset.mem_Ioo.mp hu with ⟨h1, h2⟩
      exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb⟩
    have hy₁' := List.mem_toFinset.mp hy₁
    have hy₂' := List.mem_toFinset.mp hy₂
    by_cases hlt : Q₁.a < Q₂.a
    · exact hmerge Q₁ Q₂ hQ₁ hQ₂ hne hy₁' hy₂' hlt (by omega)
    · by_cases hgt : Q₂.a < Q₁.a
      · exact hmerge Q₂ Q₁ hQ₂ hQ₁ hne.symm hy₂' hy₁' hgt (by omega)
      · omega
  let E_byp : Finset (Fin n) := 𝒬.biUnion (fun Q => Q.w.toFinset)
  have hE_byp_sub : E_byp ⊆ dg.E := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨Q, _, hQv⟩
    exact Q.hw.2.1 v (List.mem_toFinset.mp hQv)
  have hB₃_le : B₃.card ≤ E_byp.card := by
    have h1 : B₃.card ≤ (𝒬.biUnion Bypass.arc).card := Finset.card_le_card h𝒬cov
    have h2 : (𝒬.biUnion Bypass.arc).card ≤ ∑ Q ∈ 𝒬, Q.arc.card := Finset.card_biUnion_le
    have h3 : ∑ Q ∈ 𝒬, Q.arc.card ≤ ∑ Q ∈ 𝒬, Q.w.toFinset.card :=
      Finset.sum_le_sum (fun Q _ => Q.card_arc_le_toFinset)
    have h4 : ∑ Q ∈ 𝒬, Q.w.toFinset.card = E_byp.card := (Finset.card_biUnion h𝒬_disj).symm
    omega
  -- Fact 3: E_byp is disjoint from wd.pre and wd.suf for ANY long-pair walk w
  have hE_byp_disj_pre : ∀ {w} (hw : IsWalk G R w)
      (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1)) (wd : WalkDecomp dg w hw),
      Disjoint E_byp wd.pre := by
    intro w hw hlong wd
    rw [Finset.disjoint_left]
    intro y hyByp hyPre
    rcases Finset.mem_biUnion.mp hyByp with ⟨Q, hQ, hyQ⟩
    rcases h𝒬_useful Q hQ with ⟨i, hiB₃, hiQ⟩
    rcases Finset.mem_sdiff.mp hiB₃ with ⟨hiB, hi12⟩
    rw [Finset.mem_union, not_or] at hi12
    have hiL : i < dg.L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hiB).1
    have hnot1 : ∀ w' (hw' : IsWalk G R w'), IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) →
        ¬ ∀ j ≤ dg.L, dg.x j ∈ w' → i < j := by
      intro w' hw' hlong' hall
      apply hi12.1
      simp only [B₁, Finset.mem_filter, Finset.mem_range]
      exact ⟨hiL, w', hw', hlong', hall⟩
    have hnot2 : ∀ w' (hw' : IsWalk G R w'), IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) →
        ¬ ∀ j ≤ dg.L, dg.x j ∈ w' → j < i := by
      intro w' hw' hlong' hall
      apply hi12.2
      simp only [B₂, Finset.mem_filter, Finset.mem_range]
      exact ⟨hiL, w', hw', hlong', hall⟩
    exact (Finset.disjoint_left.mp (dg.bypass_disjoint_pre (by omega) hiQ hnot1 hnot2 hw hlong wd))
      hyQ hyPre
  have hE_byp_disj_suf : ∀ {w} (hw : IsWalk G R w)
      (hlong : IsLong G R M (w.head hw.1) (w.getLast hw.1)) (wd : WalkDecomp dg w hw),
      Disjoint E_byp wd.suf := by
    intro w hw hlong wd
    rw [Finset.disjoint_left]
    intro y hyByp hySuf
    rcases Finset.mem_biUnion.mp hyByp with ⟨Q, hQ, hyQ⟩
    rcases h𝒬_useful Q hQ with ⟨i, hiB₃, hiQ⟩
    rcases Finset.mem_sdiff.mp hiB₃ with ⟨hiB, hi12⟩
    rw [Finset.mem_union, not_or] at hi12
    have hiL : i < dg.L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hiB).1
    have hnot1 : ∀ w' (hw' : IsWalk G R w'), IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) →
        ¬ ∀ j ≤ dg.L, dg.x j ∈ w' → i < j := by
      intro w' hw' hlong' hall
      apply hi12.1
      simp only [B₁, Finset.mem_filter, Finset.mem_range]
      exact ⟨hiL, w', hw', hlong', hall⟩
    have hnot2 : ∀ w' (hw' : IsWalk G R w'), IsLong G R M (w'.head hw'.1) (w'.getLast hw'.1) →
        ¬ ∀ j ≤ dg.L, dg.x j ∈ w' → j < i := by
      intro w' hw' hlong' hall
      apply hi12.2
      simp only [B₂, Finset.mem_filter, Finset.mem_range]
      exact ⟨hiL, w', hw', hlong', hall⟩
    exact (Finset.disjoint_left.mp (dg.bypass_disjoint_suf (by omega) hiQ hnot1 hnot2 hw hlong wd))
      hyQ hySuf
  -- Step 2: Analyze B₁ and B₂ and prove B.card ≤ 2 * (dg.L - M) + dg.E.card
  have hB_card_bound : B.card ≤ 2 * (dg.L - M) + dg.E.card := by
    have hB_le_sum : B.card ≤ B₁.card + B₂.card + B₃.card := by
      calc B.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card hB_eq
        _ ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hB1_witness : B₁.Nonempty → ∃ w_R, ∃ hw_R : IsWalk G R w_R,
        ∃ hlong_R : IsLong G R M (w_R.head hw_R.1) (w_R.getLast hw_R.1),
        ∃ wd_R : WalkDecomp dg w_R hw_R, B₁.card = wd_R.p ∧
          ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
            ∀ wd : WalkDecomp dg w hw, wd.p ≤ wd_R.p := by
      intro hne
      let imax := B₁.max' hne
      have himax_mem : imax ∈ B₁ := Finset.max'_mem B₁ hne
      simp only [B₁, Finset.mem_filter, Finset.mem_range] at himax_mem
      rcases himax_mem with ⟨_, w_R, hw_R, hlong_R, hall_R⟩
      rcases dg.decompose_long_walk hw_R hlong_R with ⟨wd_R⟩
      have hlt_p : imax < wd_R.p := by
        apply hall_R wd_R.p wd_R.hp
        rw [← wd_R.hwFirst]
        exact List.getElem_mem wd_R.htFirst
      have hmax_all : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
          ∀ wd : WalkDecomp dg w hw, wd.p ≤ imax + 1 := by
        intro w hw hlong wd
        by_contra hgt
        have hmem : imax + 1 ∈ B₁ := by
          simp only [B₁, Finset.mem_filter, Finset.mem_range]
          refine ⟨by have := wd.hp; omega, w, hw, hlong, ?_⟩
          intro j hj hxj
          rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
          have := (wd.hbounds t ht j hj hEq).1
          omega
        have := Finset.le_max' B₁ (imax + 1) hmem
        omega
      have hp_eq : wd_R.p = imax + 1 := by
        have := hmax_all w_R hw_R hlong_R wd_R; omega
      have hB1_eq : B₁ = Finset.range wd_R.p := by
        ext i
        simp only [Finset.mem_range]
        constructor
        · intro hi
          have := Finset.le_max' B₁ i hi
          omega
        · intro hi
          simp only [B₁, Finset.mem_filter, Finset.mem_range]
          refine ⟨by have := wd_R.hp; omega, w_R, hw_R, hlong_R, ?_⟩
          intro j hj hxj
          rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
          have := (wd_R.hbounds t ht j hj hEq).1
          omega
      refine ⟨w_R, hw_R, hlong_R, wd_R, by rw [hB1_eq, Finset.card_range], ?_⟩
      intro w hw hlong wd
      rw [hp_eq]
      exact hmax_all w hw hlong wd
    have hB2_witness : B₂.Nonempty → ∃ w_L, ∃ hw_L : IsWalk G R w_L,
        ∃ hlong_L : IsLong G R M (w_L.head hw_L.1) (w_L.getLast hw_L.1),
        ∃ wd_L : WalkDecomp dg w_L hw_L, B₂.card = dg.L - wd_L.q ∧
          ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
            ∀ wd : WalkDecomp dg w hw, wd_L.q ≤ wd.q := by
      intro hne
      let imin := B₂.min' hne
      have himin_mem : imin ∈ B₂ := Finset.min'_mem B₂ hne
      simp only [B₂, Finset.mem_filter, Finset.mem_range] at himin_mem
      rcases himin_mem with ⟨himin_lt, w_L, hw_L, hlong_L, hall_L⟩
      rcases dg.decompose_long_walk hw_L hlong_L with ⟨wd_L⟩
      have hq_lt : wd_L.q < imin := by
        apply hall_L wd_L.q wd_L.hq
        rw [← wd_L.hwLast]
        exact List.getElem_mem wd_L.htLast
      have hmin_all : ∀ w (hw : IsWalk G R w), IsLong G R M (w.head hw.1) (w.getLast hw.1) →
          ∀ wd : WalkDecomp dg w hw, imin - 1 ≤ wd.q := by
        intro w hw hlong wd
        by_contra hlt
        have hmem : imin - 1 ∈ B₂ := by
          simp only [B₂, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, w, hw, hlong, ?_⟩
          intro j hj hxj
          rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
          have := (wd.hbounds t ht j hj hEq).2
          omega
        have := Finset.min'_le B₂ (imin - 1) hmem
        omega
      have hq_eq : wd_L.q = imin - 1 := by
        have := hmin_all w_L hw_L hlong_L wd_L; omega
      have hB2_eq : B₂ = Finset.Ioo wd_L.q (dg.L + 1) := by
        ext i
        simp only [Finset.mem_Ioo]
        constructor
        · intro hi
          have h1 := Finset.min'_le B₂ i hi
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          omega
        · rintro ⟨h1, h2⟩
          simp only [B₂, Finset.mem_filter, Finset.mem_range]
          refine ⟨h2, w_L, hw_L, hlong_L, ?_⟩
          intro j hj hxj
          rcases List.getElem_of_mem hxj with ⟨t, ht, hEq⟩
          have := (wd_L.hbounds t ht j hj hEq).2
          omega
      refine ⟨w_L, hw_L, hlong_L, wd_L, ?_, ?_⟩
      · rw [hB2_eq, Nat.card_Ioo]; omega
      · intro w hw hlong wd
        rw [hq_eq]
        exact hmin_all w hw hlong wd
    by_cases h1 : B₁.Nonempty <;> by_cases h2 : B₂.Nonempty
    · -- Both B₁ and B₂ nonempty
      rcases hB1_witness h1 with ⟨w_R, hw_R, hlong_R, wd_R, hB1_card, hR_max⟩
      rcases hB2_witness h2 with ⟨w_L, hw_L, hlong_L, wd_L, hB2_card, hL_min⟩
      have hp2_le_p1 : wd_L.p ≤ wd_R.p := hR_max w_L hw_L hlong_L wd_L
      have hq2_le_q1 : wd_L.q ≤ wd_R.q := hL_min w_R hw_R hlong_R wd_R
      have hp1_le_q2 : wd_R.p ≤ wd_L.q := by
        by_contra hgt
        have h1L := wd_L.long_ineq hlong_L
        have h1R := wd_R.long_ineq hlong_R
        have h2L := card_sum_le_of_disjoint2 wd_L.pre_sub wd_L.suf_sub wd_L.disjoint_pre_suf
        have h2R := card_sum_le_of_disjoint2 wd_R.pre_sub wd_R.suf_sub wd_R.disjoint_pre_suf
        have hEadd := dg.card_E_add
        have hhs := dg.hs
        have hML : M ≤ dg.L := dg.hL
        have hq1_le := wd_R.hq
        have hp1_le := wd_R.hp
        have hq2_le := wd_L.hq
        omega
      have hdisj_preR_sufL : Disjoint wd_R.pre wd_L.suf := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases wd_R.exists_walk_to_xp hy1 with ⟨wy1, hwy1, hlen1, hh1, hl1⟩
        rcases wd_L.exists_walk_from_xq hy2 with ⟨wy2, hwy2, hlen2, hh2, hl2⟩
        rcases dg.geo_seg hp1_le_q2 wd_L.hq with ⟨hseg, hseg_len, hseg_head, hseg_last, _⟩
        set seg := (dg.w₀.drop wd_R.p).take (wd_L.q - wd_R.p + 1)
        have heq_a : wy1[wy1.length - 1]'(by omega) = seg[0]'(by omega) := by
          rw [← List.getLast_eq_getElem hwy1.1, hl1, ← List.head_eq_getElem_zero hseg.1, hseg_head]
        let wa := wy1.take (wy1.length - 1) ++ seg.drop 0
        have hwa : IsWalk G R wa := hwy1.splice hseg (by omega) (by omega) heq_a
        have hwa_len : 2 ≤ wa.length := by
          simp only [wa, List.length_append, List.length_take, List.length_drop, hseg_len]; omega
        have hwa_head : wa.head hwa.1 = y := by
          rw [hwy1.splice_head hseg (by omega) (by omega) heq_a, hh1]
        have hwa_last : wa.getLast hwa.1 = dg.x wd_L.q := by
          rw [hwy1.splice_getLast hseg (by omega) (by omega) heq_a, hseg_last]
        exact no_nonempty_mutual_reach dg.hR hwa hwy2 hwa_len
          (by rw [hwa_last, hh2]) (by rw [hl2, hwa_head])
      have hdisj_preL_sufR : Disjoint wd_L.pre wd_R.suf := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases wd_L.exists_walk_to_xp hy1 with ⟨wy1, hwy1, hlen1, hh1, hl1⟩
        rcases wd_R.exists_walk_from_xq hy2 with ⟨wy2, hwy2, hlen2, hh2, hl2⟩
        rcases dg.geo_seg (le_trans hp2_le_p1 (le_trans hp1_le_q2 hq2_le_q1)) wd_R.hq with
          ⟨hseg, hseg_len, hseg_head, hseg_last, _⟩
        set seg := (dg.w₀.drop wd_L.p).take (wd_R.q - wd_L.p + 1)
        have heq_a : wy1[wy1.length - 1]'(by omega) = seg[0]'(by omega) := by
          rw [← List.getLast_eq_getElem hwy1.1, hl1, ← List.head_eq_getElem_zero hseg.1, hseg_head]
        let wa := wy1.take (wy1.length - 1) ++ seg.drop 0
        have hwa : IsWalk G R wa := hwy1.splice hseg (by omega) (by omega) heq_a
        have hwa_len : 2 ≤ wa.length := by
          simp only [wa, List.length_append, List.length_take, List.length_drop, hseg_len]; omega
        have hwa_head : wa.head hwa.1 = y := by
          rw [hwy1.splice_head hseg (by omega) (by omega) heq_a, hh1]
        have hwa_last : wa.getLast hwa.1 = dg.x wd_R.q := by
          rw [hwy1.splice_getLast hseg (by omega) (by omega) heq_a, hseg_last]
        exact no_nonempty_mutual_reach dg.hR hwa hwy2 hwa_len
          (by rw [hwa_last, hh2]) (by rw [hl2, hwa_head])
      have hEb_preR := hE_byp_disj_pre hw_R hlong_R wd_R
      have hEb_sufR := hE_byp_disj_suf hw_R hlong_R wd_R
      have hEb_preL := hE_byp_disj_pre hw_L hlong_L wd_L
      have hEb_sufL := hE_byp_disj_suf hw_L hlong_L wd_L
      by_cases hpre_disj : Disjoint wd_R.pre wd_L.pre
      · by_cases hsuf_disj : Disjoint wd_R.suf wd_L.suf
        · -- Subcase 4a: all 5 sets pairwise disjoint
          have hsum5 := card_sum_le_of_disjoint5
            wd_R.pre_sub wd_R.suf_sub wd_L.pre_sub wd_L.suf_sub hE_byp_sub
            wd_R.disjoint_pre_suf hpre_disj hdisj_preR_sufL hEb_preR.symm
            hdisj_preL_sufR.symm hsuf_disj hEb_sufR.symm
            wd_L.disjoint_pre_suf hEb_preL.symm hEb_sufL.symm
          have h1R := wd_R.long_ineq hlong_R
          have h1L := wd_L.long_ineq hlong_L
          have hq1_le := wd_R.hq
          have hp1_le := wd_R.hp
          have hq2_le := wd_L.hq
          have hML : M ≤ dg.L := dg.hL
          omega
        · -- Subcase 4c: ∃ z ∈ wd_R.suf ∩ wd_L.suf
          rw [Finset.not_disjoint_iff] at hsuf_disj
          rcases hsuf_disj with ⟨z, hzR, hzL⟩
          rcases wd_L.mem_suf_iff.mp hzL with ⟨tL, htL_len, htL_gt, hwtL⟩
          rcases wd_R.mem_suf_iff.mp hzR with ⟨tR, htR_len, htR_gt, hwtR⟩
          let C' : Finset (Fin n) :=
            ((w_L.drop (wd_L.tLast + 1)).take (tL - (wd_L.tLast + 1))).toFinset
          let D' : Finset (Fin n) := (w_R.drop tR).toFinset
          have hC'_sub : C' ⊆ wd_L.suf := by
            intro v hv
            rw [WalkDecomp.suf, List.mem_toFinset]
            exact List.mem_of_mem_take (List.mem_toFinset.mp hv)
          have hD'_sub : D' ⊆ wd_R.suf := by
            intro v hv
            rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨s, hs, rfl⟩
            simp only [List.length_drop] at hs
            simp only [List.getElem_drop]
            exact wd_R.mem_suf_iff.mpr ⟨tR + s, by omega, by omega, rfl⟩
          have hC'_card : C'.card = tL - (wd_L.tLast + 1) := by
            have hnd : ((w_L.drop (wd_L.tLast + 1)).take (tL - (wd_L.tLast + 1))).Nodup :=
              ((hw_L.nodup_of_acyclic dg.hR).drop).take
            rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_drop]
            omega
          have hD'_card : D'.card = w_R.length - tR := by
            have hnd : (w_R.drop tR).Nodup := (hw_R.nodup_of_acyclic dg.hR).drop
            rw [List.toFinset_card_of_nodup hnd, List.length_drop]
          have hC'D'_disj : Disjoint C' D' := by
            rw [Finset.disjoint_left]
            intro y hyC hyD
            rcases List.getElem_of_mem (List.mem_toFinset.mp hyC) with ⟨sL, hsL, hEqL⟩
            rcases List.getElem_of_mem (List.mem_toFinset.mp hyD) with ⟨sR, hsR, hEqR⟩
            simp only [List.length_take, List.length_drop] at hsL hsR
            simp only [List.getElem_take, List.getElem_drop] at hEqL hEqR
            let idxL := wd_L.tLast + 1 + sL
            let idxR := tR + sR
            have hwy_z : IsWalk G R ((w_L.drop idxL).take (tL - idxL + 1)) :=
              hw_L.slice (a := idxL) (len := tL - idxL + 1) (by omega) (by omega)
            have hlen1 : ((w_L.drop idxL).take (tL - idxL + 1)).length = tL - idxL + 1 := by
              simp only [List.length_take, List.length_drop]; omega
            have hwz_y : IsWalk G R ((w_R.drop tR).take (idxR - tR + 1)) :=
              hw_R.slice (a := tR) (len := idxR - tR + 1) (by omega) (by omega)
            have hlen2 : ((w_R.drop tR).take (idxR - tR + 1)).length = idxR - tR + 1 := by
              simp only [List.length_take, List.length_drop]; omega
            apply no_nonempty_mutual_reach dg.hR hwy_z hwz_y (by omega)
            · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
              simp only [hlen1, List.getElem_take, List.getElem_drop, Nat.add_zero]
              have hidx : idxL + (tL - idxL) = tL := by omega
              simpa [hidx] using hwtL.trans hwtR.symm
            · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
              simp only [hlen2, List.getElem_take, List.getElem_drop, Nat.add_zero]
              have hidx : tR + (idxR - tR) = idxR := by omega
              simpa [hidx, idxL, idxR] using hEqR.trans hEqL.symm
          have hsum4 := card_sum_le_of_disjoint4
            wd_R.pre_sub (hC'_sub.trans wd_L.suf_sub) (hD'_sub.trans wd_R.suf_sub) hE_byp_sub
            (hdisj_preR_sufL.mono_right hC'_sub)
            (wd_R.disjoint_pre_suf.mono_right hD'_sub)
            hEb_preR.symm
            hC'D'_disj
            (hEb_sufL.mono_right hC'_sub).symm
            (hEb_sufR.mono_right hD'_sub).symm
          have hreach_q2_z : ReachIn G R (dg.x wd_L.q) z ∧
              distIn G R (dg.x wd_L.q) z ≤ tL - wd_L.tLast := by
            let wz := (w_L.drop wd_L.tLast).take (tL - wd_L.tLast + 1)
            have hwz : IsWalk G R wz := hw_L.slice (a := wd_L.tLast) (len := tL - wd_L.tLast + 1)
              (by omega) (by omega)
            have hlen : wz.length = tL - wd_L.tLast + 1 := by
              simp only [wz, List.length_take, List.length_drop]; omega
            have hh : wz.head hwz.1 = dg.x wd_L.q := by
              rw [List.head_eq_getElem_zero]
              simp only [wz, List.getElem_take, List.getElem_drop, Nat.add_zero]
              exact wd_L.hwLast
            have hl : wz.getLast hwz.1 = z := by
              rw [List.getLast_eq_getElem]
              simp only [wz, hlen, List.getElem_take, List.getElem_drop]
              have hidx : wd_L.tLast + (tL - wd_L.tLast) = tL := by omega
              simpa [hidx] using hwtL
            exact ⟨⟨wz, hwz, hh, hl⟩, by have := distIn_le_of_walk hwz hh hl; omega⟩
          have hreach_z_vR : ReachIn G R z (w_R.getLast hw_R.1) ∧
              distIn G R z (w_R.getLast hw_R.1) ≤ w_R.length - tR - 1 := by
            let wz := w_R.drop tR
            have hwz : IsWalk G R wz := hw_R.drop_suffix htR_len
            have hh : wz.head hwz.1 = z := by
              rw [List.head_eq_getElem_zero]
              simp only [wz, List.getElem_drop, Nat.add_zero]
              exact hwtR
            have hl : wz.getLast hwz.1 = w_R.getLast hw_R.1 := by
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              simp only [wz, List.length_drop, List.getElem_drop]
              congr 1; omega
            exact ⟨⟨wz, hwz, hh, hl⟩, by
              have := distIn_le_of_walk hwz hh hl
              simp only [wz, List.length_drop] at this; omega⟩
          have hr1 := wd_R.reach_head_xp
          have hr2 := dg.reach_x hp1_le_q2 wd_L.hq
          have hr12 := hr1.1.trans_dist hr2.1
          have hr123 := hr12.1.trans_dist hreach_q2_z.1
          have hr1234 := hr123.1.trans_dist hreach_z_vR.1
          have hM_le := hlong_R.2
          have hML : M ≤ dg.L := dg.hL
          have hq2_le := wd_L.hq
          omega
      · -- Subcase 4b: ∃ y ∈ wd_R.pre ∩ wd_L.pre
        rw [Finset.not_disjoint_iff] at hpre_disj
        rcases hpre_disj with ⟨y, hyR, hyL⟩
        rcases wd_L.mem_pre_iff.mp hyL with ⟨tL, htL, hwtL⟩
        rcases wd_R.mem_pre_iff.mp hyR with ⟨tR, htR, hwtR⟩
        let A : Finset (Fin n) := (w_L.take (tL + 1)).toFinset
        let B' : Finset (Fin n) :=
          ((w_R.drop (tR + 1)).take (wd_R.tFirst - (tR + 1))).toFinset
        have hA_sub : A ⊆ wd_L.pre := by
          intro v hv
          rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨s, hs, rfl⟩
          have hs' : s < tL + 1 := by
            rw [List.length_take_of_le (by have := wd_L.htFirst; omega)] at hs; exact hs
          simp only [List.getElem_take]
          exact wd_L.mem_pre_iff.mpr ⟨s, by omega, rfl⟩
        have hB'_sub : B' ⊆ wd_R.pre := by
          intro v hv
          rcases List.getElem_of_mem (List.mem_toFinset.mp hv) with ⟨s, hs, rfl⟩
          simp only [List.length_take, List.length_drop] at hs
          simp only [List.getElem_take, List.getElem_drop]
          exact wd_R.mem_pre_iff.mpr ⟨tR + 1 + s, by omega, rfl⟩
        have hA_card : A.card = tL + 1 := by
          have hnd : (w_L.take (tL + 1)).Nodup := (hw_L.nodup_of_acyclic dg.hR).take
          rw [List.toFinset_card_of_nodup hnd,
            List.length_take_of_le (by have := wd_L.htFirst; omega)]
        have hB'_card : B'.card = wd_R.tFirst - (tR + 1) := by
          have hnd : ((w_R.drop (tR + 1)).take (wd_R.tFirst - (tR + 1))).Nodup :=
            ((hw_R.nodup_of_acyclic dg.hR).drop).take
          rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_drop]
          have := wd_R.htFirst; omega
        have hAB'_disj : Disjoint A B' := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          rcases List.getElem_of_mem (List.mem_toFinset.mp hzA) with ⟨sL, hsL, hEqL⟩
          rcases List.getElem_of_mem (List.mem_toFinset.mp hzB) with ⟨sR, hsR, hEqR⟩
          have hsL' : sL < tL + 1 := by
            rw [List.length_take_of_le (by have := wd_L.htFirst; omega)] at hsL; exact hsL
          simp only [List.length_take, List.length_drop] at hsR
          simp only [List.getElem_take, List.getElem_drop] at hEqL hEqR
          let idxR := tR + 1 + sR
          have hwy_z : IsWalk G R ((w_R.drop tR).take (idxR - tR + 1)) :=
            hw_R.slice (a := tR) (len := idxR - tR + 1)
              (by omega) (by have := wd_R.htFirst; omega)
          have hlen1 : ((w_R.drop tR).take (idxR - tR + 1)).length = idxR - tR + 1 := by
            simp only [List.length_take, List.length_drop]; have := wd_R.htFirst; omega
          have hwz_y : IsWalk G R ((w_L.drop sL).take (tL - sL + 1)) :=
            hw_L.slice (a := sL) (len := tL - sL + 1)
              (by omega) (by have := wd_L.htFirst; omega)
          have hlen2 : ((w_L.drop sL).take (tL - sL + 1)).length = tL - sL + 1 := by
            simp only [List.length_take, List.length_drop]; have := wd_L.htFirst; omega
          apply no_nonempty_mutual_reach dg.hR hwy_z hwz_y (by omega)
          · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
            simp only [hlen1, List.getElem_take, List.getElem_drop, Nat.add_zero]
            have hidx : tR + (idxR - tR) = idxR := by omega
            simpa [hidx, idxR] using hEqR.trans hEqL.symm
          · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
            simp only [hlen2, List.getElem_take, List.getElem_drop, Nat.add_zero]
            have hidx : sL + (tL - sL) = tL := by omega
            simpa [hidx] using hwtL.trans hwtR.symm
        have hsum4 := card_sum_le_of_disjoint4
          (hA_sub.trans wd_L.pre_sub) (hB'_sub.trans wd_R.pre_sub) wd_L.suf_sub hE_byp_sub
          hAB'_disj
          (wd_L.disjoint_pre_suf.mono_left hA_sub)
          (hEb_preL.mono_right hA_sub).symm
          (hdisj_preR_sufL.mono_left hB'_sub)
          (hEb_preR.mono_right hB'_sub).symm
          hEb_sufL.symm
        have hreach_uL_y : ReachIn G R (w_L.head hw_L.1) y ∧
            distIn G R (w_L.head hw_L.1) y ≤ tL := by
          let wy := w_L.take (tL + 1)
          have hwy : IsWalk G R wy := hw_L.take_prefix (by omega) (by have := wd_L.htFirst; omega)
          have hlen : wy.length = tL + 1 :=
            List.length_take_of_le (by have := wd_L.htFirst; omega)
          have hh : wy.head hwy.1 = w_L.head hw_L.1 := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [wy]
          have hl : wy.getLast hwy.1 = y := by
            rw [List.getLast_eq_getElem]
            simp only [wy, hlen, List.getElem_take]
            simpa using hwtL
          exact ⟨⟨wy, hwy, hh, hl⟩, by have := distIn_le_of_walk hwy hh hl; omega⟩
        have hreach_y_xp1 : ReachIn G R y (dg.x wd_R.p) ∧
            distIn G R y (dg.x wd_R.p) ≤ wd_R.tFirst - tR := by
          let wy := (w_R.drop tR).take (wd_R.tFirst - tR + 1)
          have hwy : IsWalk G R wy := hw_R.slice (a := tR) (len := wd_R.tFirst - tR + 1)
            (by omega) (by have := wd_R.htFirst; omega)
          have hlen : wy.length = wd_R.tFirst - tR + 1 := by
            simp only [wy, List.length_take, List.length_drop]; have := wd_R.htFirst; omega
          have hh : wy.head hwy.1 = y := by
            rw [List.head_eq_getElem_zero]
            simp only [wy, List.getElem_take, List.getElem_drop, Nat.add_zero]
            exact hwtR
          have hl : wy.getLast hwy.1 = dg.x wd_R.p := by
            rw [List.getLast_eq_getElem]
            simp only [wy, hlen, List.getElem_take, List.getElem_drop]
            have hidx : tR + (wd_R.tFirst - tR) = wd_R.tFirst := by omega
            simpa [hidx] using wd_R.hwFirst
          exact ⟨⟨wy, hwy, hh, hl⟩, by have := distIn_le_of_walk hwy hh hl; omega⟩
        have hr3 := dg.reach_x hp1_le_q2 wd_L.hq
        have hr4 := wd_L.reach_xq_last
        have hr12 := hreach_uL_y.1.trans_dist hreach_y_xp1.1
        have hr123 := hr12.1.trans_dist hr3.1
        have hr1234 := hr123.1.trans_dist hr4.1
        have hM_le := hlong_L.2
        have hML : M ≤ dg.L := dg.hL
        have hq2_le := wd_L.hq
        omega
    · -- B₁ nonempty, B₂ empty
      rw [Finset.not_nonempty_iff_eq_empty] at h2
      rcases hB1_witness h1 with ⟨w_R, hw_R, hlong_R, wd_R, hB1_card, _⟩
      have hB2_card : B₂.card = 0 := by rw [h2]; simp
      have hsum3 := card_sum_le_of_disjoint3
        wd_R.pre_sub wd_R.suf_sub hE_byp_sub
        wd_R.disjoint_pre_suf (hE_byp_disj_pre hw_R hlong_R wd_R).symm
        (hE_byp_disj_suf hw_R hlong_R wd_R).symm
      have h1R := wd_R.long_ineq hlong_R
      have hq1_le := wd_R.hq
      have hp1_le := wd_R.hp
      have hML : M ≤ dg.L := dg.hL
      omega
    · -- B₁ empty, B₂ nonempty
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      rcases hB2_witness h2 with ⟨w_L, hw_L, hlong_L, wd_L, hB2_card, _⟩
      have hB1_card : B₁.card = 0 := by rw [h1]; simp
      have hsum3 := card_sum_le_of_disjoint3
        wd_L.pre_sub wd_L.suf_sub hE_byp_sub
        wd_L.disjoint_pre_suf (hE_byp_disj_pre hw_L hlong_L wd_L).symm
        (hE_byp_disj_suf hw_L hlong_L wd_L).symm
      have h1L := wd_L.long_ineq hlong_L
      have hq2_le := wd_L.hq
      have hML : M ≤ dg.L := dg.hL
      omega
    · -- Both B₁ and B₂ empty
      rw [Finset.not_nonempty_iff_eq_empty] at h1 h2
      have hB1_card : B₁.card = 0 := by rw [h1]; simp
      have hB2_card : B₂.card = 0 := by rw [h2]; simp
      have hEb_le : E_byp.card ≤ dg.E.card := Finset.card_le_card hE_byp_sub
      omega
  -- Step 3: Conclude B.card < dg.L + 1, so some i ≤ dg.L is not in B
  have hB_lt : B.card < (Finset.range (dg.L + 1)).card := by
    rw [Finset.card_range]
    have hEadd := dg.card_E_add
    have hML : M ≤ dg.L := dg.hL
    omega
  have hex_good : ∃ i ∈ Finset.range (dg.L + 1), i ∉ B := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.range (dg.L + 1) ⊆ B := fun i hi => hnone i hi
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_good with ⟨i, hi_range, hi_notB⟩
  have hi_le : i ≤ dg.L := by
    have := Finset.mem_range.mp hi_range; omega
  refine ⟨dg.x i, dg.x_mem_R hi_le, ?_⟩
  intro u v hlong w hw hu hv
  by_contra hnot
  apply hi_notB
  simp only [B, Finset.mem_filter, Finset.mem_range]
  refine ⟨Finset.mem_range.mp hi_range, w, hw, ?_, hnot⟩
  rwa [hu, hv]

/-! ### Section 6: Lemma 2 (`tau_le_two_of_lemma2`) -/

theorem tau_le_two_of_lemma2 {n g : ℕ} (G : Digraph (Fin n))
    (hg3 : 3 ≤ g) (hg : ∀ k c, OMA.S_mo_293884.IsCycleAvoiding G ∅ k c → g ≤ k)
    (h : 2 * (n - g) < 3 * ((g + 1) / 2)) : OMA.S_mo_293884.tau G ≤ 2 := by
  by_cases hacyc : AcyclicOff G ∅
  · have h0 : tau G ≤ (∅ : Finset (Fin n)).card := tau_le_of_acyclicOff (by simpa using hacyc)
    simp at h0
    omega
  · unfold AcyclicOff at hacyc
    push Not at hacyc
    have hne : {m | ∃ c, IsCycleAvoiding G ∅ m c}.Nonempty := by
      rcases hacyc with ⟨m, c, hc⟩
      exact ⟨m, c, hc⟩
    let k := sInf {m | ∃ c, IsCycleAvoiding G ∅ m c}
    rcases Nat.sInf_mem hne with ⟨c, hc⟩
    have hmin : ∀ m d, IsCycleAvoiding G ∅ m d → k ≤ m :=
      fun m d hd => Nat.sInf_le ⟨d, hd⟩
    have hgk : g ≤ k := hg k c hc
    let sc : ShortestCycle G := ⟨k, c, by omega, hc, hmin⟩
    have hsc_k : sc.k = k := rfl
    have hk_le_n : k ≤ n := sc.k_le_n
    have hRcard : sc.R.card = n - k := sc.card_R
    let M : ℕ := (k - 1) / 2
    have hM1 : 1 ≤ M := by omega
    have h2R : 2 * sc.R.card < 3 * (M + 1) := by omega
    have hRlt : sc.R.card < sc.k := by omega
    have hRacyc : AcyclicOff G (sc.Rᶜ : Set (Fin n)) := sc.acyclicOff_of_card_lt hRlt
    by_cases hRemp : sc.R = ∅
    · have hcard0 : (Finset.univ \ ({sc.c 0} : Finset (Fin n))).card < sc.k := by
        have hCuniv : sc.C = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hv
          have : v ∈ sc.R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          rw [hRemp] at this
          simp at this
        have hn_eq : n = sc.k := by
          have := sc.card_C
          rw [hCuniv, Finset.card_univ, Fintype.card_fin] at this
          exact this
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
        have := sc.hk3
        omega
      have hA : AcyclicOff G (({sc.c 0} : Finset (Fin n)) : Set (Fin n)) := by
        have hset : (({sc.c 0} : Finset (Fin n)) : Set (Fin n)) =
            (((Finset.univ \ ({sc.c 0} : Finset (Fin n))) : Finset (Fin n))ᶜ : Set (Fin n)) := by
          ext v; simp
        rw [hset]
        exact sc.acyclicOff_of_card_lt hcard0
      have htau := tau_le_of_acyclicOff hA
      simp at htau
      omega
    · have hRne : sc.R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRemp
      have hex_hit : ∃ rStar ∈ sc.R, ∀ u v, IsLong G sc.R M u v →
          ∀ w (hw : IsWalk G sc.R w), w.head hw.1 = u → w.getLast hw.1 = v → rStar ∈ w := by
        by_cases hlong : ∃ u v, IsLong G sc.R M u v
        · exact dag_geodesic_hitting hRacyc hM1 h2R hlong
        · push Not at hlong
          rcases hRne with ⟨rStar, hrStar⟩
          exact ⟨rStar, hrStar, fun u v h => False.elim (hlong u v h)⟩
      rcases hex_hit with ⟨rStar, hrStar, hhit⟩
      let R' : Finset (Fin n) := sc.R.erase rStar
      have hR'_sub : R' ⊆ sc.R := Finset.erase_subset _ _
      have hR'_card : R'.card ≤ sc.k - 2 := by
        have hcard_er : R'.card + 1 = sc.R.card := Finset.card_erase_add_one hrStar
        omega
      have hsdiff_eq : sc.R \ R' = {rStar} := by
        ext v
        simp only [R', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hvR, hnot⟩
          by_contra hne
          exact hnot ⟨hne, hvR⟩
        · rintro rfl
          exact ⟨hrStar, fun h => h.1 rfl⟩
      by_contra hgt2
      have hnot : ∀ i < sc.k,
          ¬ AcyclicOff G ((((sc.R \ R') ∪ {sc.c i} : Finset (Fin n)) : Set (Fin n))) := by
        intro i _ hA
        rw [hsdiff_eq] at hA
        have htau := tau_le_of_acyclicOff hA
        have hcard2 : (({rStar} : Finset (Fin n)) ∪ {sc.c i}).card ≤ 2 := by
          calc (({rStar} : Finset (Fin n)) ∪ {sc.c i}).card
              ≤ ({rStar} : Finset (Fin n)).card + ({sc.c i} : Finset (Fin n)).card :=
                Finset.card_union_le _ _
            _ = 2 := by simp
        omega
      rcases two_detour_theorem sc hR'_sub hR'_card hnot with ⟨P₁, P₂, hcov⟩
      have hcov_card : sc.k ≤ P₁.arc.card + P₂.arc.card :=
        calc sc.k = (Finset.range sc.k).card := (Finset.card_range sc.k).symm
          _ ≤ (P₁.arc ∪ P₂.arc).card := Finset.card_le_card hcov
          _ ≤ P₁.arc.card + P₂.arc.card := Finset.card_union_le _ _
      have hex_big : ∃ P : Detour G sc.k sc.c R', M + 1 ≤ P.arc.card := by
        by_cases h1 : M + 1 ≤ P₁.arc.card
        · exact ⟨P₁, h1⟩
        · exact ⟨P₂, by omega⟩
      rcases hex_big with ⟨P, hPbig⟩
      have hPjump : M + 2 ≤ P.jump := by
        have := P.card_arc sc hR'_card
        omega
      have hPwR : IsWalk G sc.R P.w := P.hw.mono hR'_sub
      let u := P.w.head P.hw.1
      let v := P.w.getLast P.hw.1
      have hreach : ReachIn G sc.R u v := ⟨P.w, hPwR, rfl, rfl⟩
      rcases hreach.exists_shortest with ⟨wR, hwR, huR, hvR, hdR⟩
      have hjump_le : P.jump - 1 ≤ wR.length :=
        sc.walk_jump_bound P.ha P.hb (P.a_ne_b sc hR'_card) hwR
          (by rw [huR]; exact P.hstart) (by rw [hvR]; exact P.hend)
      have hdist_ge : M ≤ distIn G sc.R u v := by
        have := hwR.length_pos
        omega
      have hr_in : rStar ∈ P.w := hhit u v ⟨hreach, hdist_ge⟩ P.w hPwR rfl rfl
      have hr_in_R' : rStar ∈ R' := P.hw.2.1 rStar hr_in
      exact (Finset.mem_erase.mp hr_in_R').1 rfl

end MO293884.GraphBounds

-- ==================== Mod3_CodingBounds.lean ====================

namespace MO293884.Coding

open OMA.S_mo_293884

/-! ### Part 1: Hamming volume and basic lemmas on A n d -/

def hammingVol (m r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r + 1), m.choose j

private def codeSizes (n d : ℕ) : Set ℕ :=
  {m | ∃ X : Finset (Fin n → Bool), X.card = m ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ hammingDist x y}

private lemma codeSizes_nonempty (n d : ℕ) : (codeSizes n d).Nonempty := by
  refine ⟨1, {fun _ => false}, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

private lemma codeSizes_bddAbove (n d : ℕ) : BddAbove (codeSizes n d) := by
  refine ⟨2 ^ n, ?_⟩
  rintro m ⟨X, rfl, _⟩
  calc X.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ X
    _ = 2 ^ n := by simp

private lemma le_A_of_finset {n d M : ℕ} (X : Finset (Fin n → Bool))
    (hcard : M ≤ X.card)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ hammingDist x y) : M ≤ A n d :=
  le_trans hcard (le_csSup (codeSizes_bddAbove n d) ⟨X, rfl, hdist⟩)

private lemma le_A_of_inj {n d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → (Fin n → Bool)) (hinj : Function.Injective f)
    (hdist : ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)) :
    Fintype.card ι ≤ A n d := by
  apply le_A_of_finset (Finset.univ.image f)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    exact hdist a b (fun hab => hxy (congrArg f hab))

private lemma le_A_of_dist_pos {n d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (f : ι → (Fin n → Bool))
    (hdist : ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)) :
    Fintype.card ι ≤ A n d := by
  refine le_A_of_inj f ?_ hdist
  intro x y hxy
  by_contra hne
  have h1 := hdist x y hne
  rw [hxy, hammingDist_self] at h1
  omega

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2

private lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun t => t.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢

theorem A_mono_dist {n d1 d2 : ℕ} (h : d1 ≤ d2) : A n d2 ≤ A n d1 := by
  apply csSup_le (codeSizes_nonempty n d2)
  rintro m ⟨X, rfl, hdist⟩
  exact le_A_of_finset X le_rfl (fun x hx y hy hxy => le_trans h (hdist x hx y hy hxy))

theorem A_mono_len {n1 n2 d : ℕ} (h : n1 ≤ n2) : A n1 d ≤ A n2 d := by
  apply csSup_le (codeSizes_nonempty n1 d)
  rintro m ⟨X, rfl, hdist⟩
  let pad : (Fin n1 → Bool) → (Fin n2 → Bool) :=
    fun x i => if hi : i.val < n1 then x ⟨i.val, hi⟩ else false
  have hpad_inj : Function.Injective pad := by
    intro x y hxy
    funext j
    have := congrFun hxy ⟨j.val, lt_of_lt_of_le j.isLt h⟩
    simpa [pad, j.isLt] using this
  have hpad_dist : ∀ x y, hammingDist x y ≤ hammingDist (pad x) (pad y) := by
    intro x y
    unfold hammingDist
    refine Finset.card_le_card_of_injOn (fun j : Fin n1 => Fin.castLE h j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [pad, j.isLt] using hj
    · intro a _ b _ hab
      exact Fin.castLE_injective h hab
  apply le_A_of_finset (X.image pad)
  · rw [Finset.card_image_of_injective _ hpad_inj]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact le_trans (hdist x hx y hy (fun hxy => huv (congrArg pad hxy))) (hpad_dist x y)

theorem A_add_len_dist {M n1 n2 d1 d2 : ℕ}
    (h1 : M ≤ A n1 d1) (h2 : M ≤ A n2 d2) :
    M ≤ A (n1 + n2) (d1 + d2) := by
  have hmem1 : A n1 d1 ∈ codeSizes n1 d1 :=
    Nat.sSup_mem (codeSizes_nonempty n1 d1) (codeSizes_bddAbove n1 d1)
  have hmem2 : A n2 d2 ∈ codeSizes n2 d2 :=
    Nat.sSup_mem (codeSizes_nonempty n2 d2) (codeSizes_bddAbove n2 d2)
  rcases hmem1 with ⟨X1, hX1c, hX1d⟩
  rcases hmem2 with ⟨X2, hX2c, hX2d⟩
  obtain ⟨Y1, hY1sub, hY1c⟩ := Finset.exists_subset_card_eq (by omega : M ≤ X1.card)
  obtain ⟨Y2, hY2sub, hY2c⟩ := Finset.exists_subset_card_eq (by omega : M ≤ X2.card)
  let e1 : Fin M ≃ Y1 := (Y1.equivFinOfCardEq hY1c).symm
  let e2 : Fin M ≃ Y2 := (Y2.equivFinOfCardEq hY2c).symm
  let f : Fin M → (Fin (n1 + n2) → Bool) := fun m i =>
    if hi : i.val < n1 then (e1 m).1 ⟨i.val, hi⟩ else (e2 m).1 ⟨i.val - n1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply e1.injective
    apply Subtype.ext
    funext j
    have := congrFun hab ⟨j.val, by omega⟩
    simpa [f, j.isLt] using this
  have hbound := le_A_of_inj (n := n1 + n2) (d := d1 + d2) f hf_inj ?_
  · simpa using hbound
  · intro a b hab
    have hne1 : (e1 a).1 ≠ (e1 b).1 := fun h => hab (e1.injective (Subtype.ext h))
    have hne2 : (e2 a).1 ≠ (e2 b).1 := fun h => hab (e2.injective (Subtype.ext h))
    have hd1 : d1 ≤ hammingDist (e1 a).1 (e1 b).1 :=
      hX1d _ (hY1sub (e1 a).2) _ (hY1sub (e1 b).2) hne1
    have hd2 : d2 ≤ hammingDist (e2 a).1 (e2 b).1 :=
      hX2d _ (hY2sub (e2 a).2) _ (hY2sub (e2 b).2) hne2
    let emb1 : Fin n1 → Fin (n1 + n2) := fun j => ⟨j.val, by omega⟩
    let emb2 : Fin n2 → Fin (n1 + n2) := fun j => ⟨n1 + j.val, by omega⟩
    let S1 := (Finset.univ.filter (fun j : Fin n1 => (e1 a).1 j ≠ (e1 b).1 j)).image emb1
    let S2 := (Finset.univ.filter (fun j : Fin n2 => (e2 a).1 j ≠ (e2 b).1 j)).image emb2
    let S := Finset.univ.filter (fun i : Fin (n1 + n2) => f a i ≠ f b i)
    have hS1_card : S1.card = hammingDist (e1 a).1 (e1 b).1 := by
      rw [Finset.card_image_of_injective]
      · rfl
      · intro x y hxy
        have hval : x.val = y.val := congrArg (Fin.val : Fin (n1 + n2) → ℕ) hxy
        exact Fin.ext hval
    have hS2_card : S2.card = hammingDist (e2 a).1 (e2 b).1 := by
      rw [Finset.card_image_of_injective]
      · rfl
      · intro x y hxy
        have hval : n1 + x.val = n1 + y.val := congrArg Fin.val hxy
        exact Fin.ext (by omega)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_image.mp hi1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨j2, _, hEq⟩
      have hval : n1 + j2.val = j1.val := congrArg Fin.val hEq
      omega
    have hsub : S1 ∪ S2 ⊆ S := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · rcases Finset.mem_image.mp hi1 with ⟨j1, hj1, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f, emb1, j1.isLt, ↓reduceDIte]
        exact (Finset.mem_filter.mp hj1).2
      · rcases Finset.mem_image.mp hi2 with ⟨j2, hj2, rfl⟩
        have hnot : ¬ (n1 + j2.val < n1) := by omega
        have hsub_val : (⟨n1 + j2.val - n1, by omega⟩ : Fin n2) = j2 := Fin.ext (by simp)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f, emb2, hnot, ↓reduceDIte, hsub_val]
        exact (Finset.mem_filter.mp hj2).2
    have hle : S1.card + S2.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    change d1 + d2 ≤ S.card
    omega

theorem one_le_A (n d : ℕ) : 1 ≤ A n d := by
  refine le_A_of_finset {fun _ => false} (by simp) ?_
  intro x hx y hy hxy
  simp only [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem two_le_A {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ n) : 2 ≤ A n d := by
  have h2 := le_A_of_dist_pos (n := n) (d := d) (ι := Bool) hd (fun b _ => b) ?_
  · simpa using h2
  · intro a b hab
    have : hammingDist (fun _ : Fin n => a) (fun _ : Fin n => b) = n := by
      simp [hammingDist, hab]
    omega

theorem pow_two_le_A_one (n : ℕ) : 2 ^ n ≤ A n 1 := by
  refine le_A_of_finset Finset.univ (by simp) ?_
  intro x _ y _ hxy
  exact Nat.succ_le_of_lt (hammingDist_pos.mpr hxy)

private def boolParity : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, x => xor (x 0) (boolParity (fun i => x i.succ))

private lemma hammingDist_succ {n : ℕ} (x y : Fin (n + 1) → Bool) :
    hammingDist x y =
      (if x 0 ≠ y 0 then 1 else 0) +
        hammingDist (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  unfold hammingDist
  rw [Fin.card_filter_univ_succ]
  by_cases h0 : x 0 = y 0 <;> simp [h0, add_comm]

private lemma boolParity_xor_eq_decide_dist :
    ∀ {n : ℕ} (x y : Fin n → Bool),
      xor (boolParity x) (boolParity y) = decide (hammingDist x y % 2 = 1)
  | 0, x, y => by simp [boolParity, hammingDist]
  | n + 1, x, y => by
    rw [boolParity, boolParity, hammingDist_succ]
    have ih := boolParity_xor_eq_decide_dist (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
    have hassoc :
        xor (xor (x 0) (boolParity (fun i => x i.succ)))
            (xor (y 0) (boolParity (fun i => y i.succ))) =
        xor (xor (x 0) (y 0))
            (xor (boolParity (fun i => x i.succ)) (boolParity (fun i => y i.succ))) := by
      cases x 0 <;> cases y 0 <;>
        cases boolParity (fun i => x i.succ) <;> cases boolParity (fun i => y i.succ) <;> rfl
    rw [hassoc, ih]
    set k := hammingDist (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
    have h1k : (!decide (k % 2 = 1)) = decide ((1 + k) % 2 = 1) := by
      by_cases hk : k % 2 = 1
      · have h2 : (1 + k) % 2 ≠ 1 := by omega
        simp [hk, h2]
      · have h2 : (1 + k) % 2 = 1 := by omega
        simp [hk, h2]
    cases h0 : x 0 <;> cases h1 : y 0 <;> simp [h1k]

theorem even_parity_extension {n t : ℕ} (ht : 1 ≤ t) :
    A n (2 * t - 1) ≤ A (n + 1) (2 * t) := by
  apply csSup_le (codeSizes_nonempty n (2 * t - 1))
  rintro m ⟨X, rfl, hdist⟩
  let ext : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun x => Fin.cons (boolParity x) x
  have hext_inj : Function.Injective ext := by
    intro x y hxy
    funext i
    simpa [ext] using congrFun hxy i.succ
  apply le_A_of_finset (X.image ext)
  · rw [Finset.card_image_of_injective _ hext_inj]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (congrArg ext h)
    have hd := hdist x hx y hy hxy
    have hstep : hammingDist (ext x) (ext y) =
        (if boolParity x ≠ boolParity y then 1 else 0) + hammingDist x y := by
      simpa [ext] using hammingDist_succ (ext x) (ext y)
    rw [hstep]
    by_cases hodd : hammingDist x y % 2 = 1
    · have hne : boolParity x ≠ boolParity y := by
        intro heq
        have hpar := boolParity_xor_eq_decide_dist x y
        rw [heq, Bool.xor_self, hodd] at hpar
        simp at hpar
      rw [if_pos hne]
      omega
    · omega

theorem pow_two_le_A_two {n : ℕ} (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ A n 2 := by
  have h1 : 2 ^ (n - 1) ≤ A (n - 1) 1 := pow_two_le_A_one (n - 1)
  have h2 : A (n - 1) 1 ≤ A (n - 1 + 1) 2 := even_parity_extension (n := n - 1) (t := 1) le_rfl
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn'] at h2
  exact le_trans h1 h2

/-! ### Part 2: Explicit code families -/

private lemma card_fin_eq_card_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P i.val)).card =
      ((Finset.range n).filter P).card := by
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact ⟨i.isLt, hi⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩

private lemma card_mod_three_eq (r : ℕ) (hr : r < 3) (n : ℕ) :
    ((Finset.range n).filter (fun i => i % 3 = r)).card = (n + 2 - r) / 3 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hkr
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

private lemma card_mod_three_ne_ge (r : ℕ) (hr : r < 3) (n : ℕ) :
    (2 * n) / 3 ≤ (Finset.univ.filter (fun i : Fin n => i.val % 3 ≠ r)).card := by
  have htot :
      (Finset.univ.filter (fun i : Fin n => i.val % 3 = r)).card +
      (Finset.univ.filter (fun i : Fin n => i.val % 3 ≠ r)).card = n := by
    have := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i => i.val % 3 = r)
    simpa using this
  have heq : (Finset.univ.filter (fun i : Fin n => i.val % 3 = r)).card = (n + 2 - r) / 3 := by
    rw [card_fin_eq_card_range n (fun j => j % 3 = r), card_mod_three_eq r hr n]
  omega

theorem four_le_A_of_three_block {n d : ℕ} (hd : 1 ≤ d) (h : 3 * d ≤ 2 * n) :
    4 ≤ A n d := by
  let f : Fin 4 → (Fin n → Bool) := fun a i =>
    match a.val with
    | 0 => false
    | 1 => decide (i.val % 3 ≠ 0)
    | 2 => decide (i.val % 3 ≠ 1)
    | _ => decide (i.val % 3 ≠ 2)
  have h4 := le_A_of_dist_pos (n := n) (d := d) (ι := Fin 4) hd f ?_
  · simpa using h4
  · intro a b hab
    have haux : ∀ r < 3,
        (∀ i : Fin n, (f a i ≠ f b i) ↔ i.val % 3 ≠ r) →
        d ≤ hammingDist (f a) (f b) := by
      intro r hr hiff
      have hcard : hammingDist (f a) (f b) =
          (Finset.univ.filter (fun i : Fin n => i.val % 3 ≠ r)).card := by
        unfold hammingDist
        congr 1
        ext i
        simp [hiff i]
      rw [hcard]
      have hge := card_mod_three_ne_ge r hr n
      omega
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact haux 0 (by omega) (fun i => by simp [f])
    · exact haux 1 (by omega) (fun i => by simp [f])
    · exact haux 2 (by omega) (fun i => by simp [f])
    · exact haux 0 (by omega) (fun i => by simp [f])
    · exact absurd rfl hab
    · exact haux 2 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact haux 1 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact haux 1 (by omega) (fun i => by simp [f])
    · exact haux 2 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact absurd rfl hab
    · exact haux 0 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact haux 2 (by omega) (fun i => by simp [f])
    · exact haux 1 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact haux 0 (by omega) (fun i => by
        have hi := Nat.mod_lt i.val (by omega : 0 < 3)
        simp [f]; omega)
    · exact absurd rfl hab

/-! #### General periodic linear code infrastructure (Simplex-7/15/31/63 and RM(1, r)) -/

private def dotBits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | r + 1, x, c => xor (x.testBit r && c.testBit r) (dotBits r x c)

private lemma dotBits_xor (r x y c : ℕ) :
    dotBits r (x ^^^ y) c = xor (dotBits r x c) (dotBits r y c) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dotBits, Nat.testBit_xor, ih]
    cases x.testBit r <;> cases y.testBit r <;> cases c.testBit r <;>
      cases dotBits r x c <;> cases dotBits r y c <;> rfl

private lemma dotBits_comm (r x c : ℕ) :
    dotBits r x c = dotBits r c x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [dotBits, ih, Bool.and_comm]

private lemma dotBits_zero_left (r c : ℕ) :
    dotBits r 0 c = false := by
  induction r with
  | zero => rfl
  | succ r ih => simp [dotBits, ih]

private lemma dotBits_two_pow_of_le : ∀ {r i : ℕ}, r ≤ i → ∀ x, dotBits r x (2 ^ i) = false
  | 0, _, _, _ => rfl
  | r + 1, i, hri, x => by
    have hne : i ≠ r := by omega
    have hbit : (2 ^ i).testBit r = false := by
      rw [Nat.testBit_two_pow]
      simp [hne]
    simp [dotBits, hbit, dotBits_two_pow_of_le (by omega : r ≤ i) x]

private lemma dotBits_two_pow : ∀ {r i : ℕ}, i < r → ∀ x, dotBits r x (2 ^ i) = x.testBit i
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | r + 1, i, hi, x => by
    by_cases hir : i = r
    · subst hir
      simp [dotBits, dotBits_two_pow_of_le le_rfl]
    · have hlt : i < r := by omega
      have hbit : (2 ^ i).testBit r = false := by
        rw [Nat.testBit_two_pow]
        simp [hir]
      simp [dotBits, hbit, dotBits_two_pow hlt x]

private lemma card_range_filter_add (P : ℕ → Bool) (a b : ℕ) :
    ((Finset.range (a + b)).filter (fun j => P j = true)).card =
      ((Finset.range a).filter (fun j => P j = true)).card +
      ((Finset.range b).filter (fun j => P (a + j) = true)).card := by
  rw [Finset.range_add, Finset.filter_union]
  have hdisj : Disjoint ((Finset.range a).filter (fun j => P j = true))
      (((Finset.range b).map (addLeftEmbedding a)).filter (fun j => P j = true)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
    rcases hx2.1 with ⟨y, _, rfl⟩
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  rw [Finset.filter_map, Finset.card_map]
  rfl

private lemma card_range_filter_mod_aux (P : ℕ → Bool) {L : ℕ} (hL : 0 < L) :
    ∀ (q rem : ℕ), rem < L →
      ((Finset.range (q * L + rem)).filter (fun j => P (j % L) = true)).card =
        q * ((Finset.range L).filter (fun j => P j = true)).card +
        ((Finset.range rem).filter (fun j => P j = true)).card
  | 0, rem, hrem => by
    simp only [zero_mul, zero_add]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by rwa [Nat.mod_eq_of_lt (lt_trans hj hrem)] at *⟩
  | q + 1, rem, hrem => by
    have heq : (q + 1) * L + rem = L + (q * L + rem) := by ring
    rw [heq, card_range_filter_add]
    have hfirst :
        ((Finset.range L).filter (fun j => P (j % L) = true)).card =
          ((Finset.range L).filter (fun j => P j = true)).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩ <;> exact ⟨hj, by rwa [Nat.mod_eq_of_lt hj] at *⟩
    have hsecond :
        ((Finset.range (q * L + rem)).filter (fun j => P ((L + j) % L) = true)).card =
          ((Finset.range (q * L + rem)).filter (fun j => P (j % L) = true)).card := by
      congr 1
      ext j
      simp [Nat.add_mod_left]
    rw [hfirst, hsecond, card_range_filter_mod_aux P hL q rem hrem]
    ring

private lemma card_fin_filter_mod (P : ℕ → Bool) {L : ℕ} (hL : 0 < L) (n : ℕ) :
    (Finset.univ.filter (fun j : Fin n => P (j.val % L) = true)).card =
      (n / L) * ((Finset.range L).filter (fun j => P j = true)).card +
      ((Finset.range (n % L)).filter (fun j => P j = true)).card := by
  rw [card_fin_eq_card_range n (fun j => P (j % L) = true)]
  have hdiv : n = (n / L) * L + n % L := by
    rw [mul_comm]
    exact (Nat.div_add_mod n L).symm
  conv_lhs => rw [hdiv]
  exact card_range_filter_mod_aux P hL (n / L) (n % L) (Nat.mod_lt n hL)

private def checkColsAux (r x fullW : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], [], acc => decide (fullW ≤ acc)
  | c :: cs, w :: ws, acc =>
    decide (w ≤ acc) && checkColsAux r x fullW cs ws (acc + if dotBits r x c then 1 else 0)
  | _, _, _ => false

private lemma checkColsAux_spec (r x fullW : ℕ) :
    ∀ (cs ws : List ℕ) (acc : ℕ),
      checkColsAux r x fullW cs ws acc = true →
      fullW ≤ acc + ((Finset.range cs.length).filter (fun j => dotBits r x (cs.getD j 0) = true)).card ∧
      ∀ k < cs.length,
        ws.getD k 0 ≤ acc + ((Finset.range k).filter (fun j => dotBits r x (cs.getD j 0) = true)).card
  | [], [], acc, h => by
    simp only [checkColsAux, decide_eq_true_eq] at h
    exact ⟨by simpa using h, fun k hk => by simp at hk⟩
  | [], _ :: _, _, h => by simp [checkColsAux] at h
  | _ :: _, [], _, h => by simp [checkColsAux] at h
  | c :: cs, w :: ws, acc, h => by
    simp only [checkColsAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hw, htail⟩
    have ih := checkColsAux_spec r x fullW cs ws (acc + if dotBits r x c then 1 else 0) htail
    have hshift : ∀ m,
        ((Finset.range (m + 1)).filter (fun j => dotBits r x ((c :: cs).getD j 0) = true)).card =
          (if dotBits r x c then 1 else 0) +
          ((Finset.range m).filter (fun j => dotBits r x (cs.getD j 0) = true)).card := by
      intro m
      have hm : m + 1 = 1 + m := by omega
      rw [hm, card_range_filter_add]
      have h0 :
          ((Finset.range 1).filter (fun j => dotBits r x ((c :: cs).getD j 0) = true)).card =
            if dotBits r x c then 1 else 0 := by
        rw [Finset.range_one, Finset.filter_singleton]
        have hget : (c :: cs).getD 0 0 = c := rfl
        rw [hget]
        cases hc : dotBits r x c <;> simp
      have h1 :
          ((Finset.range m).filter (fun j => dotBits r x ((c :: cs).getD (1 + j) 0) = true)).card =
            ((Finset.range m).filter (fun j => dotBits r x (cs.getD j 0) = true)).card := by
        congr 1
        ext j
        have : (1 + j) = j + 1 := by omega
        simp [this]
      rw [h0, h1]
    constructor
    · rw [List.length_cons, hshift cs.length]
      linarith [ih.1]
    · intro k hk
      cases k with
      | zero =>
        simpa using hw
      | succ m =>
        rw [List.length_cons] at hk
        rw [hshift m]
        have hm := ih.2 m (by omega)
        simp only [List.getD_cons_succ]
        linarith

private def checkAllX (r fullW : ℕ) (cols remW : List ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 => checkColsAux r (x + 1) fullW cols remW 0 && checkAllX r fullW cols remW x

private lemma checkAllX_spec (r fullW : ℕ) (cols remW : List ℕ) :
    ∀ (M : ℕ), checkAllX r fullW cols remW M = true →
      ∀ x, 1 ≤ x → x ≤ M → checkColsAux r x fullW cols remW 0 = true
  | 0, _, x, hx1, hx0 => by omega
  | M + 1, h, x, hx1, hxM => by
    simp only [checkAllX, Bool.and_eq_true] at h
    by_cases hxeq : x = M + 1
    · subst hxeq
      exact h.1
    · exact checkAllX_spec r fullW cols remW M h.2 x hx1 (by omega)

private lemma cyclic_linear_code_bound {r L fullW n d : ℕ}
    (hL : 0 < L) (hd : 1 ≤ d)
    (cols remW : List ℕ) (hcols : cols.length = L)
    (hcheck : checkAllX r fullW cols remW (2 ^ r - 1) = true)
    (hdist : d ≤ fullW * (n / L) + remW.getD (n % L) 0) :
    2 ^ r ≤ A n d := by
  let code : Fin (2 ^ r) → (Fin n → Bool) :=
    fun x j => dotBits r x.val (cols.getD (j.val % L) 0)
  have hbound := le_A_of_dist_pos (n := n) (d := d) (ι := Fin (2 ^ r)) hd code ?_
  · simpa using hbound
  · intro x y hxy
    let z := x.val ^^^ y.val
    have hz_lt : z < 2 ^ r := Nat.xor_lt_two_pow x.isLt y.isLt
    have hz_ne : z ≠ 0 := fun h0 => hxy (Fin.ext (eq_of_xor_eq_zero h0))
    have hzx : checkColsAux r z fullW cols remW 0 = true :=
      checkAllX_spec r fullW cols remW (2 ^ r - 1) hcheck z (by omega) (by omega)
    have hspec := checkColsAux_spec r z fullW cols remW 0 hzx
    have hfull : fullW ≤
        ((Finset.range L).filter (fun j => dotBits r z (cols.getD j 0) = true)).card := by
      simpa [hcols] using hspec.1
    have hrem : remW.getD (n % L) 0 ≤
        ((Finset.range (n % L)).filter (fun j => dotBits r z (cols.getD j 0) = true)).card := by
      have := hspec.2 (n % L) (by rw [hcols]; exact Nat.mod_lt n hL)
      simpa using this
    have hdist_eq : hammingDist (code x) (code y) =
        (Finset.univ.filter (fun j : Fin n => dotBits r z (cols.getD (j.val % L) 0) = true)).card := by
      unfold hammingDist
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, code, z, dotBits_xor]
      cases dotBits r x.val (cols.getD (j.val % L) 0) <;>
        cases dotBits r y.val (cols.getD (j.val % L) 0) <;> simp
    rw [hdist_eq, card_fin_filter_mod (fun k => dotBits r z (cols.getD k 0)) hL n]
    have hmul : fullW * (n / L) ≤
        (n / L) * ((Finset.range L).filter (fun j => dotBits r z (cols.getD j 0) = true)).card := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (n / L) hfull
    omega

def fano7Dist (n : ℕ) : ℕ :=
  4 * (n / 7) + [0, 0, 0, 1, 2, 2, 3].getD (n % 7) 0

private lemma fano7_check :
    checkAllX 3 4 [1, 2, 4, 7, 3, 6, 5] [0, 0, 0, 1, 2, 2, 3] 7 = true := by
  decide

theorem eight_le_A_of_fano7 {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ fano7Dist n) : 8 ≤ A n d := by
  have h8 := cyclic_linear_code_bound (r := 3) (L := 7) (fullW := 4) (n := n) (d := d)
    (by omega) hd [1, 2, 4, 7, 3, 6, 5] [0, 0, 0, 1, 2, 2, 3] rfl fano7_check h
  simpa using h8

def simplex15Dist (n : ℕ) : ℕ :=
  max (8 * (n / 15) + [0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7].getD (n % 15) 0)
      (8 * (n / 15) + [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7].getD (n % 15) 0)

private lemma simplex15_check1 :
    checkAllX 4 8
      [1, 2, 4, 8, 15, 3, 5, 9, 14, 6, 10, 13, 7, 11, 12]
      [0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7] 15 = true := by
  decide

private lemma simplex15_check2 :
    checkAllX 4 8
      [1, 2, 4, 8, 7, 11, 13, 14, 3, 5, 6, 9, 10, 12, 15]
      [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7] 15 = true := by
  decide

theorem sixteen_le_A_of_simplex15 {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ simplex15Dist n) :
    16 ≤ A n d := by
  unfold simplex15Dist at h
  rcases le_max_iff.mp h with h1 | h2
  · have h16 := cyclic_linear_code_bound (r := 4) (L := 15) (fullW := 8) (n := n) (d := d)
      (by omega) hd
      [1, 2, 4, 8, 15, 3, 5, 9, 14, 6, 10, 13, 7, 11, 12]
      [0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7] rfl simplex15_check1 h1
    simpa using h16
  · have h16 := cyclic_linear_code_bound (r := 4) (L := 15) (fullW := 8) (n := n) (d := d)
      (by omega) hd
      [1, 2, 4, 8, 7, 11, 13, 14, 3, 5, 6, 9, 10, 12, 15]
      [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7] rfl simplex15_check2 h2
    simpa using h16

def simplex31Dist (n : ℕ) : ℕ :=
  16 * (n / 31) +
    [0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 5, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 12, 12, 13, 14, 14, 15].getD (n % 31) 0

private lemma simplex31_check :
    checkAllX 5 16
      [1, 2, 4, 8, 16, 31, 11, 6, 26, 23, 19, 29, 20, 13, 24, 14, 15, 10, 3, 17, 22, 18, 21, 9, 12, 30, 5, 25, 7, 27, 28]
      [0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 5, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 12, 12, 13, 14, 14, 15] 31 = true := by
  decide

theorem thirtytwo_le_A_of_simplex31 {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ simplex31Dist n) :
    32 ≤ A n d := by
  have h32 := cyclic_linear_code_bound (r := 5) (L := 31) (fullW := 16) (n := n) (d := d)
    (by omega) hd
    [1, 2, 4, 8, 16, 31, 11, 6, 26, 23, 19, 29, 20, 13, 24, 14, 15, 10, 3, 17, 22, 18, 21, 9, 12, 30, 5, 25, 7, 27, 28]
    [0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 5, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 12, 12, 13, 14, 14, 15]
    rfl simplex31_check h
  simpa using h32

def simplex63Dist (n : ℕ) : ℕ :=
  32 * (n / 63) +
    [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 24, 24, 25, 26, 26, 26, 27, 28, 28, 29, 30, 30, 31].getD (n % 63) 0

private lemma simplex63_check :
    checkAllX 6 32
      [1, 2, 4, 8, 16, 32, 63, 23, 60, 49, 26, 45, 7, 52, 30, 50, 21, 27, 57, 19, 29, 43, 61, 51, 37, 11, 40, 55, 9, 24, 14, 38, 48, 33, 31, 12, 34, 15, 6, 5, 28, 59, 22, 47, 58, 25, 10, 41, 44, 56, 20, 62, 42, 13, 46, 35, 53, 3, 17, 39, 54, 18, 36]
      [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 24, 24, 25, 26, 26, 26, 27, 28, 28, 29, 30, 30, 31] 63 = true := by
  decide

theorem sixtyfour_le_A_of_simplex63 {n d : ℕ} (hd : 1 ≤ d) (h : d ≤ simplex63Dist n) :
    64 ≤ A n d := by
  have h64 := cyclic_linear_code_bound (r := 6) (L := 63) (fullW := 32) (n := n) (d := d)
    (by omega) hd
    [1, 2, 4, 8, 16, 32, 63, 23, 60, 49, 26, 45, 7, 52, 30, 50, 21, 27, 57, 19, 29, 43, 61, 51, 37, 11, 40, 55, 9, 24, 14, 38, 48, 33, 31, 12, 34, 15, 6, 5, 28, 59, 22, 47, 58, 25, 10, 41, 44, 56, 20, 62, 42, 13, 46, 35, 53, 3, 17, 39, 54, 18, 36]
    [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 24, 24, 25, 26, 26, 26, 27, 28, 28, 29, 30, 30, 31]
    rfl simplex63_check h
  simpa using h64

def rm1Dist (r n : ℕ) : ℕ :=
  (n / 2 ^ r) * 2 ^ (r - 1) + (n % 2 ^ r - 2 ^ (r - 1))

private lemma exists_testBit_true {r a : ℕ} (ha0 : a ≠ 0) (ha : a < 2 ^ r) :
    ∃ i < r, a.testBit i = true := by
  by_contra hnone
  push Not at hnone
  apply ha0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < r
  · exact Bool.eq_false_iff.mpr (hnone i hi)
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma rm1_block_balance {r : ℕ} (hr : 1 ≤ r) (b : Bool) (a : ℕ) (ha : a < 2 ^ r)
    (hne : ¬(b = false ∧ a = 0)) :
    2 ^ (r - 1) ≤ ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = true)).card ∧
    ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card ≤ 2 ^ (r - 1) := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
  have htot :
      ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = true)).card +
      ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card = 2 ^ r := by
    have := card_filter_add_not (Finset.range (2 ^ r)) (fun k => xor b (dotBits r a k) = true)
    simpa [Bool.not_eq_true] using this
  by_cases ha0 : a = 0
  · subst ha0
    have hb : b = true := by
      cases b with
      | false => exact absurd ⟨rfl, rfl⟩ hne
      | true => rfl
    subst hb
    have hall : ((Finset.range (2 ^ r)).filter (fun k => xor true (dotBits r 0 k) = true)).card = 2 ^ r := by
      simp [dotBits_zero_left]
    omega
  · rcases exists_testBit_true ha0 ha with ⟨i, hi, hbit⟩
    have hpow : 2 ^ i < 2 ^ r := Nat.pow_lt_pow_right (by omega) hi
    have hflip : ∀ k, xor b (dotBits r a (k ^^^ 2 ^ i)) = !(xor b (dotBits r a k)) := by
      intro k
      rw [dotBits_comm r a (k ^^^ 2 ^ i), dotBits_xor, dotBits_comm r k a, dotBits_comm r (2 ^ i) a,
        dotBits_two_pow hi a, hbit]
      cases b <;> cases dotBits r a k <;> rfl
    have heq :
        ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = true)).card =
        ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card := by
      refine Finset.card_bij (fun k _ => k ^^^ 2 ^ i) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨Nat.xor_lt_two_pow hk.1 hpow, by rw [hflip, hk.2]; rfl⟩
      · intro k1 _ k2 _ h12
        have := congrArg (fun t => t ^^^ 2 ^ i) h12
        simpa [Nat.xor_assoc] using this
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨k ^^^ 2 ^ i, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.xor_lt_two_pow hk.1 hpow, by rw [hflip, hk.2]; rfl⟩
    omega

theorem rm1_le_A {r n d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (h : d ≤ rm1Dist r n) :
    2 ^ (r + 1) ≤ A n d := by
  let code : Bool × Fin (2 ^ r) → (Fin n → Bool) :=
    fun ba j => xor ba.1 (dotBits r ba.2.val (j.val % 2 ^ r))
  have hcard : Fintype.card (Bool × Fin (2 ^ r)) = 2 ^ (r + 1) := by
    simp [pow_succ, mul_comm]
  rw [← hcard]
  refine le_A_of_dist_pos hd code ?_
  rintro ⟨b1, a1⟩ ⟨b2, a2⟩ hne
  let b := xor b1 b2
  let a := a1.val ^^^ a2.val
  have ha_lt : a < 2 ^ r := Nat.xor_lt_two_pow a1.isLt a2.isLt
  have hba_ne : ¬(b = false ∧ a = 0) := by
    rintro ⟨hb0, ha0⟩
    apply hne
    have hb_eq : b1 = b2 := by
      cases b1 <;> cases b2 <;> simp [b] at hb0 ⊢
    have ha_eq : a1 = a2 := Fin.ext (eq_of_xor_eq_zero ha0)
    rw [hb_eq, ha_eq]
  have hbal := rm1_block_balance hr b a ha_lt hba_ne
  have hdist_eq : hammingDist (code (b1, a1)) (code (b2, a2)) =
      (Finset.univ.filter (fun j : Fin n => xor b (dotBits r a (j.val % 2 ^ r)) = true)).card := by
    unfold hammingDist
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, code, b, a, dotBits_xor]
    cases b1 <;> cases b2 <;>
      cases dotBits r a1.val (j.val % 2 ^ r) <;>
      cases dotBits r a2.val (j.val % 2 ^ r) <;> simp
  have hL : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  rw [hdist_eq, card_fin_filter_mod (fun k => xor b (dotBits r a k)) hL n]
  have hrem_tot :
      ((Finset.range (n % 2 ^ r)).filter (fun k => xor b (dotBits r a k) = true)).card +
      ((Finset.range (n % 2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card =
        n % 2 ^ r := by
    have := card_filter_add_not (Finset.range (n % 2 ^ r)) (fun k => xor b (dotBits r a k) = true)
    simpa [Bool.not_eq_true] using this
  have hrem_false_le :
      ((Finset.range (n % 2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card ≤
        ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = false)).card := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    exact Finset.range_mono (Nat.mod_lt n hL).le
  have hfull_le : (n / 2 ^ r) * 2 ^ (r - 1) ≤
      (n / 2 ^ r) * ((Finset.range (2 ^ r)).filter (fun k => xor b (dotBits r a k) = true)).card :=
    Nat.mul_le_mul_left (n / 2 ^ r) hbal.1
  unfold rm1Dist at h
  omega

/-! ### Part 3: Varshamov bound, Pure-N Chernoff, 4 Linear Rules, Real Chernoff -/

private def vecZero {r : ℕ} : Fin r → Bool := fun _ => false

private def vecXor {r : ℕ} (u v : Fin r → Bool) : Fin r → Bool :=
  fun i => xor (u i) (v i)

private def subsetXor {m r : ℕ} (h : Fin m → (Fin r → Bool)) (S : Finset (Fin m)) : Fin r → Bool :=
  fun i => decide ((S.filter (fun j => h j i = true)).card % 2 = 1)

private lemma subsetXor_insert {m r : ℕ} (h : Fin m → (Fin r → Bool))
    {a : Fin m} {S : Finset (Fin m)} (ha : a ∉ S) :
    subsetXor h (insert a S) = vecXor (h a) (subsetXor h S) := by
  funext i
  simp only [subsetXor, vecXor, Finset.filter_insert]
  cases hval : h a i
  · simp
  · simp only [ite_true]
    rw [Finset.card_insert_of_notMem (fun hmem => ha (Finset.mem_filter.mp hmem).1)]
    cases hmod : decide ((S.filter (fun j => h j i = true)).card % 2 = 1) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hmod ⊢ <;>
      simp <;> omega

private lemma vecXor_eq_zero_iff {r : ℕ} (u v : Fin r → Bool) :
    vecXor u v = vecZero ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [vecXor, vecZero] at hi
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  · rintro rfl
    funext i
    simp [vecXor, vecZero]

private lemma card_subsets_le (m t : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m))).filter (fun T => T.card ≤ t)).card =
      hammingVol m t := by
  unfold hammingVol
  have hpart :
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun T => T.card ≤ t)) =
      (Finset.range (t + 1)).biUnion (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hT
      exact ⟨T.card, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint ((Finset.univ : Finset (Fin m)).powersetCard i)
      ((Finset.univ : Finset (Fin m)).powersetCard j)
    rw [Finset.disjoint_left]
    intro T hTi hTj
    simp only [Finset.mem_powersetCard] at hTi hTj
    exact hij (hTi.2.symm.trans hTj.2)

private lemma hammingVol_mono_left {m1 m2 t : ℕ} (h : m1 ≤ m2) :
    hammingVol m1 t ≤ hammingVol m2 t := by
  unfold hammingVol
  exact Finset.sum_le_sum (fun j _ => Nat.choose_le_choose j h)

private lemma exists_good_columns {n d r : ℕ} (hd : 2 ≤ d)
    (hV : hammingVol (n - 1) (d - 2) < 2 ^ r) :
    ∀ m ≤ n, ∃ h : Fin m → (Fin r → Bool),
      ∀ S : Finset (Fin m), 1 ≤ S.card → S.card ≤ d - 1 → subsetXor h S ≠ vecZero := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun S hS1 _ => ?_⟩
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst this
    simp at hS1
  | succ k ih =>
    intro hkn
    rcases ih (by omega) with ⟨h, hh⟩
    let bad : Finset (Fin r → Bool) :=
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ d - 2)).image (subsetXor h)
    have hbad_lt : bad.card < Fintype.card (Fin r → Bool) := by
      calc bad.card
          ≤ ((Finset.univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ d - 2)).card :=
            Finset.card_image_le
        _ = hammingVol k (d - 2) := card_subsets_le k (d - 2)
        _ ≤ hammingVol (n - 1) (d - 2) := hammingVol_mono_left (by omega)
        _ < 2 ^ r := hV
        _ = Fintype.card (Fin r → Bool) := by simp
    have hbad_ne : bad ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ] at hbad_lt
      exact lt_irrefl _ hbad_lt
    obtain ⟨v, hv⟩ : ∃ v : Fin r → Bool, v ∉ bad := by
      by_contra hall
      push Not at hall
      apply hbad_ne
      ext x
      simp [hall x]
    let h' : Fin (k + 1) → (Fin r → Bool) := Fin.cons v h
    refine ⟨h', fun S hS1 hSd => ?_⟩
    let T : Finset (Fin k) := Finset.univ.filter (fun j => j.succ ∈ S)
    have hTmap : ∀ i,
        ((T.map ⟨Fin.succ, Fin.succ_injective k⟩).filter (fun j => h' j i = true)).card =
        (T.filter (fun j => h j i = true)).card := by
      intro i
      rw [Finset.filter_map, Finset.card_map]
      congr 1
    have hTxor : subsetXor h' (T.map ⟨Fin.succ, Fin.succ_injective k⟩) = subsetXor h T := by
      funext i
      simp [subsetXor, hTmap i]
    by_cases h0 : (0 : Fin (k + 1)) ∈ S
    · have hS_eq : S = insert 0 (T.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext j
        cases j using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [T]
      have h0_not : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp
      have hTcard : T.card ≤ d - 2 := by
        have hSc : S.card = T.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem h0_not, Finset.card_map]
        omega
      rw [hS_eq, subsetXor_insert h' h0_not, hTxor]
      intro hzero
      have hveq : v = subsetXor h T :=
        (vecXor_eq_zero_iff v (subsetXor h T)).mp (by simpa [h'] using hzero)
      apply hv
      rw [hveq]
      exact Finset.mem_image.mpr ⟨T, by simp [hTcard], rfl⟩
    · have hS_eq : S = T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext j
        cases j using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [T]
      have hTcard : T.card = S.card := by
        rw [hS_eq, Finset.card_map]
      rw [hS_eq, hTxor]
      exact hh T (by omega) (by omega)

private lemma syndrome_diff {n r : ℕ} (h : Fin n → (Fin r → Bool))
    (x y : Fin n → Bool)
    (hsym : subsetXor h (Finset.univ.filter (fun j => x j = true)) =
            subsetXor h (Finset.univ.filter (fun j => y j = true))) :
    subsetXor h (Finset.univ.filter (fun j => x j ≠ y j)) = vecZero := by
  funext i
  have hi := congrFun hsym i
  simp only [subsetXor, vecZero] at hi ⊢
  let A := Finset.univ.filter (fun j : Fin n => x j = true ∧ h j i = true)
  let B := Finset.univ.filter (fun j : Fin n => y j = true ∧ h j i = true)
  let D := Finset.univ.filter (fun j : Fin n => x j ≠ y j ∧ h j i = true)
  have hA : (Finset.univ.filter (fun j => x j = true)).filter (fun j => h j i = true) = A := by
    ext j; simp [A]
  have hB : (Finset.univ.filter (fun j => y j = true)).filter (fun j => h j i = true) = B := by
    ext j; simp [B]
  have hD : (Finset.univ.filter (fun j => x j ≠ y j)).filter (fun j => h j i = true) = D := by
    ext j; simp [D]
  rw [hA, hB] at hi
  rw [hD]
  have hcard : A.card + B.card = D.card + 2 * (A ∩ B).card := by
    have hdisj : Disjoint D (A ∩ B) := by
      rw [Finset.disjoint_left]
      intro j hjD hjAB
      simp only [D, A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hjD hjAB
      exact hjD.1 (hjAB.1.1.trans hjAB.2.1.symm)
    have hunion : D ∪ (A ∩ B) = A ∪ B := by
      ext j
      simp only [D, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x j <;> cases y j <;> cases h j i <;> simp
    have h1 := Finset.card_union_add_card_inter A B
    rw [← hunion, Finset.card_union_of_disjoint hdisj] at h1
    omega
  have hpar : A.card % 2 = B.card % 2 := by
    have hiff : A.card % 2 = 1 ↔ B.card % 2 = 1 := by
      simpa [decide_eq_decide] using hi
    omega
  simp only [decide_eq_false_iff_not]
  omega

theorem varshamov_bound {n d r : ℕ} (hd : 2 ≤ d) (hrn : r ≤ n)
    (hV : hammingVol (n - 1) (d - 2) < 2 ^ r) : 2 ^ (n - r) ≤ A n d := by
  rcases exists_good_columns hd hV n le_rfl with ⟨h, hh⟩
  let S : (Fin n → Bool) → (Fin r → Bool) :=
    fun x => subsetXor h (Finset.univ.filter (fun j => x j = true))
  have hsum :
      ∑ y : Fin r → Bool, (Finset.univ.filter (fun x : Fin n → Bool => S x = y)).card = 2 ^ n := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := S) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp
  have hex : ∃ y : Fin r → Bool,
      2 ^ (n - r) ≤ (Finset.univ.filter (fun x : Fin n → Bool => S x = y)).card := by
    by_contra hnone
    push Not at hnone
    have hlt :
        ∑ y : Fin r → Bool, (Finset.univ.filter (fun x : Fin n → Bool => S x = y)).card <
        ∑ _y : Fin r → Bool, 2 ^ (n - r) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hnone y)
    have hrhs : ∑ _y : Fin r → Bool, 2 ^ (n - r) = 2 ^ n := by
      simp [← pow_add, Nat.add_sub_of_le hrn]
    omega
  rcases hex with ⟨y, hy⟩
  refine le_A_of_finset (Finset.univ.filter (fun x : Fin n → Bool => S x = y)) hy ?_
  intro x hx x' hx' hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
  have hzero := syndrome_diff h x x' (hx.trans hx'.symm)
  have hpos : 1 ≤ (Finset.univ.filter (fun j : Fin n => x j ≠ x' j)).card :=
    Nat.succ_le_of_lt (hammingDist_pos.mpr hne)
  by_contra hlt
  push Not at hlt
  have hlt' : (Finset.univ.filter (fun j : Fin n => x j ≠ x' j)).card < d := hlt
  exact hh (Finset.univ.filter (fun j : Fin n => x j ≠ x' j)) hpos (by omega) hzero

theorem chernoff_nat {a b m r : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) (hrm : r ≤ m) :
    a ^ (m - r) * b ^ r * hammingVol m r ≤ (a + b) ^ m := by
  have _ := hb
  unfold hammingVol
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range (r + 1), a ^ (m - r) * b ^ r * m.choose j
      ≤ ∑ j ∈ Finset.range (r + 1), a ^ (m - j) * b ^ j * m.choose j := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hstep : a ^ (m - r) * b ^ r ≤ a ^ (m - j) * b ^ j := by
          have hb_split : b ^ r = b ^ j * b ^ (r - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjr]
          have ha_split : a ^ (m - j) = a ^ (m - r) * a ^ (r - j) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hb_split, ha_split]
          calc a ^ (m - r) * (b ^ j * b ^ (r - j))
              = (a ^ (m - r) * b ^ j) * b ^ (r - j) := by ring
            _ ≤ (a ^ (m - r) * b ^ j) * a ^ (r - j) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
            _ = a ^ (m - r) * a ^ (r - j) * b ^ j := by ring
        exact Nat.mul_le_mul_right _ hstep
    _ ≤ ∑ j ∈ Finset.range (m + 1), a ^ (m - j) * b ^ j * m.choose j := by
        refine Finset.sum_le_sum_of_subset ?_
        exact Finset.range_mono (Nat.succ_le_succ hrm)
    _ = (a + b) ^ m := by
        rw [add_comm a b, add_pow]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp only [Nat.cast_id]
        ring

private lemma varshamov_linear_rule {n g k a b c1 c2 : ℕ}
    (hn : 2 ≤ n) (hg : 2 ≤ g) (hng : g - 2 ≤ n - 1) (hk : k ≤ n)
    (hb : 1 ≤ b) (hab : b ≤ a)
    (h1 : (a + b) ^ 100 < 2 ^ c1 * a ^ 100)
    (h2 : a ^ 100 ≤ 2 ^ c2 * b ^ 100)
    (hlin : c1 * (n - 1) + c2 * (g - 2) ≤ 100 * (n - k)) :
    2 ^ k ≤ A n g := by
  set m := n - 1
  set s := g - 2
  set r := n - k
  have hm_pos : 1 ≤ m := by omega
  have hch := chernoff_nat hb hab hng
  have hpow100 :
      a ^ (100 * (m - s)) * b ^ (100 * s) * (hammingVol m s) ^ 100 ≤ ((a + b) ^ 100) ^ m := by
    have := Nat.pow_le_pow_left hch 100
    calc a ^ (100 * (m - s)) * b ^ (100 * s) * (hammingVol m s) ^ 100
        = (a ^ (m - s) * b ^ s * hammingVol m s) ^ 100 := by
          simp only [mul_pow, ← pow_mul, mul_comm]
      _ ≤ ((a + b) ^ m) ^ 100 := this
      _ = ((a + b) ^ 100) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hlt1 : ((a + b) ^ 100) ^ m < 2 ^ (c1 * m) * a ^ (100 * m) := by
    calc ((a + b) ^ 100) ^ m
        < (2 ^ c1 * a ^ 100) ^ m := Nat.pow_lt_pow_left h1 (by omega)
      _ = 2 ^ (c1 * m) * a ^ (100 * m) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hle2 : 2 ^ (c1 * m) * a ^ (100 * m) ≤
      a ^ (100 * (m - s)) * b ^ (100 * s) * 2 ^ (c1 * m + c2 * s) := by
    have hm_split : 100 * m = 100 * (m - s) + 100 * s := by omega
    have hpow2 : a ^ (100 * s) ≤ 2 ^ (c2 * s) * b ^ (100 * s) := by
      calc a ^ (100 * s) = (a ^ 100) ^ s := by rw [pow_mul]
        _ ≤ (2 ^ c2 * b ^ 100) ^ s := Nat.pow_le_pow_left h2 s
        _ = 2 ^ (c2 * s) * b ^ (100 * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    calc 2 ^ (c1 * m) * a ^ (100 * m)
        = 2 ^ (c1 * m) * (a ^ (100 * (m - s)) * a ^ (100 * s)) := by rw [hm_split, pow_add]
      _ ≤ 2 ^ (c1 * m) * (a ^ (100 * (m - s)) * (2 ^ (c2 * s) * b ^ (100 * s))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      _ = a ^ (100 * (m - s)) * b ^ (100 * s) * 2 ^ (c1 * m + c2 * s) := by
          rw [pow_add]; ring
  have hle3 : a ^ (100 * (m - s)) * b ^ (100 * s) * 2 ^ (c1 * m + c2 * s) ≤
      a ^ (100 * (m - s)) * b ^ (100 * s) * (2 ^ r) ^ 100 := by
    rw [← pow_mul, mul_comm r 100]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hlin)
  have hstrict :
      a ^ (100 * (m - s)) * b ^ (100 * s) * (hammingVol m s) ^ 100 <
      a ^ (100 * (m - s)) * b ^ (100 * s) * (2 ^ r) ^ 100 :=
    lt_of_le_of_lt hpow100 (lt_of_lt_of_le hlt1 (le_trans hle2 hle3))
  have hvol100 : (hammingVol m s) ^ 100 < (2 ^ r) ^ 100 :=
    Nat.lt_of_mul_lt_mul_left hstrict
  have hV : hammingVol m s < 2 ^ r := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge 100) hvol100
  have hvar := varshamov_bound (n := n) (d := g) (r := r) hg (Nat.sub_le n k) hV
  have hnr : n - r = k := by omega
  rwa [hnr] at hvar

theorem varshamov_rule_3_2 {n g k : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ g) (hng : g - 2 ≤ n - 1)
    (hk : k ≤ n) (h : 100 * k + 59 * g ≤ 26 * n + 192) : 2 ^ k ≤ A n g :=
  varshamov_linear_rule (a := 3) (b := 2) (c1 := 74) (c2 := 59)
    hn hg hng hk (by omega) (by omega) (by norm_num) (by norm_num) (by omega)

theorem varshamov_rule_2_1 {n g k : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ g) (hng : g - 2 ≤ n - 1)
    (hk : k ≤ n) (h : 100 * k + 100 * g ≤ 41 * n + 259) : 2 ^ k ≤ A n g :=
  varshamov_linear_rule (a := 2) (b := 1) (c1 := 59) (c2 := 100)
    hn hg hng hk (by omega) (by omega) (by norm_num) (by norm_num) (by omega)

theorem varshamov_rule_3_1 {n g k : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ g) (hng : g - 2 ≤ n - 1)
    (hk : k ≤ n) (h : 100 * k + 159 * g ≤ 58 * n + 360) : 2 ^ k ≤ A n g :=
  varshamov_linear_rule (a := 3) (b := 1) (c1 := 42) (c2 := 159)
    hn hg hng hk (by omega) (by omega) (by norm_num) (by norm_num) (by omega)

theorem varshamov_rule_5_1 {n g k : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ g) (hng : g - 2 ≤ n - 1)
    (hk : k ≤ n) (h : 100 * k + 233 * g ≤ 73 * n + 493) : 2 ^ k ≤ A n g :=
  varshamov_linear_rule (a := 5) (b := 1) (c1 := 27) (c2 := 233)
    hn hg hng hk (by omega) (by omega) (by norm_num) (by norm_num) (by omega)

theorem hammingVol_lt_exp_bound {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (hammingVol m r : ℝ) < ((272 : ℝ) / 100 * (m : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases h2r : m < 2 * r
  · have hvol_le : hammingVol m r ≤ 2 ^ m := by
      unfold hammingVol
      calc ∑ j ∈ Finset.range (r + 1), m.choose j
          ≤ ∑ j ∈ Finset.range (m + 1), m.choose j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrm))
        _ = 2 ^ m := Nat.sum_range_choose m
    have hvol_real : (hammingVol m r : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hvol_le
    let x : ℝ := (m : ℝ) / (r : ℝ)
    let t : ℝ := x - 1
    have hx_ge : 1 ≤ x := by
      rw [one_le_div hr_pos]
      exact_mod_cast hrm
    have hx_le : x ≤ 2 := by
      rw [div_le_iff₀ hr_pos]
      exact_mod_cast (by omega : m ≤ 2 * r)
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have h2t : (2 : ℝ) ^ t ≤ 1 + t := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
        (sub_nonneg.mpr ht1) ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      linarith
    have h2x : (2 : ℝ) ^ x < (272 : ℝ) / 100 * x := by
      have hx_eq : x = 1 + t := by ring
      have h2x_le : (2 : ℝ) ^ x ≤ 2 * x := by
        rw [hx_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        linarith
      linarith
    have h2m : (2 : ℝ) ^ m = ((2 : ℝ) ^ x) ^ r := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ x) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hxr : x * (r : ℝ) = (m : ℝ) := div_mul_cancel₀ (m : ℝ) (ne_of_gt hr_pos)
      rw [hxr, Real.rpow_natCast]
    have hpow_lt : ((2 : ℝ) ^ x) ^ r < ((272 : ℝ) / 100 * x) ^ r := by
      exact pow_lt_pow_left₀ h2x (Real.rpow_nonneg (by norm_num) x) (by omega)
    have hrewrite : (272 : ℝ) / 100 * (m : ℝ) / (r : ℝ) = (272 : ℝ) / 100 * x := by
      simp [x, mul_div_assoc]
    rw [hrewrite]
    linarith [hvol_real, h2m, hpow_lt]
  · push Not at h2r
    have hab : r ≤ m - r := by omega
    have hch := chernoff_nat hr hab hrm
    have hch_real :
        ((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r * (hammingVol m r : ℝ) ≤ (m : ℝ) ^ m := by
      have hadd : (m - r) + r = m := Nat.sub_add_cancel hrm
      rw [hadd] at hch
      exact_mod_cast hch
    have hmr_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) ^ (m - r) * (r : ℝ) ^ r := by positivity
    have hdiv :
        (hammingVol m r : ℝ) ≤
          ((m : ℝ) / (r : ℝ)) ^ r * ((m : ℝ) / ((m - r : ℕ) : ℝ)) ^ (m - r) := by
      rw [div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
      have hm_split : (m : ℝ) ^ m = (m : ℝ) ^ r * (m : ℝ) ^ (m - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrm]
      linarith [hch_real, hm_split]
    have hfrac : (m : ℝ) / ((m - r : ℕ) : ℝ) = (r : ℝ) / ((m - r : ℕ) : ℝ) + 1 := by
      have hm_eq : (m : ℝ) = (r : ℝ) + ((m - r : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hrm).symm
      rw [hm_eq, add_div, div_self (ne_of_gt hmr_pos)]
    have hexp_le : ((m : ℝ) / ((m - r : ℕ) : ℝ)) ^ (m - r) ≤ (Real.exp 1) ^ r := by
      rw [hfrac]
      calc ((r : ℝ) / ((m - r : ℕ) : ℝ) + 1) ^ (m - r)
          ≤ (Real.exp ((r : ℝ) / ((m - r : ℕ) : ℝ))) ^ (m - r) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) (m - r)
        _ = Real.exp (((m - r : ℕ) : ℝ) * ((r : ℝ) / ((m - r : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (r : ℝ) := by
            rw [mul_div_cancel₀ _ (ne_of_gt hmr_pos)]
        _ = (Real.exp 1) ^ r := by
            rw [← Real.exp_nat_mul, mul_one]
    have hexp1 : Real.exp 1 < (272 : ℝ) / 100 := by
      linarith [Real.exp_one_lt_d9]
    have hprod_lt :
        (Real.exp 1 * ((m : ℝ) / (r : ℝ))) ^ r < ((272 : ℝ) / 100 * (m : ℝ) / (r : ℝ)) ^ r := by
      have hbase : Real.exp 1 * ((m : ℝ) / (r : ℝ)) < (272 : ℝ) / 100 * (m : ℝ) / (r : ℝ) := by
        rw [mul_div_assoc]
        exact mul_lt_mul_of_pos_right hexp1 (div_pos hm_pos hr_pos)
      exact pow_lt_pow_left₀ hbase (by positivity) (by omega)
    calc (hammingVol m r : ℝ)
        ≤ ((m : ℝ) / (r : ℝ)) ^ r * ((m : ℝ) / ((m - r : ℕ) : ℝ)) ^ (m - r) := hdiv
      _ ≤ ((m : ℝ) / (r : ℝ)) ^ r * (Real.exp 1) ^ r :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (Real.exp 1 * ((m : ℝ) / (r : ℝ))) ^ r := by rw [mul_pow, mul_comm]
      _ < ((272 : ℝ) / 100 * (m : ℝ) / (r : ℝ)) ^ r := hprod_lt

/-! ### Part 4: The 6 tiny explicit code exceptions -/

private def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + popcountN n (x / 2)

private lemma popcountN_eq_card_testBit :
    ∀ (n x : ℕ),
      popcountN n x = (Finset.univ.filter (fun j : Fin n => x.testBit j.val = true)).card
  | 0, x => by simp [popcountN]
  | n + 1, x => by
    rw [popcountN, Fin.card_filter_univ_succ, popcountN_eq_card_testBit n (x / 2)]
    have h0 : x.testBit (0 : Fin (n + 1)).val = decide (x % 2 = 1) := by
      simp [Nat.testBit_zero]
    have htail :
        (Finset.univ.filter (fun j : Fin n => x.testBit j.succ.val = true)).card =
        (Finset.univ.filter (fun j : Fin n => (x / 2).testBit j.val = true)).card := by
      congr 1
      ext j
      simp [Nat.testBit_succ]
    rw [htail, h0]
    by_cases hx : x % 2 = 1 <;> simp [hx, add_comm]

private def xorCombo : List ℕ → ℕ → ℕ
  | [], _ => 0
  | g :: gs, m => (if m % 2 = 1 then g else 0) ^^^ xorCombo gs (m / 2)

private lemma xor_rearr (a1 a2 b1 b2 : ℕ) :
    (a1 ^^^ a2) ^^^ (b1 ^^^ b2) = (a1 ^^^ b1) ^^^ (a2 ^^^ b2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a1.testBit i <;> cases a2.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl

private lemma xorCombo_xor (gs : List ℕ) :
    ∀ m1 m2, xorCombo gs (m1 ^^^ m2) = xorCombo gs m1 ^^^ xorCombo gs m2 := by
  induction gs with
  | nil => intro _ _; simp [xorCombo]
  | cons g gs ih =>
    intro m1 m2
    simp only [xorCombo]
    have hdiv : (m1 ^^^ m2) / 2 = m1 / 2 ^^^ m2 / 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ,
        Nat.testBit_xor]
    have hmod : ((m1 ^^^ m2) % 2 = 1) ↔ ((m1 % 2 = 1) ≠ (m2 % 2 = 1)) := by
      have htb := Nat.testBit_xor m1 m2 0
      simp only [Nat.testBit_zero] at htb
      by_cases h1 : m1 % 2 = 1 <;> by_cases h2 : m2 % 2 = 1 <;> simp_all
    rw [hdiv, ih]
    have hhead :
        (if (m1 ^^^ m2) % 2 = 1 then g else 0) =
        (if m1 % 2 = 1 then g else 0) ^^^ (if m2 % 2 = 1 then g else 0) := by
      by_cases hm1 : m1 % 2 = 1 <;> by_cases hm2 : m2 % 2 = 1
      · have h12 : ¬((m1 ^^^ m2) % 2 = 1) := by rw [hmod]; simp [hm1, hm2]
        simp only [hm1, hm2, h12, ite_true, ite_false, Nat.xor_self]
      · have h12 : (m1 ^^^ m2) % 2 = 1 := by rw [hmod]; simp [hm1, hm2]
        simp only [hm1, hm2, h12, ite_true, ite_false, Nat.xor_zero]
      · have h12 : (m1 ^^^ m2) % 2 = 1 := by rw [hmod]; simp [hm1, hm2]
        simp only [hm1, hm2, h12, ite_true, ite_false, Nat.zero_xor]
      · have h12 : ¬((m1 ^^^ m2) % 2 = 1) := by rw [hmod]; simp [hm1, hm2]
        simp only [hm1, hm2, h12, ite_false, Nat.xor_zero]
    rw [hhead, xor_rearr]

private def checkLinearCodeAux (n d : ℕ) : List ℕ → ℕ → Bool → Bool
  | [], acc, nonempty => !nonempty || decide (d ≤ popcountN n acc)
  | g :: gs, acc, nonempty =>
    checkLinearCodeAux n d gs acc nonempty &&
    checkLinearCodeAux n d gs (acc ^^^ g) true

private lemma checkLinearCodeAux_spec (n d : ℕ) :
    ∀ (gs : List ℕ) (acc : ℕ) (nonempty : Bool),
      checkLinearCodeAux n d gs acc nonempty = true →
      ∀ m < 2 ^ gs.length, (nonempty = true ∨ m ≠ 0) →
        d ≤ popcountN n (acc ^^^ xorCombo gs m)
  | [], acc, nonempty, h, m, hm, hne => by
    simp only [List.length_nil, pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    have hne' : nonempty = true := hne.resolve_right (by omega)
    subst hne'
    simp only [checkLinearCodeAux, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    simpa [xorCombo] using h
  | g :: gs, acc, nonempty, h, m, hm, hne => by
    simp only [checkLinearCodeAux, Bool.and_eq_true] at h
    have hm2 : m / 2 < 2 ^ gs.length := by
      simp only [List.length_cons, pow_succ] at hm
      omega
    by_cases hmod : m % 2 = 1
    · have heq : acc ^^^ xorCombo (g :: gs) m = (acc ^^^ g) ^^^ xorCombo gs (m / 2) := by
        simp [xorCombo, hmod, Nat.xor_assoc]
      rw [heq]
      exact checkLinearCodeAux_spec n d gs (acc ^^^ g) true h.2 (m / 2) hm2 (Or.inl rfl)
    · have heq : acc ^^^ xorCombo (g :: gs) m = acc ^^^ xorCombo gs (m / 2) := by
        simp [xorCombo, hmod]
      rw [heq]
      have hne' : nonempty = true ∨ m / 2 ≠ 0 := by
        rcases hne with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by omega)
      exact checkLinearCodeAux_spec n d gs acc nonempty h.1 (m / 2) hm2 hne'

private lemma linear_code_bound {n d : ℕ} (hd : 1 ≤ d) (gs : List ℕ)
    (hcheck : checkLinearCodeAux n d gs 0 false = true) :
    2 ^ gs.length ≤ A n d := by
  let code : Fin (2 ^ gs.length) → (Fin n → Bool) :=
    fun m j => (xorCombo gs m.val).testBit j.val
  have hbound := le_A_of_dist_pos (n := n) (d := d) (ι := Fin (2 ^ gs.length)) hd code ?_
  · simpa using hbound
  · intro m1 m2 hne
    let z := m1.val ^^^ m2.val
    have hz_lt : z < 2 ^ gs.length := Nat.xor_lt_two_pow m1.isLt m2.isLt
    have hz_ne : z ≠ 0 := fun h0 => hne (Fin.ext (eq_of_xor_eq_zero h0))
    have hpop := checkLinearCodeAux_spec n d gs 0 false hcheck z hz_lt (Or.inr hz_ne)
    simp only [Nat.zero_xor] at hpop
    have hdist_eq : hammingDist (code m1) (code m2) = popcountN n (xorCombo gs z) := by
      rw [popcountN_eq_card_testBit]
      unfold hammingDist
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, code, z, xorCombo_xor, Nat.testBit_xor]
      cases (xorCombo gs m1.val).testBit j.val <;>
        cases (xorCombo gs m2.val).testBit j.val <;> simp
    rw [hdist_eq]
    exact hpop

private lemma check_15_7_5 :
    checkLinearCodeAux 15 5
      [465, 465 <<< 1, 465 <<< 2, 465 <<< 3, 465 <<< 4, 465 <<< 5, 465 <<< 6]
      0 false = true := by
  decide

theorem code_16_7_5 : 2 ^ 7 ≤ A 16 5 := by
  have h15 : 2 ^ 7 ≤ A 15 5 :=
    linear_code_bound (by omega)
      [465, 465 <<< 1, 465 <<< 2, 465 <<< 3, 465 <<< 4, 465 <<< 5, 465 <<< 6] check_15_7_5
  exact le_trans h15 (A_mono_len (by omega))

private lemma check_19_8_7 :
    checkLinearCodeAux 19 7
      [2787, 2787 <<< 1, 2787 <<< 2, 2787 <<< 3, 2787 <<< 4, 2787 <<< 5, 2787 <<< 6, 2787 <<< 7]
      0 false = true := by
  decide

theorem code_19_8_7 : 2 ^ 8 ≤ A 19 7 :=
  linear_code_bound (by omega)
    [2787, 2787 <<< 1, 2787 <<< 2, 2787 <<< 3, 2787 <<< 4, 2787 <<< 5, 2787 <<< 6, 2787 <<< 7]
    check_19_8_7

theorem code_21_7_7 : 2 ^ 7 ≤ A 21 7 :=
  le_trans (by norm_num : 2 ^ 7 ≤ 2 ^ 8) (le_trans code_19_8_7 (A_mono_len (by omega)))

theorem code_23_8_7 : 2 ^ 8 ≤ A 23 7 :=
  le_trans code_19_8_7 (A_mono_len (by omega))

private lemma check_26_7_9 :
    checkLinearCodeAux 26 9
      [(1451733 <<< 0) >>> 1, (1451733 <<< 1) >>> 1, (1451733 <<< 2) >>> 1,
       (1451733 <<< 3) >>> 1, (1451733 <<< 4) >>> 1, (1451733 <<< 5) >>> 1,
       (1451733 <<< 6) >>> 1]
      0 false = true := by
  decide

theorem code_26_7_9 : 2 ^ 7 ≤ A 26 9 :=
  linear_code_bound (by omega)
    [(1451733 <<< 0) >>> 1, (1451733 <<< 1) >>> 1, (1451733 <<< 2) >>> 1,
     (1451733 <<< 3) >>> 1, (1451733 <<< 4) >>> 1, (1451733 <<< 5) >>> 1,
     (1451733 <<< 6) >>> 1]
    check_26_7_9

private lemma check_28_8_9 :
    checkLinearCodeAux 28 9
      [1451733, 1451733 <<< 1, 1451733 <<< 2, 1451733 <<< 3,
       1451733 <<< 4, 1451733 <<< 5, 1451733 <<< 6, 1451733 <<< 7]
      0 false = true := by
  decide

theorem code_28_8_9 : 2 ^ 8 ≤ A 28 9 :=
  linear_code_bound (by omega)
    [1451733, 1451733 <<< 1, 1451733 <<< 2, 1451733 <<< 3,
     1451733 <<< 4, 1451733 <<< 5, 1451733 <<< 6, 1451733 <<< 7]
    check_28_8_9

private lemma check_29_9_9 :
    checkLinearCodeAux 29 9
      [1451733, 1451733 <<< 1, 1451733 <<< 2, 1451733 <<< 3,
       1451733 <<< 4, 1451733 <<< 5, 1451733 <<< 6, 1451733 <<< 7, 1451733 <<< 8]
      0 false = true := by
  decide

theorem code_30_9_9 : 2 ^ 9 ≤ A 30 9 := by
  have h29 : 2 ^ 9 ≤ A 29 9 :=
    linear_code_bound (by omega)
      [1451733, 1451733 <<< 1, 1451733 <<< 2, 1451733 <<< 3,
       1451733 <<< 4, 1451733 <<< 5, 1451733 <<< 6, 1451733 <<< 7, 1451733 <<< 8]
      check_29_9_9
  exact le_trans h29 (A_mono_len (by omega))

private lemma check_28_8_11 :
    checkLinearCodeAux 28 11
      [1100603, 1100603 <<< 1, 1100603 <<< 2, 1100603 <<< 3,
       1100603 <<< 4, 1100603 <<< 5, 1100603 <<< 6, 1100603 <<< 7]
      0 false = true := by
  decide

theorem code_28_8_11 : 2 ^ 8 ≤ A 28 11 :=
  linear_code_bound (by omega)
    [1100603, 1100603 <<< 1, 1100603 <<< 2, 1100603 <<< 3,
     1100603 <<< 4, 1100603 <<< 5, 1100603 <<< 6, 1100603 <<< 7]
    check_28_8_11

theorem code_20_8_8 : 2 ^ 8 ≤ A 20 8 :=
  le_trans code_19_8_7 (even_parity_extension (n := 19) (t := 4) (by omega))

theorem code_29_8_12 : 2 ^ 8 ≤ A 29 12 :=
  le_trans code_28_8_11 (even_parity_extension (n := 28) (t := 6) (by omega))

theorem code_68_8_27 : 2 ^ 8 ≤ A 68 27 :=
  A_add_len_dist code_28_8_11 (A_add_len_dist code_20_8_8 code_20_8_8)

theorem code_69_8_28 : 2 ^ 8 ≤ A 69 28 :=
  A_add_len_dist code_29_8_12 (A_add_len_dist code_20_8_8 code_20_8_8)

theorem code_76_8_30 : 2 ^ 8 ≤ A 76 30 :=
  A_add_len_dist code_29_8_12 (A_add_len_dist code_28_8_11 code_19_8_7)

theorem code_78_8_32 : 2 ^ 8 ≤ A 78 32 :=
  A_add_len_dist code_29_8_12 (A_add_len_dist code_29_8_12 code_20_8_8)

theorem code_86_8_35 : 2 ^ 8 ≤ A 86 35 :=
  A_add_len_dist code_29_8_12 (A_add_len_dist code_29_8_12 code_28_8_11)

end MO293884.Coding

-- ==================== Mod4_Analytic.lean ====================

namespace MO293884.Analytic

open OMA.S_mo_293884

/-- Abstract interface matching Mod1_BFS.bfs_layer_cut so Mod4 compiles standalone. -/
def BFSAlphaProp (g : ℕ) (alphaFn : ∀ n : ℕ, Digraph (Fin n) → ℕ)
    (HasGirth : ∀ n : ℕ, Digraph (Fin n) → ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (G : Digraph (Fin n)), 1 ≤ n → HasGirth n G g →
    ∃ (S a : ℕ → ℕ),
      S 0 = 0 ∧ a 0 = 0 ∧
      (∀ i, 1 ≤ i → i ≤ g - 1 → S (i - 1) ≤ S i ∧ a (i - 1) ≤ a i) ∧
      (∀ i, 1 ≤ i → i ≤ g - 1 →
        ∃ (H1 : Digraph (Fin (S (i - 1)))) (H2 : Digraph (Fin (n - 1 - S i))),
          S i ≤ n - 1 ∧
          HasGirth (S (i - 1)) H1 g ∧ HasGirth (n - 1 - S i) H2 g ∧
          alphaFn (S (i - 1)) H1 = a (i - 1) ∧
          1 + a (i - 1) + alphaFn (n - 1 - S i) H2 ≤ alphaFn n G) ∧
      (∀ i, 1 ≤ i → i ≤ g - 2 →
        ∃ (H1 : Digraph (Fin (S i))),
          S i ≤ n - 1 ∧ HasGirth (S i) H1 g ∧ alphaFn (S i) H1 = a i)

/-! ### Part 1: Pigeonhole lemmas on monotone Nat sequences -/

lemma mono_le_of_step {a : ℕ → ℕ} {m : ℕ}
    (hmono : ∀ i, 1 ≤ i → i ≤ m → a (i - 1) ≤ a i) :
    ∀ u v, u ≤ v → v ≤ m → a u ≤ a v := by
  intro u v huv hvm
  induction huv with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact le_trans (ih (by omega)) (hmono (k + 1) (by omega) hvm)

lemma sum_diff_eq {a : ℕ → ℕ} :
    ∀ m, (∀ i, 1 ≤ i → i ≤ m → a (i - 1) ≤ a i) →
      ∑ i ∈ Finset.Icc 1 m, (a i - a (i - 1)) = a m - a 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hmono
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih (fun i hi him => hmono i hi (by omega))]
    have h1 : a m ≤ a (m + 1) := hmono (m + 1) (by omega) le_rfl
    have h0 : a 0 ≤ a m := mono_le_of_step hmono 0 m (Nat.zero_le m) (by omega)
    simp only [Nat.add_sub_cancel]
    omega

lemma sum_diff_Icc {a : ℕ → ℕ} {l r : ℕ} (hlr : l ≤ r)
    (hmono : ∀ i, l + 1 ≤ i → i ≤ r → a (i - 1) ≤ a i) :
    ∑ i ∈ Finset.Icc (l + 1) r, (a i - a (i - 1)) = a r - a l := by
  let b : ℕ → ℕ := fun j => a (l + j)
  have h1 := sum_diff_eq (a := b) (r - l) (by
    intro i hi hir
    dsimp [b]
    have hsub : l + (i - 1) = l + i - 1 := by omega
    rw [hsub]
    exact hmono (l + i) (by omega) (by omega))
  have hbij : ∑ i ∈ Finset.Icc (l + 1) r, (a i - a (i - 1)) =
      ∑ j ∈ Finset.Icc 1 (r - l), (b j - b (j - 1)) := by
    refine Finset.sum_nbij (fun i => i - l) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi1 hi2
      dsimp only at heq
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨l + j, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      dsimp [b]
      have h1' : l + (i - l) = i := by omega
      have h2' : l + (i - l - 1) = i - 1 := by omega
      rw [h1', h2']
  rw [hbij, h1]
  dsimp [b]
  have hr : l + (r - l) = r := by omega
  rw [hr]

/-- Simple pigeonhole on 0 = a 0 <= a 1 <= ... <= a r <= B. -/
lemma pigeonhole_step {r B : ℕ} (hr : 1 ≤ r) {a : ℕ → ℕ}
    (ha0 : a 0 = 0) (har : a r ≤ B)
    (hmono : ∀ i, 1 ≤ i → i ≤ r → a (i - 1) ≤ a i) :
    ∃ i, 1 ≤ i ∧ i ≤ r ∧ a i - a (i - 1) ≤ B / r := by
  by_contra h
  push Not at h
  have hsum : ∑ i ∈ Finset.Icc 1 r, (B / r + 1) ≤ ∑ i ∈ Finset.Icc 1 r, (a i - a (i - 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_Icc] at hi
    exact h i hi.1 hi.2
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, sum_diff_eq r hmono, ha0, Nat.sub_zero] at hsum
  have hlt : B < r * (B / r + 1) := Nat.lt_mul_div_succ B (by omega : 0 < r)
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard] at hsum
  omega

/-- Nuclear-weapon two-case pigeonhole for r >= 3, K >= r + 1, 0 = a 0 <= ... <= a r <= K - 1. -/
lemma nuclear_pigeonhole {r K : ℕ} (hr : 3 ≤ r) (hKr : r + 1 ≤ K) {a : ℕ → ℕ}
    (ha0 : a 0 = 0) (har : a r ≤ K - 1)
    (hmono : ∀ i, 1 ≤ i → i ≤ r → a (i - 1) ≤ a i) :
    (∃ i, 1 ≤ i ∧ i ≤ r ∧ r ≤ a (i - 1) ∧ a i ≤ K - 1 - r) ∨
    (∃ i, 1 ≤ i ∧ i ≤ r ∧ a i - a (i - 1) ≤ (2 * (r - 1)) / (r - 2)) := by
  by_cases h1 : ∃ i, 1 ≤ i ∧ i ≤ r ∧ r ≤ a (i - 1) ∧ a i ≤ K - 1 - r
  · exact Or.inl h1
  · right
    push Not at h1
    have hcase : ∀ i, 1 ≤ i → i ≤ r → a (i - 1) ≤ r - 1 ∨ K - r ≤ a i := by
      intro i hi hir
      by_cases hle : a (i - 1) ≤ r - 1
      · exact Or.inl hle
      · right
        have := h1 i hi hir (by omega)
        omega
    let S : Finset ℕ := (Finset.range (r + 1)).filter (fun j => a j ≤ r - 1)
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    let jStar := S.max' ⟨0, h0S⟩
    have hjStar_mem : jStar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hjStar_le : jStar ≤ r := by
      have := (Finset.mem_filter.mp hjStar_mem).1
      rw [Finset.mem_range] at this
      omega
    have hajStar : a jStar ≤ r - 1 := (Finset.mem_filter.mp hjStar_mem).2
    let delta := (2 * (r - 1)) / (r - 2)
    have hdelta_ge2 : 2 ≤ delta := by
      dsimp [delta]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    by_cases hjr : jStar = r
    · have har' : a r ≤ r - 1 := hjr ▸ hajStar
      obtain ⟨i, hi1, hir, hstep⟩ := pigeonhole_step (r := r) (B := r - 1) (by omega) ha0 har' hmono
      exact ⟨i, hi1, hir, by have : (r - 1) / r = 0 := Nat.div_eq_of_lt (by omega); omega⟩
    · by_cases hjr1 : jStar = r - 1
      · have har1' : a (r - 1) ≤ r - 1 := hjr1 ▸ hajStar
        obtain ⟨i, hi1, hir, hstep⟩ := pigeonhole_step (r := r - 1) (B := r - 1) (by omega) ha0
          har1' (fun i hi hir => hmono i hi (by omega))
        have hdiv1 : (r - 1) / (r - 1) = 1 := Nat.div_self (by omega)
        exact ⟨i, hi1, by omega, by omega⟩
      · have hjle2 : jStar ≤ r - 2 := by omega
        have haj1 : r ≤ a (jStar + 1) := by
          by_contra hlt
          have hmem : jStar + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega⟩
          have hle := Finset.le_max' S (jStar + 1) hmem
          omega
        have haj2 : K - r ≤ a (jStar + 2) := by
          have hsub : jStar + 2 - 1 = jStar + 1 := by omega
          have := hcase (jStar + 2) (by omega) (by omega)
          rw [hsub] at this
          rcases this with hleft | hright
          · omega
          · exact hright
        let I1 := Finset.Icc 1 jStar
        let I2 := Finset.Icc (jStar + 3) r
        by_contra hno
        push Not at hno
        have hsum1 : ∑ i ∈ I1, (delta + 1) ≤ ∑ i ∈ I1, (a i - a (i - 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [I1, Finset.mem_Icc] at hi
          exact hno i hi.1 (by omega)
        have hsum2 : ∑ i ∈ I2, (delta + 1) ≤ ∑ i ∈ I2, (a i - a (i - 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [I2, Finset.mem_Icc] at hi
          exact hno i (by omega) hi.2
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul,
          sum_diff_eq jStar (fun i hi hij => hmono i hi (by omega)), ha0, Nat.sub_zero] at hsum1
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul,
          sum_diff_Icc (l := jStar + 2) (r := r) (by omega)
            (fun i hi hir => hmono i (by omega) hir)] at hsum2
        have hc1 : jStar + 1 - 1 = jStar := by omega
        have hc2 : r + 1 - (jStar + 3) = r - jStar - 2 := by omega
        rw [hc1] at hsum1
        rw [hc2] at hsum2
        have htot : (r - 2) * (delta + 1) ≤ 2 * (r - 1) := by
          have heq : (r - 2) * (delta + 1) = jStar * (delta + 1) + (r - jStar - 2) * (delta + 1) := by
            rw [← Nat.add_mul]
            congr 1
            omega
          omega
        have hlt : 2 * (r - 1) < (r - 2) * (delta + 1) := by
          dsimp [delta]
          exact Nat.lt_mul_div_succ (2 * (r - 1)) (by omega : 0 < r - 2)
        omega

/-! ### Part 2: Discrete Convexity on Nat -> Real -/

def DiscreteConvex (U : ℕ → ℝ) : Prop :=
  ∀ k, U (k + 1) - U k ≤ U (k + 2) - U (k + 1)

lemma discreteConvex_step_le {U : ℕ → ℝ} (hconv : DiscreteConvex U) :
    ∀ a b, a ≤ b → U (a + 1) - U a ≤ U (b + 1) - U b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hconv _)

lemma discreteConvex_shift {U : ℕ → ℝ} (hconv : DiscreteConvex U) :
    ∀ c a b, a ≤ b → U (a + c) + U b ≤ U a + U (b + c) := by
  intro c
  induction c with
  | zero => intro a b _; simp
  | succ c ih =>
    intro a b hab
    have h1 := ih a b hab
    have h2 := discreteConvex_step_le hconv (a + c) (b + c) (by omega)
    have ha : a + (c + 1) = a + c + 1 := by omega
    have hb : b + (c + 1) = b + c + 1 := by omega
    rw [ha, hb]
    linarith

lemma convex_pair_le {U : ℕ → ℝ} (hmono : Monotone U) (hconv : DiscreteConvex U)
    {K delta x y : ℕ} (hK : 1 ≤ K) (hx : x ≤ K - 1) (hy : y ≤ K - 1)
    (hsum : x + y ≤ K - 1 + delta) :
    U x + U y ≤ U (K - 1) + U delta := by
  wlog hxy : x ≤ y generalizing x y
  · have := this hy hx (by omega) (by omega)
    linarith
  let c := K - 1 - y
  by_cases hcx : c ≤ x
  · have hshift := discreteConvex_shift hconv c (x - c) y (by omega)
    have hxc : x - c + c = x := by omega
    have hyc : y + c = K - 1 := by omega
    rw [hxc, hyc] at hshift
    have hle : U (x - c) ≤ U delta := hmono (by omega)
    linarith
  · have hshift := discreteConvex_shift hconv x 0 y (Nat.zero_le y)
    rw [Nat.zero_add] at hshift
    have hle1 : U 0 ≤ U delta := hmono (Nat.zero_le delta)
    have hle2 : U (y + x) ≤ U (K - 1) := hmono (by omega)
    linarith

lemma discreteConvex_max {f g : ℕ → ℝ} (hf : DiscreteConvex f) (hg : DiscreteConvex g) :
    DiscreteConvex (fun k => max (f k) (g k)) := by
  intro k
  dsimp only
  have h1 : f (k + 1) - f k ≤ f (k + 2) - f (k + 1) := hf k
  have h2 : g (k + 1) - g k ≤ g (k + 2) - g (k + 1) := hg k
  rcases le_total (f (k + 1)) (g (k + 1)) with hfg | hgf
  · rw [max_eq_right hfg]
    have ha : g k ≤ max (f k) (g k) := le_max_right _ _
    have hb : g (k + 2) ≤ max (f (k + 2)) (g (k + 2)) := le_max_right _ _
    linarith
  · rw [max_eq_left hgf]
    have ha : f k ≤ max (f k) (g k) := le_max_left _ _
    have hb : f (k + 2) ≤ max (f (k + 2)) (g (k + 2)) := le_max_left _ _
    linarith

lemma discreteConvex_linear (a b : ℝ) : DiscreteConvex (fun k => a * (k : ℝ) + b) := by
  intro k
  dsimp only
  push_cast
  linarith

lemma discreteConvex_rpow_two (c d : ℝ) (hc : 0 ≤ c) {r : ℕ} (hr : 1 ≤ r) :
    DiscreteConvex (fun k => c * (2 : ℝ) ^ ((k : ℝ) / (r : ℝ)) + d) := by
  intro k
  dsimp only
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  let q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ))
  have hq_ge1 : 1 ≤ q := by
    dsimp [q]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hbase_pos : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / (r : ℝ)) := by positivity
  have hk1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (r : ℝ)) = (2 : ℝ) ^ ((k : ℝ) / (r : ℝ)) * q := by
    dsimp [q]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hk2 : (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / (r : ℝ)) =
      (2 : ℝ) ^ ((k : ℝ) / (r : ℝ)) * q * q := by
    dsimp [q]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [hk1, hk2]
  have hsq : 0 ≤ (q - 1) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ c * (2 : ℝ) ^ ((k : ℝ) / (r : ℝ)) := mul_nonneg hc hbase_pos
  nlinarith

/-! ### Part 3: Zero-Base-Case Wrec (structurally recursive for fast kernel decide!) -/

/-- Structurally recursive fuel version of Wrec so kernel decide reduces instantly. -/
def WrecFuel (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, K + 1 => WrecFuel r fuel K + WrecFuel r fuel (K / r) + 1

def Wrec (r K : ℕ) : ℕ := WrecFuel r K K

lemma WrecFuel_eq_of_le (r : ℕ) :
    ∀ fuel1 fuel2 K, K ≤ fuel1 → K ≤ fuel2 → WrecFuel r fuel1 K = WrecFuel r fuel2 K := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 K h1 _
    have hK0 : K = 0 := by omega
    subst hK0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    intro fuel2 K h1 h2
    cases K with
    | zero => cases fuel2 <;> rfl
    | succ k =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        simp only [WrecFuel]
        have hdiv : k / r ≤ k := Nat.div_le_self k r
        rw [ih f2 k (by omega) (by omega), ih f2 (k / r) (by omega) (by omega)]

lemma Wrec_zero (r : ℕ) : Wrec r 0 = 0 := rfl

lemma Wrec_succ (r K : ℕ) : Wrec r (K + 1) = Wrec r K + Wrec r (K / r) + 1 := by
  unfold Wrec
  simp only [WrecFuel]
  have hdiv : K / r ≤ K := Nat.div_le_self K r
  rw [WrecFuel_eq_of_le r K (K / r) (K / r) hdiv le_rfl]

lemma Wrec_strictMono (r : ℕ) : StrictMono (Wrec r) :=
  strictMono_nat_of_lt_succ (fun K => by rw [Wrec_succ]; omega)

lemma Wrec_mono (r : ℕ) : Monotone (Wrec r) :=
  (Wrec_strictMono r).monotone

lemma Wrec_real_mono (r : ℕ) : Monotone (fun K => (Wrec r K : ℝ)) := by
  intro a b hab
  exact Nat.cast_le.mpr (Wrec_mono r hab)

lemma Wrec_real_convex (r : ℕ) : DiscreteConvex (fun K => (Wrec r K : ℝ)) := by
  intro K
  dsimp only
  have h1 := Wrec_succ r K
  have h2 := Wrec_succ r (K + 1)
  have hdiv : Wrec r (K / r) ≤ Wrec r ((K + 1) / r) :=
    Wrec_mono r (Nat.div_le_div_right (Nat.le_succ K))
  have hdivR : (Wrec r (K / r) : ℝ) ≤ (Wrec r ((K + 1) / r) : ℝ) := Nat.cast_le.mpr hdiv
  rw [h2, h1]
  push_cast
  linarith

/-- Universal zero-base-case theorem: for ANY g >= 4 (r = g - 2) and ANY digraph G on n vertices
    with girth >= g, n <= Wrec (g - 2) (alpha G). -/
theorem n_le_Wrec_alpha {g : ℕ} (hg4 : 4 ≤ g)
    {alphaFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {HasGirth : ∀ n : ℕ, Digraph (Fin n) → ℕ → Prop}
    (hBFS : BFSAlphaProp g alphaFn HasGirth)
    (hZero : ∀ (n : ℕ) (G : Digraph (Fin n)), HasGirth n G g → 1 ≤ n → 1 ≤ alphaFn n G) :
    ∀ n (G : Digraph (Fin n)), HasGirth n G g → n ≤ Wrec (g - 2) (alphaFn n G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hg
    by_cases hn0 : n = 0
    · subst hn0; exact Nat.zero_le _
    · have hn1 : 1 ≤ n := by omega
      have hK1 : 1 ≤ alphaFn n G := hZero n G hg hn1
      set K := alphaFn n G
      set r := g - 2
      have hr : 2 ≤ r := by omega
      obtain ⟨S, a, hS0, ha0, hmono, hstep, hH1⟩ := hBFS n G hn1 hg
      have har : a r ≤ K - 1 := by
        obtain ⟨_, _, _, _, _, _, hcut⟩ := hstep (r + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hcut
        omega
      obtain ⟨i, hi1, hir, hdiff⟩ := pigeonhole_step (r := r) (B := K - 1) (by omega) ha0 har
        (fun i hi hir => (hmono i hi (by omega)).2)
      obtain ⟨_, H2, hSi_le, _, hH2g, _, hcut⟩ := hstep i hi1 (by omega)
      obtain ⟨H1i, _, hH1ig, hH1ia⟩ := hH1 i hi1 (by omega)
      have hSi_lt : S i < n := by omega
      have hW_lt : n - 1 - S i < n := by omega
      have ih1 : S i ≤ Wrec r (a i) := by
        have := ih (S i) hSi_lt H1i hH1ig
        rwa [hH1ia] at this
      have ih2 : n - 1 - S i ≤ Wrec r (K - 1 - a (i - 1)) := by
        have hle := ih (n - 1 - S i) hW_lt H2 hH2g
        exact le_trans hle (Wrec_mono r (by omega))
      have hsumR : ((n - 1 : ℕ) : ℝ) ≤ (Wrec r (a i) : ℝ) + (Wrec r (K - 1 - a (i - 1)) : ℝ) := by
        have hnat : n - 1 ≤ Wrec r (a i) + Wrec r (K - 1 - a (i - 1)) := by omega
        exact_mod_cast hnat
      have hai_le : a i ≤ K - 1 := by
        have : a i ≤ a r := mono_le_of_step (fun j hj hjr => (hmono j hj (by omega)).2) i r hir le_rfl
        omega
      have hconv := convex_pair_le (Wrec_real_mono r) (Wrec_real_convex r)
        hK1 hai_le (by omega) (by omega : a i + (K - 1 - a (i - 1)) ≤ K - 1 + (K - 1) / r)
      have hrecR : (Wrec r (K - 1) : ℝ) + (Wrec r ((K - 1) / r) : ℝ) + 1 = (Wrec r K : ℝ) := by
        have hKeq : K = (K - 1) + 1 := by omega
        conv_rhs => rw [hKeq, Wrec_succ]
        push_cast
        ring
      have hnR : (n : ℝ) ≤ (Wrec r K : ℝ) := by
        have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub hn1]; push_cast; ring
        linarith
      exact_mod_cast hnR

/-- Helper: 2^(1/r) - 1 >= (69/100) / r for r >= 1. -/
lemma two_rpow_inv_sub_one_ge {r : ℕ} (hr : 1 ≤ r) :
    (69 : ℝ) / 100 / (r : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hexp : 1 + Real.log 2 / (r : ℝ) ≤ Real.exp (Real.log 2 / (r : ℝ)) := by
    have := Real.add_one_le_exp (Real.log 2 / (r : ℝ))
    linarith
  have hrpow : (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) = Real.exp (Real.log 2 / (r : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hrpow]
  have hdiv : (69 : ℝ) / 100 / (r : ℝ) ≤ Real.log 2 / (r : ℝ) :=
    div_le_div_of_nonneg_right hlog2 (le_of_lt hrpos)
  linarith

lemma exp_beats_linear_q : ∀ q : ℕ, 8 ≤ q →
    (15 : ℝ) / 2 * (q : ℝ) + 1 ≤ (69 : ℝ) / 272 * (2 : ℝ) ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [pow_succ]
    push_cast
    nlinarith

lemma exp_beats_r_four : ∀ r : ℕ, 2 ≤ r →
    (r : ℝ) + 4 ≤ (69 : ℝ) / 100 * (2 : ℝ) ^ (4 * r) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : (2 : ℝ) ^ (4 * (m + 1)) = 16 * (2 : ℝ) ^ (4 * m) := by
      have : 4 * (m + 1) = 4 * m + 4 := by omega
      rw [this, pow_add]
      ring
    rw [hpow]
    push_cast
    nlinarith

/-- Computable check for Wrec base values on r = 2, 3, 4, 5, 6. -/
private def checkWrecBase : Bool :=
  ([2, 3, 4, 5, 6].all fun r =>
    (List.range (8 * r + 1)).all (fun m => 2 * Wrec r m ≤ 15 * m) &&
    272 * Wrec r (8 * r) ≤ 100 * r * 256)

private lemma checkWrecBase_true : checkWrecBase = true := by decide

lemma Wrec_le_exp_small_r {r : ℕ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    ∀ K : ℕ, 8 * r ≤ K →
      (Wrec r K : ℝ) ≤ (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((K : ℝ) / (r : ℝ)) := by
  have hbase_mem : r ∈ ([2, 3, 4, 5, 6] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcheck := List.all_eq_true.mp checkWrecBase_true r hbase_mem
  simp only [Bool.and_eq_true] at hcheck
  have hlin : ∀ m ≤ 8 * r, 2 * Wrec r m ≤ 15 * m := by
    intro m hm
    have hm' : m ∈ List.range (8 * r + 1) := List.mem_range.mpr (by omega)
    exact of_decide_eq_true (List.all_eq_true.mp hcheck.1 m hm')
  have hbase8 : 272 * Wrec r (8 * r) ≤ 100 * r * 256 := of_decide_eq_true hcheck.2
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro hK8
    by_cases hEq : K = 8 * r
    · subst hEq
      have hdiv : ((8 * r : ℕ) : ℝ) / (r : ℝ) = (8 : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      have h28 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      rw [h28]
      have hR : (272 : ℝ) * (Wrec r (8 * r) : ℝ) ≤ 100 * (r : ℝ) * 256 := by
        exact_mod_cast hbase8
      have h272 : (0 : ℝ) < (272 : ℝ) / 100 := by norm_num
      rw [div_mul_eq_mul_div, le_div_iff₀ h272]
      linarith
    · have hKm1 : 8 * r ≤ K - 1 := by omega
      have hK_eq : K = (K - 1) + 1 := by omega
      let M := K - 1
      have hM8 : 8 * r ≤ M := hKm1
      have hihM : (Wrec r M : ℝ) ≤ (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) :=
        ih M (by omega) hM8
      have hdiff_exp : (69 : ℝ) / 272 * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) ≤
          (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) / (r : ℝ)) -
          (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
        have hstep : (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) / (r : ℝ)) =
            (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        rw [hstep]
        have hsub := two_rpow_inv_sub_one_ge (by omega : 1 ≤ r)
        have hpow_nonneg : 0 ≤ (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by positivity
        have hmul : (r : ℝ) / ((272 : ℝ) / 100) * ((69 : ℝ) / 100 / (r : ℝ)) = (69 : ℝ) / 272 := by
          field_simp
        have h1 : (r : ℝ) / ((272 : ℝ) / 100) * ((69 : ℝ) / 100 / (r : ℝ)) *
            (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) ≤
            (r : ℝ) / ((272 : ℝ) / 100) * ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1) *
            (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hpow_nonneg
          apply mul_le_mul_of_nonneg_left hsub (by positivity)
        rw [hmul] at h1
        linarith
      have hW_step : (Wrec r (M / r) : ℝ) + 1 ≤ (69 : ℝ) / 272 * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
        by_cases hdiv8 : M / r ≤ 8 * r
        · have hq8 : 8 ≤ M / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hWlin : (Wrec r (M / r) : ℝ) ≤ (15 : ℝ) / 2 * ((M / r : ℕ) : ℝ) := by
            have := hlin (M / r) hdiv8
            have hR : (2 : ℝ) * (Wrec r (M / r) : ℝ) ≤ 15 * ((M / r : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hq_le : ((M / r : ℕ) : ℝ) ≤ (M : ℝ) / (r : ℝ) := by
            rw [le_div_iff₀ hrpos]
            exact_mod_cast Nat.div_mul_le_self M r
          have hpow_le : (2 : ℝ) ^ (M / r) ≤ (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
          have hbeat := exp_beats_linear_q (M / r) hq8
          linarith
        · have hdiv_ge : 8 * r ≤ M / r := by omega
          have hdiv_lt : M / r < K := by
            have : M / r ≤ M := Nat.div_le_self M r
            omega
          have hih_div := ih (M / r) hdiv_lt hdiv_ge
          have hM_div_le : ((M / r : ℕ) : ℝ) ≤ (M : ℝ) / (r : ℝ) := by
            rw [le_div_iff₀ hrpos]
            exact_mod_cast Nat.div_mul_le_self M r
          have hexp_gap : ((M / r : ℕ) : ℝ) / (r : ℝ) + (4 * r : ℕ) ≤ (M : ℝ) / (r : ℝ) := by
            have hM_ge : 8 * r * r ≤ M := by
              have h1 := Nat.mul_le_mul_right r hdiv_ge
              have h2 := Nat.div_mul_le_self M r
              omega
            have hMr : 8 * (r : ℝ) ≤ (M : ℝ) / (r : ℝ) := by
              rw [le_div_iff₀ hrpos]
              have hR : (8 * r * r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
              nlinarith
            have h1 : ((M / r : ℕ) : ℝ) / (r : ℝ) ≤ (M : ℝ) / (r : ℝ) / 2 := by
              have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
              calc ((M / r : ℕ) : ℝ) / (r : ℝ)
                  ≤ ((M : ℝ) / (r : ℝ)) / (r : ℝ) := div_le_div_of_nonneg_right hM_div_le (le_of_lt hrpos)
                _ ≤ ((M : ℝ) / (r : ℝ)) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr2R
            push_cast
            linarith
          have hpow_gap : (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) * (2 : ℝ) ^ (4 * r) ≤
              (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (4 * r), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_gap
          have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hbeat := exp_beats_r_four r hr2
          have h1 : (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) + 1 ≤
              ((r : ℝ) + 4) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) := by
            have : (1 : ℝ) ≤ (4 : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) := by
              nlinarith
            nlinarith
          have h2 : ((r : ℝ) + 4) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) ≤
              (69 : ℝ) / 272 * ((2 : ℝ) ^ (((M / r : ℕ) : ℝ) / (r : ℝ)) * (2 : ℝ) ^ (4 * r)) := by
            have hcoef : ((r : ℝ) + 4) / ((272 : ℝ) / 100) ≤ (69 : ℝ) / 272 * (2 : ℝ) ^ (4 * r) := by
              linarith
            nlinarith
          nlinarith
      rw [hK_eq, Wrec_succ]
      have hcast : ((M + 1 : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
        dsimp [M]; push_cast; ring
      rw [hcast] at hdiff_exp
      push_cast
      linarith

/-! ### Part 4: Nuclear Weapon U_g (for all g >= 8) -/

noncomputable def Unuc (s : ℝ) (r K : ℕ) : ℝ :=
  max ((K : ℝ) + 1)
    (max (s * (K : ℝ) - (s - 1) * (r : ℝ) + 1)
      ((r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((K : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ)))

lemma Unuc_mono {s : ℝ} (hs : 0 ≤ s) {r : ℕ} (hr : 1 ≤ r) : Monotone (Unuc s r) := by
  intro a b hab
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  unfold Unuc
  apply max_le_max (by linarith)
  apply max_le_max (by nlinarith)
  have hpow : (2 : ℝ) ^ ((a : ℝ) / (r : ℝ)) ≤ (2 : ℝ) ^ ((b : ℝ) / (r : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right habR (le_of_lt hrpos))
  nlinarith

lemma Unuc_convex {s : ℝ} {r : ℕ} (hr : 1 ≤ r) : DiscreteConvex (Unuc s r) := by
  unfold Unuc
  apply discreteConvex_max
  · simpa using discreteConvex_linear 1 1
  · apply discreteConvex_max
    · convert discreteConvex_linear s (1 - (s - 1) * (r : ℝ)) using 1
      ext k; ring
    · convert discreteConvex_rpow_two ((r : ℝ) / ((272 : ℝ) / 100)) (-((1 : ℝ) / 2 * (r : ℝ))) (by positivity) hr using 1
      ext k; ring

theorem nuclear_weapon_induction {g K0 : ℕ} (hg7 : 7 ≤ g) (hK0 : g - 1 ≤ K0)
    {U : ℕ → ℝ} (hmono : Monotone U) (hconv : DiscreteConvex U)
    {alphaFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {HasGirth : ∀ n : ℕ, Digraph (Fin n) → ℕ → Prop}
    (hBFS : BFSAlphaProp g alphaFn HasGirth)
    (hAlphaLe : ∀ (n : ℕ) (G : Digraph (Fin n)), alphaFn n G ≤ n)
    (hBase : ∀ (n : ℕ) (G : Digraph (Fin n)), HasGirth n G g → alphaFn n G < K0 → (n : ℝ) ≤ U (alphaFn n G))
    (hStep1 : ∀ K, K0 ≤ K → U (K - 1) + U 2 + 1 ≤ U K)
    (hStep2 : ∀ K, K0 ≤ K → 2 * U (K - 1 - (g - 2)) + 1 ≤ U K) :
    ∀ n (G : Digraph (Fin n)), HasGirth n G g → (n : ℝ) ≤ U (alphaFn n G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hg
    by_cases hlt : alphaFn n G < K0
    · exact hBase n G hg hlt
    · have hK0_le : K0 ≤ alphaFn n G := by omega
      set K := alphaFn n G
      set r := g - 2
      have hr5 : 5 ≤ r := by omega
      have hKr : r + 1 ≤ K := by omega
      have hn1 : 1 ≤ n := by
        have := hAlphaLe n G
        omega
      obtain ⟨S, a, hS0, ha0, hmonoS, hstep, hH1⟩ := hBFS n G hn1 hg
      have har : a r ≤ K - 1 := by
        obtain ⟨_, _, _, _, _, _, hcut⟩ := hstep (r + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hcut
        omega
      have hdelta : (2 * (r - 1)) / (r - 2) = 2 := by
        have h1 : 2 * (r - 2) ≤ 2 * (r - 1) := by omega
        have h2 : 2 * (r - 1) < 3 * (r - 2) := by omega
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
          ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      have hnp := nuclear_pigeonhole (r := r) (K := K) (by omega) hKr ha0 har
        (fun i hi hir => (hmonoS i hi (by omega)).2)
      rw [hdelta] at hnp
      rcases hnp with ⟨i, hi1, hir, hlow, hhigh⟩ | ⟨i, hi1, hir, hdiff⟩
      · obtain ⟨_, H2, hSi_le, _, hH2g, _, hcut⟩ := hstep i hi1 (by omega)
        obtain ⟨H1i, _, hH1ig, hH1ia⟩ := hH1 i hi1 (by omega)
        have ih1 : (S i : ℝ) ≤ U (a i) := by
          have := ih (S i) (by omega) H1i hH1ig
          rwa [hH1ia] at this
        have ih2 : ((n - 1 - S i : ℕ) : ℝ) ≤ U (K - 1 - a (i - 1)) := by
          have hle := ih (n - 1 - S i) (by omega) H2 hH2g
          exact le_trans hle (hmono (by omega))
        have hle1 : U (a i) ≤ U (K - 1 - r) := hmono hhigh
        have hle2 : U (K - 1 - a (i - 1)) ≤ U (K - 1 - r) := hmono (by omega)
        have hsum : (n : ℝ) = (S i : ℝ) + ((n - 1 - S i : ℕ) : ℝ) + 1 := by
          have hnat : n = S i + (n - 1 - S i) + 1 := by omega
          exact_mod_cast hnat
        have hs2 := hStep2 K hK0_le
        linarith
      · obtain ⟨_, H2, hSi_le, _, hH2g, _, hcut⟩ := hstep i hi1 (by omega)
        obtain ⟨H1i, _, hH1ig, hH1ia⟩ := hH1 i hi1 (by omega)
        have ih1 : (S i : ℝ) ≤ U (a i) := by
          have := ih (S i) (by omega) H1i hH1ig
          rwa [hH1ia] at this
        have ih2 : ((n - 1 - S i : ℕ) : ℝ) ≤ U (K - 1 - a (i - 1)) := by
          have hle := ih (n - 1 - S i) (by omega) H2 hH2g
          exact le_trans hle (hmono (by omega))
        have hai_le : a i ≤ K - 1 := by
          have : a i ≤ a r := mono_le_of_step (fun j hj hjr => (hmonoS j hj (by omega)).2) i r hir le_rfl
          omega
        have hcp := convex_pair_le hmono hconv (by omega : 1 ≤ K) hai_le (by omega)
          (by omega : a i + (K - 1 - a (i - 1)) ≤ K - 1 + 2)
        have hsum : (n : ℝ) = (S i : ℝ) + ((n - 1 - S i : ℕ) : ℝ) + 1 := by
          have hnat : n = S i + (n - 1 - S i) + 1 := by omega
          exact_mod_cast hnat
        have hs1 := hStep1 K hK0_le
        linarith

/-! ### Part 4b: Concrete Unuc step verifications (g >= 21 and 8 <= g <= 20) -/

private lemma two_rpow_two_div_le {r : ℕ} (hr6 : 6 ≤ r) :
    (2 : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤ (136 : ℝ) / 100 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (2 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / 3 := by
    rw [div_le_div_iff₀ hrpos (by norm_num)]
    have hrR : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
    linarith
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h3 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (136 : ℝ) / 100 := by
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((136 : ℝ) / 100) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [sq_nonneg ((2 : ℝ) ^ ((1 : ℝ) / 3) - (136 : ℝ) / 100),
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 3)]
  linarith

lemma Unuc_two_eq_three {s : ℝ} (hs1 : 1 ≤ s) (_hs2 : s ≤ 2) {r : ℕ} (hr6 : 6 ≤ r) :
    Unuc s r 2 = 3 := by
  unfold Unuc
  have hrR : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
  have h2pow := two_rpow_two_div_le hr6
  have hbranch2 : s * (2 : ℝ) - (s - 1) * (r : ℝ) + 1 ≤ 3 := by nlinarith
  have hbranch3 : (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((2 : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) ≤ 3 := by
    have hmul : (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((2 : ℝ) / (r : ℝ)) ≤
        (r : ℝ) / ((272 : ℝ) / 100) * ((136 : ℝ) / 100) := by
      apply mul_le_mul_of_nonneg_left h2pow (by positivity)
    linarith
  have hmax : max (s * ((2 : ℕ) : ℝ) - (s - 1) * (r : ℝ) + 1)
      ((r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((2 : ℕ) : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ)) ≤ 3 := by
    push_cast
    exact max_le hbranch2 hbranch3
  have h1 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [h1]
  exact max_eq_left hmax

/-- Tangent lower bound for 2^x: for x0 <= x, 2^x >= 2^x0 * (1 + (69/100) * (x - x0)). -/
private lemma two_rpow_ge_tangent {x0 x : ℝ} (hx : x0 ≤ x) :
    (2 : ℝ) ^ x0 * (1 + (69 : ℝ) / 100 * (x - x0)) ≤ (2 : ℝ) ^ x := by
  have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : 1 + (69 : ℝ) / 100 * (x - x0) ≤ Real.exp ((x - x0) * Real.log 2) := by
    have h1 : (69 : ℝ) / 100 * (x - x0) ≤ (x - x0) * Real.log 2 := by nlinarith
    linarith [Real.add_one_le_exp ((x - x0) * Real.log 2)]
  have hmul : (2 : ℝ) ^ x = (2 : ℝ) ^ x0 * Real.exp ((x - x0) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1; ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma two_rpow_ge_at_75_19 : (152 : ℝ) / 10 ≤ (2 : ℝ) ^ ((75 : ℝ) / 19) := by
  have hbase : (19 : ℝ) / 20 ≤ (2 : ℝ) ^ (-((1 : ℝ) / 19)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), le_inv_comm₀ (by norm_num) (by positivity)]
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 19)) ^ (19 : ℕ) ≤ ((20 : ℝ) / 19) ^ (19 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hlt
    push Not at hlt
    have hlt' : (20 : ℝ) / 19 < (2 : ℝ) ^ ((1 : ℝ) / 19) := by
      have : ((19 : ℝ) / 20)⁻¹ = 20 / 19 := by norm_num
      linarith
    have hpow_gt : ((20 : ℝ) / 19) ^ (19 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 19)) ^ (19 : ℕ) :=
      pow_lt_pow_left₀ hlt' (by norm_num) (by decide)
    linarith
  have h16 : (2 : ℝ) ^ ((75 : ℝ) / 19) = 16 * (2 : ℝ) ^ (-((1 : ℝ) / 19)) := by
    have h4 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; norm_num
  rw [h16]
  linarith

private lemma two_rpow_ge_at_29_6 : (28 : ℝ) ≤ (2 : ℝ) ^ ((29 : ℝ) / 6) := by
  have hbase : (7 : ℝ) / 8 ≤ (2 : ℝ) ^ (-((1 : ℝ) / 6)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), le_inv_comm₀ (by norm_num) (by positivity)]
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ ((8 : ℝ) / 7) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hlt
    push Not at hlt
    have hlt' : (8 : ℝ) / 7 < (2 : ℝ) ^ ((1 : ℝ) / 6) := by
      have : ((7 : ℝ) / 8)⁻¹ = 8 / 7 := by norm_num
      linarith
    have hpow_gt : ((8 : ℝ) / 7) ^ (6 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) :=
      pow_lt_pow_left₀ hlt' (by norm_num) (by decide)
    linarith
  have h32 : (2 : ℝ) ^ ((29 : ℝ) / 6) = 32 * (2 : ℝ) ^ (-((1 : ℝ) / 6)) := by
    have h5 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
    rw [h5, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; norm_num
  rw [h32]
  linarith

lemma Unuc_eq_exp_g21 {r M : ℕ} (hr : 19 ≤ r) (hM : 4 * r - 1 ≤ M) :
    Unuc ((4 : ℝ) / 3) r M =
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrR : (19 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hx : (75 : ℝ) / 19 ≤ (M : ℝ) / (r : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hrpos]
    have hMR : 4 * (r : ℝ) - 1 ≤ (M : ℝ) := by
      have h1 : 4 * r ≤ M + 1 := by omega
      have h1R : 4 * (r : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
      linarith
    nlinarith
  have htan := two_rpow_ge_tangent hx
  have hbase := two_rpow_ge_at_75_19
  have hpow_ge : (152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19)) ≤
      (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
    have hpos : 0 ≤ 1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19) := by linarith
    nlinarith
  have hmul : (r : ℝ) * ((M : ℝ) / (r : ℝ)) = (M : ℝ) := mul_div_cancel₀ _ (ne_of_gt hrpos)
  have hexp_ge : (r : ℝ) * ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) /
      ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ) ≤
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    have : (r : ℝ) / ((272 : ℝ) / 100) *
        ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) ≤
        (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    linarith [show (r : ℝ) * ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) /
        ((272 : ℝ) / 100) = (r : ℝ) / ((272 : ℝ) / 100) *
        ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) by ring]
  have hlin_eq : (r : ℝ) * ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) /
      ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ) =
      (152 : ℝ) * 69 / 2720 * (M : ℝ) - ((152 : ℝ) * (69 * 75 - 1900) / (2720 * 19) + 1 / 2) * (r : ℝ) := by
    have hsub : (r : ℝ) * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19) = (M : ℝ) - (75 : ℝ) / 19 * (r : ℝ) := by
      rw [mul_sub, hmul]; ring
    calc (r : ℝ) * ((152 : ℝ) / 10 * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) /
          ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ)
        = (152 : ℝ) / 10 / ((272 : ℝ) / 100) * ((r : ℝ) + (69 : ℝ) / 100 * ((r : ℝ) * ((M : ℝ) / (r : ℝ) - (75 : ℝ) / 19))) -
          (1 : ℝ) / 2 * (r : ℝ) := by ring
      _ = (152 : ℝ) / 10 / ((272 : ℝ) / 100) * ((r : ℝ) + (69 : ℝ) / 100 * ((M : ℝ) - (75 : ℝ) / 19 * (r : ℝ))) -
          (1 : ℝ) / 2 * (r : ℝ) := by rw [hsub]
      _ = _ := by ring
  have hM_ge : (75 : ℝ) / 19 * (r : ℝ) ≤ (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx (le_of_lt hrpos)
    rw [hmul] at this
    linarith
  have h1 : (M : ℝ) + 1 ≤ (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    linarith
  have h2 : (4 : ℝ) / 3 * (M : ℝ) - ((4 : ℝ) / 3 - 1) * (r : ℝ) + 1 ≤
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    linarith
  unfold Unuc
  rw [max_eq_right h2, max_eq_right h1]

lemma Unuc_eq_exp_med {r M : ℕ} (hr : 6 ≤ r) (hM : 5 * r - 1 ≤ M) :
    Unuc 2 r M =
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrR : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hx : (29 : ℝ) / 6 ≤ (M : ℝ) / (r : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hrpos]
    have hMR : 5 * (r : ℝ) - 1 ≤ (M : ℝ) := by
      have h1 : 5 * r ≤ M + 1 := by omega
      have h1R : 5 * (r : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
      linarith
    nlinarith
  have htan := two_rpow_ge_tangent hx
  have hbase := two_rpow_ge_at_29_6
  have hpow_ge : (28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6)) ≤
      (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) := by
    have hpos : 0 ≤ 1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6) := by linarith
    nlinarith
  have hmul : (r : ℝ) * ((M : ℝ) / (r : ℝ)) = (M : ℝ) := mul_div_cancel₀ _ (ne_of_gt hrpos)
  have hexp_ge : (r : ℝ) * ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) /
      ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ) ≤
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    have : (r : ℝ) / ((272 : ℝ) / 100) *
        ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) ≤
        (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    linarith [show (r : ℝ) * ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) /
        ((272 : ℝ) / 100) = (r : ℝ) / ((272 : ℝ) / 100) *
        ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) by ring]
  have hlin_eq : (r : ℝ) * ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) /
      ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ) =
      (28 : ℝ) * 69 / 272 * (M : ℝ) - ((28 : ℝ) * (69 * 29 - 600) / (272 * 6) + 1 / 2) * (r : ℝ) := by
    have hsub : (r : ℝ) * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6) = (M : ℝ) - (29 : ℝ) / 6 * (r : ℝ) := by
      rw [mul_sub, hmul]; ring
    calc (r : ℝ) * ((28 : ℝ) * (1 + (69 : ℝ) / 100 * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) /
          ((272 : ℝ) / 100) - (1 : ℝ) / 2 * (r : ℝ)
        = (28 : ℝ) / ((272 : ℝ) / 100) * ((r : ℝ) + (69 : ℝ) / 100 * ((r : ℝ) * ((M : ℝ) / (r : ℝ) - (29 : ℝ) / 6))) -
          (1 : ℝ) / 2 * (r : ℝ) := by ring
      _ = (28 : ℝ) / ((272 : ℝ) / 100) * ((r : ℝ) + (69 : ℝ) / 100 * ((M : ℝ) - (29 : ℝ) / 6 * (r : ℝ))) -
          (1 : ℝ) / 2 * (r : ℝ) := by rw [hsub]
      _ = _ := by ring
  have hM_ge : (29 : ℝ) / 6 * (r : ℝ) ≤ (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hx (le_of_lt hrpos)
    rw [hmul] at this
    linarith
  have h1 : (M : ℝ) + 1 ≤ (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    linarith
  have h2 : (2 : ℝ) * (M : ℝ) - ((2 : ℝ) - 1) * (r : ℝ) + 1 ≤
      (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ) := by
    linarith
  unfold Unuc
  rw [max_eq_right h2, max_eq_right h1]

lemma Unuc_steps_of_exp {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) {r K0 K : ℕ}
    (hr6 : 6 ≤ r) (hK0_4r : 4 * r + 1 ≤ K0) (hK : K0 ≤ K)
    (hEqAll : ∀ M, K0 - 1 - r ≤ M →
      Unuc s r M = (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((M : ℝ) / (r : ℝ)) - (1 : ℝ) / 2 * (r : ℝ)) :
    Unuc s r (K - 1) + Unuc s r 2 + 1 ≤ Unuc s r K ∧
    2 * Unuc s r (K - 1 - r) + 1 ≤ Unuc s r K := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hU2 : Unuc s r 2 = 3 := Unuc_two_eq_three hs1 hs2 hr6
  have hUK := hEqAll K (by omega)
  have hUKm1 := hEqAll (K - 1) (by omega)
  have hUKmr := hEqAll (K - 1 - r) (by omega)
  constructor
  · rw [hU2, hUK, hUKm1]
    have hKeq : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      have : K = (K - 1) + 1 := by omega
      exact_mod_cast this
    have hstep : (2 : ℝ) ^ ((K : ℝ) / (r : ℝ)) =
        (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hKeq]; congr 1; ring
    have hsub := two_rpow_inv_sub_one_ge (by omega : 1 ≤ r)
    have h4 : (4 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]
      have hnat : 4 * r ≤ K - 1 := by omega
      exact_mod_cast hnat
    have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h24]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
    have hmul : (r : ℝ) / ((272 : ℝ) / 100) * ((69 : ℝ) / 100 / (r : ℝ)) = (69 : ℝ) / 272 := by
      field_simp
    have hdiff : (69 : ℝ) / 272 * (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
        (r : ℝ) / ((272 : ℝ) / 100) * ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1) *
          (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) := by
      rw [← hmul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    rw [hstep]
    linarith
  · rw [hUK, hUKmr]
    have h2mul : (2 : ℝ) * (2 : ℝ) ^ (((K - 1 - r : ℕ) : ℝ) / (r : ℝ)) =
        (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (((K - 1 - r : ℕ) : ℝ) / (r : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((K - 1 - r : ℕ) : ℝ) / (r : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + ((K - 1 - r : ℕ) : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) := by
            congr 1
            have hsub : (K - 1 : ℕ) = (K - 1 - r) + r := by omega
            have hsubR : ((K - 1 : ℕ) : ℝ) = ((K - 1 - r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hsub
            rw [hsubR]
            field_simp
            ring
    have hpow_le : (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ (2 : ℝ) ^ ((K : ℝ) / (r : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply div_le_div_of_nonneg_right _ (le_of_lt hrpos)
      exact_mod_cast (by omega : K - 1 ≤ K)
    have hrR : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
    have hscale : 2 * ((r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((K - 1 - r : ℕ) : ℝ) / (r : ℝ))) =
        (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) := by
      rw [← h2mul]; ring
    have hle_exp : (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
        (r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((K : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith

/-! ### Part 5: Step-Integral Potential Theorem (for all g >= 21 and k = 0..35) -/

def cList : List ℕ :=
  [200, 300, 350, 390, 430, 469, 506, 541, 575, 608, 640, 671, 702, 732, 761, 790,
   818, 846, 873, 900, 926, 952, 978, 1003, 1028, 1053, 1078, 1102, 1126, 1150,
   1174, 1197, 1220, 1243, 1266, 1289]

def cVal (k : ℕ) : ℕ := cList.getD k 0

private def insertSortedUnique (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertSortedUnique x ys

private def sortUnique : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSortedUnique x (sortUnique xs)

def bpList (k : ℕ) : List ℕ :=
  let C := cVal k
  let pts := 0 :: C :: ((List.range k).map cVal ++ (List.range k).map (fun j => C - cVal j))
  sortUnique pts

def Tcount (k x2 : ℕ) : ℕ :=
  ((List.range k).filter (fun j => 2 * cVal j ≤ x2)).length

def Tstep (k : ℕ) (x : ℚ) : ℕ :=
  ((List.range k).filter (fun j => (cVal j : ℚ) ≤ x)).length

private def pairList : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: pairList (b :: rest)
  | _ => []

private def L36 : ℕ := 144403552893600

private def checkBreakpoints (k : ℕ) : Bool :=
  let C := cVal k
  let bp := bpList k
  let ps := pairList bp
  (bp.head? == some 0) &&
  (bp.getLast? == some C) &&
  (ps.all fun p => p.1 < p.2) &&
  ((List.range k).all fun j => bp.contains (cVal j) && bp.contains (C - cVal j)) &&
  (ps.all fun p =>
    let d : ℕ := k + 1 - Tcount k (p.1 + p.2) - Tcount k (2 * C - (p.1 + p.2))
    Tcount k (p.1 + p.2) + Tcount k (2 * C - (p.1 + p.2)) ≤ k && L36 % d == 0) &&
  (match ps.getLast? with
   | none => false
   | some last =>
     last.2 == C && last.1 + 20 ≤ C &&
     Tcount k (last.1 + last.2) + Tcount k (2 * C - (last.1 + last.2)) == k) &&
  (ps.foldl (fun (acc : ℕ) p =>
    let d : ℕ := k + 1 - Tcount k (p.1 + p.2) - Tcount k (2 * C - (p.1 + p.2))
    acc + (p.2 - p.1) * (L36 / d)) 0 < 200 * L36)

private def checkAllSteps : Bool :=
  ((List.range 35).all fun j => cVal j < cVal (j + 1)) &&
  ((List.range 33).all fun idx => checkBreakpoints (idx + 3))

private lemma checkAllSteps_true : checkAllSteps = true := by decide

/-- Ramp function for interval [a, b]: max 0 (min x b - a). -/
private def ramp (a b x : ℚ) : ℚ := max 0 (min x b - a)

private lemma ramp_zero {a b : ℚ} (ha : 0 ≤ a) : ramp a b 0 = 0 := by
  unfold ramp
  have : min (0 : ℚ) b - a ≤ 0 := by
    have := min_le_left (0 : ℚ) b
    linarith
  exact max_eq_left this

private lemma ramp_of_le {a b x : ℚ} (h : x ≤ a) : ramp a b x = 0 := by
  unfold ramp
  have : min x b - a ≤ 0 := by linarith [min_le_left x b]
  exact max_eq_left this

private lemma ramp_of_ge {a b x : ℚ} (hab : a ≤ b) (h : b ≤ x) : ramp a b x = b - a := by
  unfold ramp
  rw [min_eq_right h]
  exact max_eq_right (by linarith)

private lemma ramp_sub_nonneg {a b x y : ℚ} (hxy : x ≤ y) : 0 ≤ ramp a b y - ramp a b x := by
  unfold ramp
  have h1 : min x b ≤ min y b := min_le_min_right b hxy
  have h2 : max 0 (min x b - a) ≤ max 0 (min y b - a) := max_le_max_left 0 (by linarith)
  linarith

private lemma ramp_sub_pos_bounds {a b x y : ℚ} (hab : a ≤ b) (hpos : 0 < ramp a b y - ramp a b x) :
    x < b ∧ a < y := by
  constructor
  · by_contra hle
    push Not at hle
    have hx : ramp a b x = b - a := ramp_of_ge hab hle
    have hy : ramp a b y ≤ b - a := by
      unfold ramp
      exact max_le (by linarith) (by linarith [min_le_right y b])
    linarith
  · by_contra hle
    push Not at hle
    have hy : ramp a b y = 0 := ramp_of_le hle
    have hx : 0 ≤ ramp a b x := le_max_left _ _
    linarith

private lemma pairList_ge_head :
    ∀ (a : ℕ) (tail : List ℕ), (∀ q ∈ pairList (a :: tail), q.1 < q.2) →
      ∀ w ∈ a :: tail, a ≤ w := by
  intro a tail
  induction tail generalizing a with
  | nil => intro _ w hw; simp at hw; omega
  | cons b bs ih =>
    intro hst w hw
    have hab : a < b := hst (a, b) (by simp [pairList])
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact le_rfl
    · have hle := ih b (fun q hq => hst q (by simp [pairList, hq])) w hw'
      omega

private lemma pairList_le_last :
    ∀ (a : ℕ) (tail : List ℕ) (t : ℕ), (a :: tail).getLast? = some t →
      (∀ q ∈ pairList (a :: tail), q.1 < q.2) →
      ∀ w ∈ a :: tail, w ≤ t := by
  intro a tail
  induction tail generalizing a with
  | nil => intro t ht _ w hw; simp at ht hw; omega
  | cons b bs ih =>
    intro t ht hst w hw
    have hab : a < b := hst (a, b) (by simp [pairList])
    have ht' : (b :: bs).getLast? = some t := ht
    have hle_b := ih b t ht' (fun q hq => hst q (by simp [pairList, hq]))
    rcases List.mem_cons.mp hw with rfl | hw'
    · have hb := hle_b b List.mem_cons_self; omega
    · exact hle_b w hw'

private lemma pairList_mem_fst {l : List ℕ} {p : ℕ × ℕ} (hp : p ∈ pairList l) : p.1 ∈ l := by
  induction l with
  | nil => simp [pairList] at hp
  | cons a rest ih =>
    cases rest with
    | nil => simp [pairList] at hp
    | cons b tail =>
      simp only [pairList, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hp')

private lemma pairList_mem_snd {l : List ℕ} {p : ℕ × ℕ} (hp : p ∈ pairList l) : p.2 ∈ l := by
  induction l with
  | nil => simp [pairList] at hp
  | cons a rest ih =>
    cases rest with
    | nil => simp [pairList] at hp
    | cons b tail =>
      simp only [pairList, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hp')

private lemma pairList_no_between :
    ∀ (l : List ℕ), (∀ q ∈ pairList l, q.1 < q.2) →
      ∀ p ∈ pairList l, ∀ v ∈ l, ¬ (p.1 < v ∧ v < p.2) := by
  intro l
  induction l with
  | nil => intro _ p hp; simp [pairList] at hp
  | cons a rest ih =>
    cases rest with
    | nil => intro _ p hp; simp [pairList] at hp
    | cons b tail =>
      intro hst p hp v hv
      have hab : a < b := hst (a, b) (by simp [pairList])
      have hst' : ∀ q ∈ pairList (b :: tail), q.1 < q.2 := fun q hq =>
        hst q (by simp [pairList, hq])
      have hge_b := pairList_ge_head b tail hst'
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · have := hge_b v hv'; omega
      · rcases List.mem_cons.mp hv with rfl | hv'
        · have := hge_b p.1 (pairList_mem_fst hp'); omega
        · exact ih hst' p hp' v hv'

private lemma pairList_dropLast_le :
    ∀ (l : List ℕ), (∀ q ∈ pairList l, q.1 < q.2) →
      ∀ (hd : ℕ × ℕ) (tl : List (ℕ × ℕ)) (lst : ℕ × ℕ),
      pairList l = (hd :: tl) ++ [lst] →
      ∀ q ∈ (hd :: tl), q.2 ≤ lst.1 := by
  intro l
  induction l with
  | nil => intro _ hd tl lst h; simp [pairList] at h
  | cons a rest ih =>
    cases rest with
    | nil => intro _ hd tl lst h; simp [pairList] at h
    | cons b tail =>
      intro hst hd tl lst h
      cases tail with
      | nil => simp [pairList] at h
      | cons c cs =>
        simp only [pairList, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        have hst' : ∀ q ∈ pairList (b :: c :: cs), q.1 < q.2 := fun q hq =>
          hst q (List.mem_cons_of_mem _ hq)
        cases tl with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hrest
          obtain ⟨hlst, _⟩ := hrest
          intro q hq
          simp only [List.mem_singleton] at hq
          rw [hq, ← hlst]
        | cons hd2 tl2 =>
          have hih := ih hst' hd2 tl2 lst hrest
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · have hbc : b < c := hst' (b, c) (by simp [pairList])
            have hhd2_eq : hd2 = (b, c) := by
              simp only [List.cons_append, List.cons.injEq] at hrest
              exact hrest.1.symm
            have hle := hih hd2 List.mem_cons_self
            rw [hhd2_eq] at hle
            omega
          · exact hih q hq'

private lemma sum_ramp_pairList :
    ∀ (l : List ℕ) (x : ℚ), (∀ p ∈ pairList l, p.1 < p.2) →
      match l.head?, l.getLast? with
      | some h, some t =>
        (h : ℚ) ≤ x → x ≤ (t : ℚ) →
        ((pairList l).map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) x).sum = x - (h : ℚ)
      | _, _ => True := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x _ hx1 hx2
      simp only [List.getLast_singleton] at hx2
      simp only [pairList, List.map_nil, List.sum_nil]
      linarith
    | cons b tail =>
      intro x hstrict hx1 hx2
      have hab : a < b := hstrict (a, b) (by simp [pairList])
      have htail : ∀ p ∈ pairList (b :: tail), p.1 < p.2 := fun p hp =>
        hstrict p (List.mem_cons_of_mem _ hp)
      have hlast_some : ∃ t, (b :: tail).getLast? = some t :=
        ⟨(b :: tail).getLast (List.cons_ne_nil _ _), List.getLast?_eq_some_getLast _⟩
      obtain ⟨t, ht⟩ := hlast_some
      have ht_eq : (a :: b :: tail).getLast (List.cons_ne_nil _ _) = t := by
        have h1 : (a :: b :: tail).getLast? = some ((a :: b :: tail).getLast (List.cons_ne_nil _ _)) :=
          List.getLast?_eq_some_getLast _
        have h2 : (a :: b :: tail).getLast? = some t := ht
        exact Option.some.inj (h1.symm.trans h2)
      rw [ht_eq] at hx2
      simp only [pairList, List.map_cons, List.sum_cons]
      by_cases hxb : x ≤ (b : ℚ)
      · have hrest0 : ((pairList (b :: tail)).map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) x).sum = 0 := by
          have hall : ∀ q ∈ (pairList (b :: tail)).map (fun p => ramp (p.1 : ℚ) (p.2 : ℚ) x), q = 0 := by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            have hbp : b ≤ p.1 := pairList_ge_head b tail htail p.1 (pairList_mem_fst hp)
            exact ramp_of_le (le_trans hxb (by exact_mod_cast hbp))
          rw [List.sum_eq_zero hall]
        rw [hrest0, add_zero]
        unfold ramp
        rw [min_eq_left hxb, max_eq_right (by linarith)]
      · push Not at hxb
        have hih := ih x htail
        rw [List.head?_cons, ht] at hih
        have hrest := hih (le_of_lt hxb) hx2
        rw [hrest, ramp_of_ge (by exact_mod_cast le_of_lt hab) (le_of_lt hxb)]
        ring

private lemma Tcount_eq_Tstep_of_no_bp {k b b' : ℕ} (_hbb : b < b')
    (hnobp : ∀ j < k, ¬ (b < cVal j ∧ cVal j < b'))
    {t : ℚ} (hbt : (b : ℚ) < t) (htb : t < (b' : ℚ)) :
    Tcount k (b + b') = Tstep k t := by
  unfold Tcount Tstep
  congr 1
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  have hno := hnobp j hj
  simp only [decide_eq_decide]
  constructor
  · intro h
    have hle : cVal j ≤ b := by omega
    have hleQ : (cVal j : ℚ) ≤ (b : ℚ) := by exact_mod_cast hle
    linarith
  · intro h
    have hnot : ¬ (b' ≤ cVal j) := by
      intro hge
      have hgeQ : (b' : ℚ) ≤ (cVal j : ℚ) := by exact_mod_cast hge
      linarith
    omega

private lemma length_filter_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · have hq : q a = true := h a List.mem_cons_self hp
      rw [hq]
      simp
      omega

private lemma Tstep_mono (k : ℕ) {x y : ℚ} (hxy : x ≤ y) : Tstep k x ≤ Tstep k y := by
  unfold Tstep
  apply length_filter_le_of_imp
  intro j _ hj
  exact decide_eq_true (le_trans (of_decide_eq_true hj) hxy)

private lemma cVal_strictMono {i j : ℕ} (hij : i < j) (hj : j ≤ 35) : cVal i < cVal j := by
  have hall : ∀ m < 35, cVal m < cVal (m + 1) := by
    intro m hm
    have h1 := (Bool.and_eq_true _ _).mp checkAllSteps_true |>.1
    exact of_decide_eq_true (List.all_eq_true.mp h1 m (List.mem_range.mpr hm))
  induction hij with
  | refl => exact hall i (by omega)
  | @step m _ ih => exact lt_trans (ih (by omega)) (hall m (by omega))

private lemma lt_cVal_of_Tstep_lt {k j : ℕ} (hk : k ≤ 35) {x : ℚ} (hx : Tstep k x = j) (hjk : j < k) :
    x < (cVal j : ℚ) := by
  by_contra hge
  push Not at hge
  have h1 : ((List.range k).filter (fun i => i ≤ j)).length ≤ Tstep k x := by
    unfold Tstep
    apply length_filter_le_of_imp
    intro i _ hi
    have hij : i ≤ j := of_decide_eq_true hi
    have hle : cVal i ≤ cVal j := by
      by_cases heq : i = j
      · subst heq; exact le_rfl
      · exact le_of_lt (cVal_strictMono (by omega) (by omega))
    exact decide_eq_true (le_trans (by exact_mod_cast hle) hge)
  have h2 : (List.range k).filter (fun i => i ≤ j) = List.range (j + 1) := by
    have hsplit : List.range k = List.range (j + 1) ++ (List.range (k - (j + 1))).map (fun t => j + 1 + t) := by
      have hkj : k = (j + 1) + (k - (j + 1)) := by omega
      conv_lhs => rw [hkj, List.range_add]
    rw [hsplit, List.filter_append]
    have hl : (List.range (j + 1)).filter (fun i => decide (i ≤ j)) = List.range (j + 1) := by
      apply List.filter_eq_self.mpr
      intro i hi
      rw [List.mem_range] at hi
      exact decide_eq_true (by omega)
    have hr : ((List.range (k - (j + 1))).map (fun t => j + 1 + t)).filter (fun i => decide (i ≤ j)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi
      simp only [decide_eq_true_eq]
      omega
    rw [hl, hr, List.append_nil]
  rw [h2, List.length_range] at h1
  omega

private lemma sum_map_le_sum_map {α : Type*} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    linarith

private def stepDenom (k : ℕ) (p : ℕ × ℕ) : ℕ :=
  k + 1 - Tcount k (p.1 + p.2) - Tcount k (2 * cVal k - (p.1 + p.2))

private def stepPotential (k : ℕ) (x : ℚ) : ℚ :=
  ((pairList (bpList k)).map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) x / (stepDenom k p : ℚ)).sum

private lemma stepPotential_zero (k : ℕ) : stepPotential k 0 = 0 := by
  unfold stepPotential
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  rw [ramp_zero (by positivity), zero_div]

private lemma stepPotential_mono (k : ℕ) {x y : ℚ} (hxy : x ≤ y) :
    stepPotential k x ≤ stepPotential k y := by
  unfold stepPotential
  apply sum_map_le_sum_map
  intro p _
  have hnn := ramp_sub_nonneg (a := (p.1 : ℚ)) (b := (p.2 : ℚ)) hxy
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma stepPotential_C_lt {k : ℕ}
    (hstrict : ∀ p ∈ pairList (bpList k), p.1 < p.2)
    (hp2_le_C : ∀ p ∈ pairList (bpList k), p.2 ≤ cVal k)
    (hdenom_le : ∀ p ∈ pairList (bpList k),
      Tcount k (p.1 + p.2) + Tcount k (2 * cVal k - (p.1 + p.2)) ≤ k)
    (hdiv_L36 : ∀ p ∈ pairList (bpList k), L36 % stepDenom k p = 0)
    (hsum_nat_lt : (pairList (bpList k)).foldl (fun (acc : ℕ) p =>
      acc + (p.2 - p.1) * (L36 / stepDenom k p)) 0 < 200 * L36) :
    stepPotential k (cVal k : ℚ) < 200 := by
  have hfoldN : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc p => acc + f p) init = init + (l.map f).sum := by
    intro l f
    induction l with
    | nil => intro init; simp
    | cons x xs ihx =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihx]
      omega
  have hsum_map_lt : ((pairList (bpList k)).map fun p => (p.2 - p.1) * (L36 / stepDenom k p)).sum < 200 * L36 := by
    rw [hfoldN, Nat.zero_add] at hsum_nat_lt
    exact hsum_nat_lt
  have hLpos : (0 : ℚ) < (L36 : ℚ) := by norm_num [L36]
  have hP_mul : stepPotential k (cVal k : ℚ) * (L36 : ℚ) =
      (((pairList (bpList k)).map fun p => (p.2 - p.1) * (L36 / stepDenom k p)).sum : ℚ) := by
    unfold stepPotential
    have hgen_mul : ∀ (l : List (ℕ × ℕ)),
        (∀ p ∈ l, p.1 < p.2 ∧ p.2 ≤ cVal k ∧ 1 ≤ stepDenom k p ∧ L36 % stepDenom k p = 0) →
        (l.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) (cVal k : ℚ) / (stepDenom k p : ℚ)).sum * (L36 : ℚ) =
        ((l.map fun p => (p.2 - p.1) * (L36 / stepDenom k p)).sum : ℚ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p rest ihp =>
        intro hall
        obtain ⟨hp12, hp2C, hd1, hmod⟩ := hall p List.mem_cons_self
        have hrest := ihp (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, add_mul, Nat.cast_add]
        rw [hrest]
        congr 1
        rw [ramp_of_ge (by exact_mod_cast le_of_lt hp12) (by exact_mod_cast hp2C)]
        have hdiv_eq : stepDenom k p * (L36 / stepDenom k p) = L36 :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hdivQ : (stepDenom k p : ℚ) * ((L36 / stepDenom k p : ℕ) : ℚ) = (L36 : ℚ) := by
          exact_mod_cast hdiv_eq
        have hdne : (stepDenom k p : ℚ) ≠ 0 := by positivity
        rw [← Nat.cast_sub (le_of_lt hp12), Nat.cast_mul, ← hdivQ]
        field_simp
    apply hgen_mul (pairList (bpList k))
    intro p hp
    exact ⟨hstrict p hp, hp2_le_C p hp, by have := hdenom_le p hp; unfold stepDenom; omega, hdiv_L36 p hp⟩
  have hsum_ltQ : (((pairList (bpList k)).map fun p => (p.2 - p.1) * (L36 / stepDenom k p)).sum : ℚ) <
      200 * (L36 : ℚ) := by exact_mod_cast hsum_map_lt
  nlinarith

private lemma stepPotential_end {k g : ℕ} (hg21 : 21 ≤ g)
    (hstrict : ∀ p ∈ pairList (bpList k), p.1 < p.2)
    (hlast_b : (match (pairList (bpList k)).getLast? with
      | none => false
      | some last =>
        last.2 == cVal k && last.1 + 20 ≤ cVal k &&
        Tcount k (last.1 + last.2) + Tcount k (2 * cVal k - (last.1 + last.2)) == k) = true) :
    stepPotential k ((cVal k : ℚ) - (200 : ℚ) / (g : ℚ)) =
      stepPotential k (cVal k : ℚ) - (200 : ℚ) / (g : ℚ) := by
  set ps := pairList (bpList k)
  cases hlast_eq : ps.getLast? with
  | none => rw [hlast_eq] at hlast_b; cases hlast_b
  | some last =>
    rw [hlast_eq] at hlast_b
    simp only [Bool.and_eq_true] at hlast_b
    obtain ⟨⟨hlast2, hlast20⟩, hlast_d⟩ := hlast_b
    have hlast2' : last.2 = cVal k := beq_iff_eq.mp hlast2
    have hlast20' : last.1 + 20 ≤ cVal k := of_decide_eq_true hlast20
    have hlast_d' : Tcount k (last.1 + last.2) + Tcount k (2 * cVal k - (last.1 + last.2)) = k :=
      beq_iff_eq.mp hlast_d
    have hd_last : stepDenom k last = 1 := by unfold stepDenom; omega
    have hps_ne : ps ≠ [] := by intro h; rw [h] at hlast_eq; cases hlast_eq
    have hps_split : ps = ps.dropLast ++ [last] := by
      have h1 := List.dropLast_append_getLast hps_ne
      have hl : ps.getLast hps_ne = last := by
        have h2 := List.getLast?_eq_some_getLast hps_ne
        rw [hlast_eq] at h2; exact Option.some.inj h2.symm
      rw [hl] at h1
      exact h1.symm
    have hle_last1 : (last.1 : ℚ) ≤ (cVal k : ℚ) - (200 : ℚ) / (g : ℚ) := by
      have hgpos : (0 : ℚ) < (g : ℚ) := by positivity
      have hg21Q : (21 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg21
      have h20 : (last.1 : ℚ) + 20 ≤ (cVal k : ℚ) := by exact_mod_cast hlast20'
      have hdiv : (200 : ℚ) / (g : ℚ) ≤ 20 := by rw [div_le_iff₀ hgpos]; linarith
      linarith
    have hinit_le : ∀ p ∈ ps.dropLast, p.2 ≤ last.1 := by
      cases hdl : ps.dropLast with
      | nil => intro p hp; cases hp
      | cons hd tl =>
        rw [hdl] at hps_split
        exact pairList_dropLast_le (bpList k) hstrict hd tl last hps_split
    unfold stepPotential
    change (ps.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) ((cVal k : ℚ) - 200 / (g : ℚ)) / (stepDenom k p : ℚ)).sum =
      (ps.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) (cVal k : ℚ) / (stepDenom k p : ℚ)).sum - 200 / (g : ℚ)
    rw [hps_split]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hinit_eq : (ps.dropLast.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) ((cVal k : ℚ) - 200 / (g : ℚ)) / (stepDenom k p : ℚ)) =
        (ps.dropLast.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) (cVal k : ℚ) / (stepDenom k p : ℚ)) := by
      apply List.map_congr_left
      intro p hp
      have hp_in : p ∈ ps := by rw [hps_split]; exact List.mem_append_left _ hp
      have hp12 : (p.1 : ℚ) ≤ (p.2 : ℚ) := by exact_mod_cast le_of_lt (hstrict p hp_in)
      have hp2_le1 : (p.2 : ℚ) ≤ (cVal k : ℚ) - 200 / (g : ℚ) :=
        le_trans (by exact_mod_cast hinit_le p hp) hle_last1
      have hp2_leC : (p.2 : ℚ) ≤ (cVal k : ℚ) := by
        have : (0 : ℚ) ≤ 200 / (g : ℚ) := by positivity
        linarith
      rw [ramp_of_ge hp12 hp2_le1, ramp_of_ge hp12 hp2_leC]
    rw [hinit_eq, hd_last, Nat.cast_one, div_one, div_one]
    have hramp_C : ramp (last.1 : ℚ) (last.2 : ℚ) (cVal k : ℚ) = (cVal k : ℚ) - (last.1 : ℚ) := by
      rw [hlast2']
      exact ramp_of_ge (by exact_mod_cast (by omega : last.1 ≤ cVal k)) le_rfl
    have hramp_sub : ramp (last.1 : ℚ) (last.2 : ℚ) ((cVal k : ℚ) - 200 / (g : ℚ)) =
        ((cVal k : ℚ) - 200 / (g : ℚ)) - (last.1 : ℚ) := by
      unfold ramp
      have hpos : (0 : ℚ) ≤ 200 / (g : ℚ) := by positivity
      rw [hlast2', min_eq_left (by linarith)]
      exact max_eq_right (by linarith)
    rw [hramp_C, hramp_sub]
    ring

/-- Step-Integral Potential Theorem:
    For ALL g >= 21, ALL k <= 35, and ALL digraphs G on n vertices with girth >= g and
    200 * n < cVal k * g, we have tau G <= k! -/
theorem step_integral_tau_bound
    {tauFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {alphaFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {HasGirth : ∀ n : ℕ, Digraph (Fin n) → ℕ → Prop}
    (hTauAlpha : ∀ n (G : Digraph (Fin n)), tauFn n G + alphaFn n G = n)
    (hBFS : ∀ g, 2 ≤ g → BFSAlphaProp g alphaFn HasGirth)
    (hBase0 : ∀ g n (G : Digraph (Fin n)), HasGirth n G g → n < g → tauFn n G = 0)
    (hBase1 : ∀ g n (G : Digraph (Fin n)), 3 ≤ g → HasGirth n G g → 2 * n < 3 * g → tauFn n G ≤ 1)
    (hBase2 : ∀ g n (G : Digraph (Fin n)), 3 ≤ g → HasGirth n G g →
      2 * (n - g) < 3 * ((g + 1) / 2) → tauFn n G ≤ 2) :
    ∀ k, k ≤ 35 → ∀ g, 21 ≤ g → ∀ n (G : Digraph (Fin n)),
      HasGirth n G g → 200 * n < cVal k * g → tauFn n G ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk35 g hg21 n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro G hg hng
      by_cases hk0 : k = 0
      · subst hk0
        have hlt : n < g := by simp [cVal, cList] at hng; omega
        rw [hBase0 g n G hg hlt]
      · by_cases hk1 : k = 1
        · subst hk1
          have hlt : 2 * n < 3 * g := by simp [cVal, cList] at hng; omega
          exact hBase1 g n G (by omega) hg hlt
        · by_cases hk2 : k = 2
          · subst hk2
            have hlt : 4 * n < 7 * g := by simp [cVal, cList] at hng; omega
            have hlt2 : 2 * (n - g) < 3 * ((g + 1) / 2) := by omega
            exact hBase2 g n G (by omega) hg hlt2
          · have hk3 : 3 ≤ k := by omega
            have hcb : checkBreakpoints k = true := by
              have h2 := (Bool.and_eq_true _ _).mp checkAllSteps_true |>.2
              have hmem : k - 3 ∈ List.range 33 := List.mem_range.mpr (by omega)
              have hres := List.all_eq_true.mp h2 (k - 3) hmem
              have hadd : k - 3 + 3 = k := by omega
              rwa [hadd] at hres
            -- Unpack the 7 boolean checks from checkBreakpoints k = true:
            unfold checkBreakpoints at hcb
            simp only [Bool.and_eq_true] at hcb
            obtain ⟨⟨⟨⟨⟨⟨hhead, hlast⟩, hstrict_b⟩, hcont_b⟩, hdenom_b⟩, hlast_b⟩, hsum_b⟩ := hcb
            set C := cVal k
            set bp := bpList k
            set ps := pairList bp
            have hhead' : bp.head? = some 0 := beq_iff_eq.mp hhead
            have hlast' : bp.getLast? = some C := beq_iff_eq.mp hlast
            have hstrict : ∀ p ∈ ps, p.1 < p.2 := fun p hp =>
              of_decide_eq_true (List.all_eq_true.mp hstrict_b p hp)
            have hcont : ∀ j < k, cVal j ∈ bp ∧ C - cVal j ∈ bp := by
              intro j hj
              have h1 := List.all_eq_true.mp hcont_b j (List.mem_range.mpr hj)
              simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
              exact h1
            have hdenom_le : ∀ p ∈ ps, Tcount k (p.1 + p.2) + Tcount k (2 * C - (p.1 + p.2)) ≤ k := by
              intro p hp
              have h1 := List.all_eq_true.mp hdenom_b p hp
              simp only [Bool.and_eq_true] at h1
              exact of_decide_eq_true h1.1
            have hdiv_L36 : ∀ p ∈ ps,
                L36 % (k + 1 - Tcount k (p.1 + p.2) - Tcount k (2 * C - (p.1 + p.2))) = 0 := by
              intro p hp
              have h1 := List.all_eq_true.mp hdenom_b p hp
              simp only [Bool.and_eq_true] at h1
              exact of_decide_eq_true h1.2
            have hsum_nat_lt : ps.foldl (fun (acc : ℕ) p =>
                let d : ℕ := k + 1 - Tcount k (p.1 + p.2) - Tcount k (2 * C - (p.1 + p.2))
                acc + (p.2 - p.1) * (L36 / d)) 0 < 200 * L36 := of_decide_eq_true hsum_b
            -- Suppose for contradiction tauFn n G >= k + 1
            by_contra hbad
            push Not at hbad
            have hn1 : 1 ≤ n := by
              by_contra hn0
              have hn_eq : n = 0 := by omega
              subst hn_eq
              have := hBase0 g 0 G hg (by omega)
              omega
            obtain ⟨S, a, hS0, ha0, hmonoS, hstep, _⟩ := hBFS g (by omega) n G hn1 hg
            -- Helper: for any m < n and H on Fin m with girth >= g, and any x : Q with (200*m)/g <= x:
            -- tauFn m H <= Tstep k x!
            have htau_le_Tstep : ∀ (m : ℕ) (H : Digraph (Fin m)), m < n → HasGirth m H g →
                ∀ x : ℚ, (200 * (m : ℚ)) / (g : ℚ) ≤ x → tauFn m H ≤ Tstep k x := by
              intro m H hmn hHg x hmx
              by_cases htk : Tstep k x < k
              · have hxlt : x < (cVal (Tstep k x) : ℚ) := lt_cVal_of_Tstep_lt hk35 rfl htk
                have hmg : 200 * m < cVal (Tstep k x) * g := by
                  have hgpos : (0 : ℚ) < (g : ℚ) := by positivity
                  have h1 : (200 * (m : ℚ)) / (g : ℚ) < (cVal (Tstep k x) : ℚ) := lt_of_le_of_lt hmx hxlt
                  rw [div_lt_iff₀ hgpos] at h1
                  exact_mod_cast h1
                exact ihk (Tstep k x) htk (by omega) g hg21 m H hHg hmg
              · have hle : tauFn m H ≤ k := ihn m hmn H hHg (by omega)
                omega
            -- Helper: no element of bp lies strictly inside (p.1, p.2) for p in ps!
            have hnobp_all : ∀ p ∈ ps, ∀ v ∈ bp, ¬ (p.1 < v ∧ v < p.2) :=
              pairList_no_between bp hstrict
            -- Helper: every p in ps has p.2 <= C!
            have hp2_le_C : ∀ p ∈ ps, p.2 ≤ C := by
              intro p hp
              cases hbp : bp with
              | nil => rw [hbp] at hhead'; cases hhead'
              | cons a tail =>
                have hlast2 : (a :: tail).getLast? = some C := hbp ▸ hlast'
                have hst2 : ∀ q ∈ pairList (a :: tail), q.1 < q.2 := hbp ▸ hstrict
                have hp2_mem : p.2 ∈ a :: tail := pairList_mem_snd (hbp ▸ hp)
                exact pairList_le_last a tail C hlast2 hst2 p.2 hp2_mem
            -- Step 1 & 2: P(0) = 0 and P(C) < 200
            have hP0 : stepPotential k 0 = 0 := stepPotential_zero k
            have hPC_lt : stepPotential k (C : ℚ) < 200 :=
              stepPotential_C_lt hstrict hp2_le_C hdenom_le hdiv_L36 hsum_nat_lt
            -- Step 3: For each i = 1..g-1, 200 / g <= stepPotential k (200*S i / g) - stepPotential k (200*S(i-1) / g)!
            have hstep_P : ∀ i, 1 ≤ i → i ≤ g - 1 →
                (200 : ℚ) / (g : ℚ) ≤ stepPotential k (200 * (S i : ℚ) / (g : ℚ)) - stepPotential k (200 * (S (i - 1) : ℚ) / (g : ℚ)) := by
              intro i hi hig
              obtain ⟨H1, H2, hSi_le, hH1g, hH2g, hH1a, hcut⟩ := hstep i hi hig
              have hMono := (hmonoS i hi hig).1
              have htau1 : tauFn (S (i - 1)) H1 + a (i - 1) = S (i - 1) := by
                have := hTauAlpha (S (i - 1)) H1; rwa [hH1a] at this
              have htau2 := hTauAlpha (n - 1 - S i) H2
              have htauG := hTauAlpha n G
              have hM_ge : k + 1 ≤ (S i - S (i - 1)) + tauFn (S (i - 1)) H1 + tauFn (n - 1 - S i) H2 := by
                omega
              let x : ℚ := 200 * (S (i - 1) : ℚ) / (g : ℚ)
              let y : ℚ := 200 * (S i : ℚ) / (g : ℚ)
              have hgpos : (0 : ℚ) < (g : ℚ) := by positivity
              have hx0 : 0 ≤ x := by positivity
              have hxy : x ≤ y := by
                dsimp [x, y]
                apply div_le_div_of_nonneg_right _ (le_of_lt hgpos)
                have : (S (i - 1) : ℚ) ≤ (S i : ℚ) := Nat.cast_le.mpr hMono
                linarith
              have hyC : y < (C : ℚ) := by
                dsimp [y]
                rw [div_lt_iff₀ hgpos]
                have h1 : 200 * S i < C * g := by omega
                exact_mod_cast h1
              -- First show S i - S (i - 1) >= 1!
              -- Wait: if S i = S (i - 1), then tau1 + tau2 >= k + 1, so Tstep k x + Tstep k (C - y) >= k + 1,
              -- impossible because we can check at any interval containing x (Wait: x = y < C, pick p containing x)!
              -- Actually let's prove 1 <= S i - S (i - 1) cleanly:
              have hS_pos : 1 ≤ S i - S (i - 1) := by
                by_contra h0
                have heqS : S i = S (i - 1) := by omega
                have htau1_le : tauFn (S (i - 1)) H1 ≤ Tstep k x :=
                  htau_le_Tstep (S (i - 1)) H1 (by omega) hH1g x le_rfl
                have htau2_le : tauFn (n - 1 - S i) H2 ≤ Tstep k ((C : ℚ) - y) := by
                  apply htau_le_Tstep (n - 1 - S i) H2 (by omega) hH2g ((C : ℚ) - y)
                  dsimp [y]
                  have h1 : 200 * (n - 1 - S i) + 200 * S i < C * g := by omega
                  have h1Q : (200 * ((n - 1 - S i : ℕ) : ℚ)) + 200 * (S i : ℚ) < (C : ℚ) * (g : ℚ) := by
                    exact_mod_cast h1
                  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hgpos]
                  linarith
                -- Since x = y ∈ [0, C), there exists p ∈ ps with p.1 ≤ x < p.2; pick t ∈ (x, p.2) ⊆ (p.1, p.2)!
                -- Even simpler: pick ANY p ∈ ps with (p.1 : Q) ≤ x ∧ x < (p.2 : Q)!
                have hex_p : ∃ p ∈ ps, (p.1 : ℚ) ≤ x ∧ x < (p.2 : ℚ) := by
                  have hgen : ∀ (l : List ℕ) (h t : ℕ), l.head? = some h → l.getLast? = some t →
                      (h : ℚ) ≤ x → x < (t : ℚ) → ∃ p ∈ pairList l, (p.1 : ℚ) ≤ x ∧ x < (p.2 : ℚ) := by
                    intro l
                    induction l with
                    | nil => intro h _ hh; simp at hh
                    | cons a rest ihl =>
                      cases rest with
                      | nil => intro h t hh ht hx1 hx2; simp at hh ht; subst hh; subst ht; linarith
                      | cons b tail =>
                        intro h t hh ht hx1 hx2
                        simp only [List.head?_cons, Option.some.injEq] at hh
                        subst hh
                        by_cases hxb : x < (b : ℚ)
                        · exact ⟨(a, b), by simp [pairList], hx1, hxb⟩
                        · push Not at hxb
                          have ht' : (b :: tail).getLast? = some t := by
                            simpa [List.getLast?_cons_cons] using ht
                          obtain ⟨p, hp, h1, h2⟩ := ihl b t rfl ht' hxb hx2
                          exact ⟨p, by simp [pairList, hp], h1, h2⟩
                  exact hgen bp 0 C hhead' hlast' (by simpa using hx0) (by simpa [x, y, heqS] using hyC)
                obtain ⟨p, hp, hp1, hp2⟩ := hex_p
                have hstrict_gap : (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ) < (C : ℚ) - y := by
                  dsimp [y]
                  have h1 : 200 * (n - 1 - S i) + 200 * S i < C * g := by omega
                  have h1Q : (200 * ((n - 1 - S i : ℕ) : ℚ)) + 200 * (S i : ℚ) < (C : ℚ) * (g : ℚ) := by
                    exact_mod_cast h1
                  rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hgpos]
                  linarith
                let t' : ℚ := (x + min (p.2 : ℚ) ((C : ℚ) - (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ))) / 2
                have hxy_eq : x = y := by dsimp [x, y]; rw [heqS]
                have ht'_gt_x : x < t' := by
                  dsimp [t']
                  have hmin : x < min (p.2 : ℚ) ((C : ℚ) - (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ)) :=
                    lt_min hp2 (by linarith)
                  linarith
                have ht'_lt_p2 : t' < (p.2 : ℚ) := by
                  dsimp [t']
                  have := min_le_left (p.2 : ℚ) ((C : ℚ) - (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ))
                  linarith
                have ht'_le_gap : (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ) ≤ (C : ℚ) - t' := by
                  dsimp [t']
                  have hmin := min_le_right (p.2 : ℚ) ((C : ℚ) - (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ))
                  have hmin2 : x < min (p.2 : ℚ) ((C : ℚ) - (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ)) :=
                    lt_min hp2 (by linarith)
                  linarith
                have htau1_t' : tauFn (S (i - 1)) H1 ≤ Tstep k t' :=
                  htau_le_Tstep (S (i - 1)) H1 (by omega) hH1g t' (le_of_lt ht'_gt_x)
                have htau2_t' : tauFn (n - 1 - S i) H2 ≤ Tstep k ((C : ℚ) - t') :=
                  htau_le_Tstep (n - 1 - S i) H2 (by omega) hH2g ((C : ℚ) - t') ht'_le_gap
                have hp12 : p.1 < p.2 := hstrict p hp
                have hp2C : p.2 ≤ C := hp2_le_C p hp
                have hT1 : Tcount k (p.1 + p.2) = Tstep k t' :=
                  Tcount_eq_Tstep_of_no_bp hp12
                    (fun j hj => hnobp_all p hp (cVal j) (hcont j hj).1)
                    (lt_of_le_of_lt hp1 ht'_gt_x) ht'_lt_p2
                have hT2 : Tcount k (2 * C - (p.1 + p.2)) = Tstep k ((C : ℚ) - t') := by
                  have hsub_eq : (C - p.2) + (C - p.1) = 2 * C - (p.1 + p.2) := by omega
                  rw [← hsub_eq]
                  apply Tcount_eq_Tstep_of_no_bp (by omega : C - p.2 < C - p.1)
                  · intro j hj hbetw
                    have hcj_leC : cVal j ≤ C := le_of_lt (cVal_strictMono hj hk35)
                    exact hnobp_all p hp (C - cVal j) (hcont j hj).2 (by omega)
                  · rw [Nat.cast_sub hp2C]; linarith
                  · rw [Nat.cast_sub (by omega : p.1 ≤ C)]; linarith
                have hd_le := hdenom_le p hp
                omega
              -- Now M = S i - S (i - 1) >= 1!
              set M := S i - S (i - 1)
              have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
              -- Show term-by-term: (ramp p.1 p.2 y - ramp p.1 p.2 x) / dOf p >= (ramp p.1 p.2 y - ramp p.1 p.2 x) / M!
              have hterm : ∀ p ∈ ps,
                  (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (M : ℚ) ≤
                  (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (stepDenom k p : ℚ) := by
                intro p hp
                have hdiff_nn : 0 ≤ ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x :=
                  ramp_sub_nonneg hxy
                by_cases hdiff0 : ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x = 0
                · rw [hdiff0, zero_div, zero_div]
                · have hdiff_pos : 0 < ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x :=
                    lt_of_le_of_ne hdiff_nn (Ne.symm hdiff0)
                  obtain ⟨hxp2, hp1y⟩ := ramp_sub_pos_bounds (by exact_mod_cast le_of_lt (hstrict p hp)) hdiff_pos
                  -- Pick t in open interval (max x p.1, min y p.2) ⊆ (p.1, p.2) ∩ (x, y)!
                  let lo : ℚ := max x (p.1 : ℚ)
                  let hi : ℚ := min y (p.2 : ℚ)
                  have hlohi : lo < hi := by
                    dsimp [lo, hi]
                    have hx_lt_y : x < y := by
                      dsimp [x, y]
                      apply div_lt_div_of_pos_right _ hgpos
                      have : (S (i - 1) : ℚ) < (S i : ℚ) := by exact_mod_cast (by omega : S (i - 1) < S i)
                      linarith
                    have hp12Q : (p.1 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hstrict p hp
                    exact max_lt (lt_min hx_lt_y hxp2) (lt_min hp1y hp12Q)
                  let t : ℚ := (lo + hi) / 2
                  have hbt : (p.1 : ℚ) < t := by dsimp [t, lo]; linarith [le_max_right x (p.1 : ℚ)]
                  have htb : t < (p.2 : ℚ) := by dsimp [t, hi]; linarith [min_le_right y (p.2 : ℚ)]
                  have hxt : x < t := by dsimp [t, lo]; linarith [le_max_left x (p.1 : ℚ)]
                  have hty : t < y := by dsimp [t, hi]; linarith [min_le_left y (p.2 : ℚ)]
                  have htau1_t : tauFn (S (i - 1)) H1 ≤ Tstep k t :=
                    htau_le_Tstep (S (i - 1)) H1 (by omega) hH1g t (le_of_lt hxt)
                  have htau2_t : tauFn (n - 1 - S i) H2 ≤ Tstep k ((C : ℚ) - t) := by
                    apply htau_le_Tstep (n - 1 - S i) H2 (by omega) hH2g ((C : ℚ) - t)
                    have h1 : 200 * (n - 1 - S i) + 200 * S i < C * g := by omega
                    have h1Q : (200 * ((n - 1 - S i : ℕ) : ℚ)) + 200 * (S i : ℚ) < (C : ℚ) * (g : ℚ) := by
                      exact_mod_cast h1
                    have hgap : (200 * ((n - 1 - S i : ℕ) : ℚ)) / (g : ℚ) < (C : ℚ) - y := by
                      dsimp [y]; rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hgpos]; linarith
                    linarith
                  have hp12 : p.1 < p.2 := hstrict p hp
                  have hp2C : p.2 ≤ C := hp2_le_C p hp
                  have hT1 : Tcount k (p.1 + p.2) = Tstep k t :=
                    Tcount_eq_Tstep_of_no_bp hp12
                      (fun j hj => hnobp_all p hp (cVal j) (hcont j hj).1) hbt htb
                  have hT2 : Tcount k (2 * C - (p.1 + p.2)) = Tstep k ((C : ℚ) - t) := by
                    have hsub_eq : (C - p.2) + (C - p.1) = 2 * C - (p.1 + p.2) := by omega
                    rw [← hsub_eq]
                    apply Tcount_eq_Tstep_of_no_bp (by omega : C - p.2 < C - p.1)
                    · intro j hj hbetw
                      have hcj_leC : cVal j ≤ C := le_of_lt (cVal_strictMono hj hk35)
                      exact hnobp_all p hp (C - cVal j) (hcont j hj).2 (by omega)
                    · rw [Nat.cast_sub hp2C]; linarith
                    · rw [Nat.cast_sub (by omega : p.1 ≤ C)]; linarith
                  have hd_pos : 1 ≤ stepDenom k p := by
                    have h1 := hdenom_le p hp
                    change Tcount k (p.1 + p.2) + Tcount k (2 * cVal k - (p.1 + p.2)) ≤ k at h1
                    unfold stepDenom; omega
                  have hd_le_M : stepDenom k p ≤ M := by
                    change Tcount k (2 * cVal k - (p.1 + p.2)) = Tstep k ((C : ℚ) - t) at hT2
                    unfold stepDenom; omega
                  have hdposQ : (0 : ℚ) < (stepDenom k p : ℚ) := by positivity
                  exact div_le_div_of_nonneg_left hdiff_nn hdposQ (Nat.cast_le.mpr hd_le_M)
              -- Sum hterm over p in ps!
              have hsum_step :
                  ((ps.map fun p => (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (M : ℚ)).sum) ≤
                  ((ps.map fun p => (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (stepDenom k p : ℚ)).sum) :=
                sum_map_le_sum_map ps _ _ hterm
              have hmap_sub : ∀ (f g : ℕ × ℕ → ℚ) (l : List (ℕ × ℕ)),
                  (l.map fun p => f p - g p).sum = (l.map f).sum - (l.map g).sum := by
                intro f g l
                induction l with
                | nil => simp
                | cons p rest ihp => simp only [List.map_cons, List.sum_cons, ihp]; ring
              have hmap_div : ∀ (f : ℕ × ℕ → ℚ) (c : ℚ) (l : List (ℕ × ℕ)),
                  (l.map fun p => f p / c).sum = (l.map f).sum / c := by
                intro f c l
                induction l with
                | nil => simp
                | cons p rest ihp => simp only [List.map_cons, List.sum_cons, ihp]; ring
              have hRHS_eq : ((ps.map fun p => (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (stepDenom k p : ℚ)).sum) =
                  stepPotential k y - stepPotential k x := by
                unfold stepPotential
                have h1 : (ps.map fun p => (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (stepDenom k p : ℚ)) =
                    (ps.map fun p => ramp (p.1 : ℚ) (p.2 : ℚ) y / (stepDenom k p : ℚ) - ramp (p.1 : ℚ) (p.2 : ℚ) x / (stepDenom k p : ℚ)) := by
                  congr 1; ext p; ring
                rw [h1, hmap_sub]
              have hLHS_eq : ((ps.map fun p => (ramp (p.1 : ℚ) (p.2 : ℚ) y - ramp (p.1 : ℚ) (p.2 : ℚ) x) / (M : ℚ)).sum) =
                  (y - x) / (M : ℚ) := by
                rw [hmap_div, hmap_sub]
                have hy_sum := sum_ramp_pairList bp y hstrict
                rw [hhead', hlast'] at hy_sum
                have hx_sum := sum_ramp_pairList bp x hstrict
                rw [hhead', hlast'] at hx_sum
                have hy0 : ((0 : ℕ) : ℚ) ≤ y := by push_cast; linarith
                have hx0' : ((0 : ℕ) : ℚ) ≤ x := by push_cast; linarith
                rw [hy_sum hy0 (le_of_lt hyC), hx_sum hx0' (le_of_lt (lt_of_le_of_lt hxy hyC))]
                ring
              have hyx_div : (y - x) / (M : ℚ) = (200 : ℚ) / (g : ℚ) := by
                dsimp [x, y, M]
                have hsub : (S i : ℚ) - (S (i - 1) : ℚ) = ((S i - S (i - 1) : ℕ) : ℚ) :=
                  (Nat.cast_sub hMono).symm
                have hMne : ((S i - S (i - 1) : ℕ) : ℚ) ≠ 0 := ne_of_gt hMpos
                calc (200 * (S i : ℚ) / (g : ℚ) - 200 * (S (i - 1) : ℚ) / (g : ℚ)) / ((S i - S (i - 1) : ℕ) : ℚ)
                    = (200 * ((S i : ℚ) - (S (i - 1) : ℚ)) / (g : ℚ)) / ((S i - S (i - 1) : ℕ) : ℚ) := by ring
                  _ = (200 * ((S i - S (i - 1) : ℕ) : ℚ) / (g : ℚ)) / ((S i - S (i - 1) : ℕ) : ℚ) := by rw [hsub]
                  _ = 200 / (g : ℚ) := by field_simp
              rw [hLHS_eq, hRHS_eq, hyx_div] at hsum_step
              exact hsum_step
            -- Step 4: Telescope over i = 1..g-1!
            have htelescope : ∀ m, m ≤ g - 1 →
                (m : ℚ) * ((200 : ℚ) / (g : ℚ)) ≤ stepPotential k (200 * (S m : ℚ) / (g : ℚ)) := by
              intro m
              induction m with
              | zero =>
                intro _
                rw [hS0, Nat.cast_zero, zero_mul, mul_zero, zero_div, hP0]
              | succ m ihm =>
                intro hm
                have h1 := ihm (by omega)
                have h2 := hstep_P (m + 1) (by omega) hm
                have hsub : m + 1 - 1 = m := by omega
                rw [hsub] at h2
                rw [Nat.cast_add, Nat.cast_one]
                linarith
            have htot := htelescope (g - 1) le_rfl
            -- Step 5: Upper bound stepPotential k (200 * S(g-1) / g) <= stepPotential k (C - 200/g) = stepPotential k C - 200/g!
            have hSg1_le : S (g - 1) ≤ n - 1 := by
              obtain ⟨_, _, hle, _, _, _, _⟩ := hstep (g - 1) (by omega) le_rfl
              exact hle
            have hx_end_le : 200 * (S (g - 1) : ℚ) / (g : ℚ) ≤ (C : ℚ) - (200 : ℚ) / (g : ℚ) := by
              have hgpos : (0 : ℚ) < (g : ℚ) := by positivity
              have h1 : 200 * S (g - 1) + 200 ≤ 200 * n := by omega
              have h2 : 200 * S (g - 1) + 200 < C * g := by omega
              have h2Q : 200 * (S (g - 1) : ℚ) + 200 < (C : ℚ) * (g : ℚ) := by exact_mod_cast h2
              rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hgpos]
              linarith
            have hP_end : stepPotential k ((C : ℚ) - (200 : ℚ) / (g : ℚ)) =
                stepPotential k (C : ℚ) - (200 : ℚ) / (g : ℚ) :=
              stepPotential_end hg21 hstrict hlast_b
            have hbound1 : ((g - 1 : ℕ) : ℚ) * ((200 : ℚ) / (g : ℚ)) ≤ stepPotential k (C : ℚ) - (200 : ℚ) / (g : ℚ) := by
              calc ((g - 1 : ℕ) : ℚ) * ((200 : ℚ) / (g : ℚ))
                  ≤ stepPotential k (200 * (S (g - 1) : ℚ) / (g : ℚ)) := htot
                _ ≤ stepPotential k ((C : ℚ) - (200 : ℚ) / (g : ℚ)) := stepPotential_mono k hx_end_le
                _ = stepPotential k (C : ℚ) - (200 : ℚ) / (g : ℚ) := hP_end
            have hLHS_simp : ((g - 1 : ℕ) : ℚ) * ((200 : ℚ) / (g : ℚ)) + (200 : ℚ) / (g : ℚ) = 200 := by
              have hgne : (g : ℚ) ≠ 0 := by positivity
              rw [Nat.cast_sub (by omega : 1 ≤ g)]
              push_cast
              field_simp
              ring
            linarith

/-! ### Part 6: Computable Exact (I3 + LA + L2) DP Verifier (for 4 <= g <= 20) -/

/-- Scan upward from b with fuel to find smallest b <= m such that b = m or 1 + aPrev + tbl[m - 1 - b] < K. -/
def scanNextS (tbl : Array ℕ) (m K aPrev : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | fuel + 1, b =>
    if b < m then
      if K ≤ 1 + aPrev + tbl.getD (m - 1 - b) 0 then
        scanNextS tbl m K aPrev fuel (b + 1)
      else b
    else m

lemma scanNextS_le {tbl : Array ℕ} {m K aPrev : ℕ} :
    ∀ fuel b s, b ≤ s → s < m → 1 + aPrev + tbl.getD (m - 1 - s) 0 < K →
      scanNextS tbl m K aPrev fuel b ≤ s := by
  intro fuel
  induction fuel with
  | zero => intro b s hbs _ _; exact hbs
  | succ fuel ih =>
    intro b s hbs hsm hok
    simp only [scanNextS]
    have hbm : b < m := by omega
    rw [if_pos hbm]
    split_ifs with hcond
    · have hbs' : b < s := by
        by_contra hge
        have hEq : b = s := by omega
        subst hEq
        omega
      exact ih (b + 1) s (by omega) hsm hok
    · exact hbs

def iterMinS (tbl : Array ℕ) (m K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let prev := iterMinS tbl m K i
    if prev < m then
      scanNextS tbl m K (tbl.getD prev 0) (m - prev) prev
    else m

def checkAlphaRow (g : ℕ) (tbl : Array ℕ) (m : ℕ) : Bool :=
  let K := tbl.getD m 0
  if K == 0 then true
  else if m < g then K ≤ m
  else if 2 * m < 3 * g then K ≤ m - 1
  else if 2 * (m - g) < 3 * ((g + 1) / 2) then K ≤ m - 2
  else iterMinS tbl m K (g - 1) == m

def checkAlphaTable (g : ℕ) (tbl : Array ℕ) : Bool :=
  ((List.range (tbl.size - 1)).all fun i => tbl.getD i 0 ≤ tbl.getD (i + 1) 0) &&
  ((List.range tbl.size).all fun m => checkAlphaRow g tbl m)

/-- Soundness of computable exact (I3 + LA + L2) DP verifier! -/
theorem alpha_table_sound {g : ℕ} (hg4 : 4 ≤ g) (tbl : Array ℕ)
    (hcheck : checkAlphaTable g tbl = true)
    {tauFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {alphaFn : ∀ n : ℕ, Digraph (Fin n) → ℕ}
    {HasGirth : ∀ n : ℕ, Digraph (Fin n) → ℕ → Prop}
    (hTauAlpha : ∀ n (G : Digraph (Fin n)), tauFn n G + alphaFn n G = n)
    (hBFS : BFSAlphaProp g alphaFn HasGirth)
    (hBase0 : ∀ n (G : Digraph (Fin n)), HasGirth n G g → n < g → tauFn n G = 0)
    (hBase1 : ∀ n (G : Digraph (Fin n)), HasGirth n G g → 2 * n < 3 * g → tauFn n G ≤ 1)
    (hBase2 : ∀ n (G : Digraph (Fin n)), HasGirth n G g →
      2 * (n - g) < 3 * ((g + 1) / 2) → tauFn n G ≤ 2) :
    ∀ m, m < tbl.size → ∀ (G : Digraph (Fin m)), HasGirth m G g →
      tbl.getD m 0 ≤ alphaFn m G := by
  unfold checkAlphaTable at hcheck
  simp only [Bool.and_eq_true] at hcheck
  have hmono_step : ∀ i, 1 ≤ i → i ≤ tbl.size - 1 → tbl.getD (i - 1) 0 ≤ tbl.getD i 0 := by
    intro i hi hle
    have h1 := List.all_eq_true.mp hcheck.1 (i - 1) (List.mem_range.mpr (by omega))
    have hadd : i - 1 + 1 = i := by omega
    rw [hadd] at h1
    exact of_decide_eq_true h1
  have htbl_mono : ∀ u v, u ≤ v → v < tbl.size → tbl.getD u 0 ≤ tbl.getD v 0 :=
    fun u v huv hv => mono_le_of_step (a := fun i => tbl.getD i 0) (m := tbl.size - 1) hmono_step u v huv (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G hg
    have hrow : checkAlphaRow g tbl m = true :=
      List.all_eq_true.mp hcheck.2 m (List.mem_range.mpr hm)
    unfold checkAlphaRow at hrow
    set K := tbl.getD m 0
    by_cases hK0 : K = 0
    · omega
    · simp only [beq_iff_eq, hK0, ↓reduceIte] at hrow
      by_cases hmg : m < g
      · rw [if_pos hmg] at hrow
        have hle : K ≤ m := of_decide_eq_true hrow
        have h0 := hBase0 m G hg hmg
        have hta := hTauAlpha m G
        omega
      · rw [if_neg hmg] at hrow
        by_cases h1 : 2 * m < 3 * g
        · rw [if_pos h1] at hrow
          have hle : K ≤ m - 1 := of_decide_eq_true hrow
          have ht := hBase1 m G hg h1
          have hta := hTauAlpha m G
          omega
        · rw [if_neg h1] at hrow
          by_cases h2 : 2 * (m - g) < 3 * ((g + 1) / 2)
          · rw [if_pos h2] at hrow
            have hle : K ≤ m - 2 := of_decide_eq_true hrow
            have ht := hBase2 m G hg h2
            have hta := hTauAlpha m G
            omega
          · rw [if_neg h2] at hrow
            have hiter : iterMinS tbl m K (g - 1) = m := of_decide_eq_true hrow
            by_contra hbad
            push Not at hbad
            have hm1 : 1 ≤ m := by omega
            obtain ⟨S, a, hS0, _, hmonoS, hstep, _⟩ := hBFS m G hm1 hg
            have hle_S : ∀ i, i ≤ g - 1 → iterMinS tbl m K i ≤ S i := by
              intro i
              induction i with
              | zero => intro _; simp [iterMinS]
              | succ i ihi =>
                intro hig
                have hprev : iterMinS tbl m K i ≤ S i := ihi (by omega)
                have hstep_i := hstep (i + 1) (by omega) hig
                have hsub : i + 1 - 1 = i := by omega
                rw [hsub] at hstep_i
                obtain ⟨H1, H2, hSi1_le, hH1g, hH2g, hH1a, hcut⟩ := hstep_i
                have hSi_le_Si1 : S i ≤ S (i + 1) := by
                  have := (hmonoS (i + 1) (by omega) hig).1
                  rwa [hsub] at this
                have hSi_lt : S i < m := by omega
                have hprev_lt : iterMinS tbl m K i < m := by omega
                simp only [iterMinS, hprev_lt, ↓reduceIte]
                have ha1 : tbl.getD (S i) 0 ≤ a i := by
                  have := ih (S i) hSi_lt (by omega) H1 hH1g
                  rwa [hH1a] at this
                have ha2 : tbl.getD (m - 1 - S (i + 1)) 0 ≤ alphaFn (m - 1 - S (i + 1)) H2 :=
                  ih (m - 1 - S (i + 1)) (by omega) (by omega) H2 hH2g
                have hmono_prev : tbl.getD (iterMinS tbl m K i) 0 ≤ tbl.getD (S i) 0 :=
                  htbl_mono _ _ hprev (by omega)
                have hok : 1 + tbl.getD (iterMinS tbl m K i) 0 + tbl.getD (m - 1 - S (i + 1)) 0 < K := by
                  omega
                exact scanNextS_le (m - iterMinS tbl m K i) (iterMinS tbl m K i) (S (i + 1))
                  (by omega) (by omega) hok
            have hfin := hle_S (g - 1) le_rfl
            obtain ⟨_, _, hSg1_le, _, _, _, _⟩ := hstep (g - 1) (by omega) le_rfl
            omega

end MO293884.Analytic

-- ==================== Mod5_Main.lean ====================
namespace MO293884.Main

open OMA.S_mo_293884
open MO293884.BFS
open MO293884.GraphBounds
open MO293884.Coding
open MO293884.Analytic

/-! ### Part 1: Cast helpers, BFSAlphaProp bridge, and induced prefix subgraph -/

private def castDigraph {m1 m2 : ℕ} (h : m1 = m2) (G : Digraph (Fin m1)) : Digraph (Fin m2) :=
  h ▸ G

private lemma alpha_castDigraph {m1 m2 : ℕ} (h : m1 = m2) (G : Digraph (Fin m1)) :
    alpha (castDigraph h G) = alpha G := by
  subst h
  rfl

private lemma hasGirthAtLeast_castDigraph {m1 m2 g : ℕ} (h : m1 = m2) (G : Digraph (Fin m1))
    (hg : HasGirthAtLeast G g) : HasGirthAtLeast (castDigraph h G) g := by
  subst h
  exact hg

private lemma bfsAlphaProp_of_girth (g : ℕ) (hg2 : 2 ≤ g) :
    BFSAlphaProp g (fun _ G => alpha G) (fun _ G g' => HasGirthAtLeast G g') := by
  intro n G hn hg
  obtain ⟨U, W, hU1, hUmono, hcard, hcut⟩ := bfs_layer_cut G hg2 hn hg
  let S : ℕ → ℕ := fun i => (U (i + 1)).card
  let a : ℕ → ℕ := fun i => alpha (inducedFinset G (U (i + 1)))
  refine ⟨S, a, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S, hU1]
  · have hle : alpha (inducedFinset G (U 1)) ≤ (U 1).card := by
      have := tau_add_alpha (inducedFinset G (U 1))
      omega
    have h0 : (U 1).card = 0 := by simp [hU1]
    change alpha (inducedFinset G (U 1)) = 0
    omega
  · intro i hi hig
    have hsub : U i ⊆ U (i + 1) := hUmono i hi
    have hEq : i - 1 + 1 = i := Nat.sub_add_cancel hi
    constructor
    · change (U (i - 1 + 1)).card ≤ (U (i + 1)).card
      rw [hEq]
      exact Finset.card_le_card hsub
    · change alpha (inducedFinset G (U (i - 1 + 1))) ≤ alpha (inducedFinset G (U (i + 1)))
      rw [hEq]
      exact alpha_inducedFinset_mono G hsub
  · intro i hi hig
    have hEq1 : (U i).card = S (i - 1) := by
      dsimp [S]
      rw [Nat.sub_add_cancel hi]
    have hcard_i := hcard i hi
    have hSi_le : S i ≤ n - 1 := by dsimp [S]; omega
    have hEq2 : (W i).card = n - 1 - S i := by dsimp [S]; omega
    refine ⟨castDigraph hEq1 (inducedFinset G (U i)),
      castDigraph hEq2 (inducedFinset G (W i)), hSi_le, ?_, ?_, ?_, ?_⟩
    · exact hasGirthAtLeast_castDigraph hEq1 _ (hasGirthAtLeast_inducedFinset (U i) hg)
    · exact hasGirthAtLeast_castDigraph hEq2 _ (hasGirthAtLeast_inducedFinset (W i) hg)
    · dsimp only
      rw [alpha_castDigraph]
      dsimp [a]
      rw [Nat.sub_add_cancel hi]
    · dsimp only
      rw [alpha_castDigraph]
      have hcut_i := hcut i hi hig
      dsimp [a]
      rw [Nat.sub_add_cancel hi]
      exact hcut_i
  · intro i hi hig
    have hcard_i := hcard i hi
    refine ⟨inducedFinset G (U (i + 1)), by dsimp [S]; omega,
      hasGirthAtLeast_inducedFinset (U (i + 1)) hg, rfl⟩

private lemma induced_prefix_alpha {n m g : ℕ} (G : Digraph (Fin n)) (hmn : m ≤ n)
    (hg : HasGirthAtLeast G g) :
    ∃ H : Digraph (Fin m), HasGirthAtLeast H g ∧ alpha H ≤ alpha G := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hmn)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hmn), Finset.card_univ, Fintype.card_fin]
  refine ⟨castDigraph hcard (inducedFinset G S), ?_, ?_⟩
  · exact hasGirthAtLeast_castDigraph hcard _ (hasGirthAtLeast_inducedFinset S hg)
  · rw [alpha_castDigraph]
    exact alpha_inducedFinset_le_alpha G S

private lemma tau_step_integral {k g n : ℕ} (hk : k ≤ 35) (hg21 : 21 ≤ g)
    (G : Digraph (Fin n)) (hg : HasGirthAtLeast G g) (hng : 200 * n < cVal k * g) :
    tau G ≤ k :=
  step_integral_tau_bound
    (tauFn := fun _ H => tau H)
    (alphaFn := fun _ H => alpha H)
    (HasGirth := fun _ H g' => HasGirthAtLeast H g')
    (fun _ H => tau_add_alpha H)
    (fun g' hg' => bfsAlphaProp_of_girth g' hg')
    (fun _ _ H hH hlt => tau_eq_zero_of_lt_girth H hH hlt)
    (fun _ _ H hg3 hH hlt => tau_le_one_of_three_girth_gt_two_n H hg3 hH hlt)
    (fun _ _ H hg3 hH hlt => tau_le_two_of_lemma2 H hg3 hH hlt)
    k hk g hg21 n G hg hng

private lemma varshamov_of_real_bound {n g : ℕ} (G : Digraph (Fin n))
    (hg3 : 3 ≤ g) (hgn : g ≤ n)
    (hbound : (n : ℝ) ≤
      ((g - 2 : ℕ) : ℝ) / ((272 : ℝ) / 100) *
        (2 : ℝ) ^ ((alpha G : ℝ) / ((g - 2 : ℕ) : ℝ))) :
    2 ^ tau G ≤ A n g := by
  set r := g - 2
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n - 1 := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have h272 : (0 : ℝ) < (272 : ℝ) / 100 := by norm_num
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n 1
  have hbase : (272 : ℝ) / 100 * ((n - 1 : ℕ) : ℝ) / (r : ℝ) ≤
      (2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ)) := by
    have h1 : (272 : ℝ) / 100 * (n : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt h272)
      have hsimp : (272 : ℝ) / 100 * ((r : ℝ) / ((272 : ℝ) / 100) * (2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ))) =
          (r : ℝ) * (2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ)) := by ring
      linarith
    rw [div_le_iff₀ hrpos]
    nlinarith
  have hpow : ((272 : ℝ) / 100 * ((n - 1 : ℕ) : ℝ) / (r : ℝ)) ^ r ≤
      ((2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ))) ^ r :=
    pow_le_pow_left₀ (by positivity) hbase r
  have hpow_eq : ((2 : ℝ) ^ ((alpha G : ℝ) / (r : ℝ))) ^ r = ((2 ^ alpha G : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_mul_cancel₀ _ (ne_of_gt hrpos), Real.rpow_natCast]
    norm_cast
  have hvol := hammingVol_lt_exp_bound hr1 hrn
  have hvol_lt_R : (hammingVol (n - 1) r : ℝ) < ((2 ^ alpha G : ℕ) : ℝ) := by
    linarith [hvol, hpow, hpow_eq]
  have hvol_lt : hammingVol (n - 1) (g - 2) < 2 ^ alpha G := by
    exact_mod_cast hvol_lt_R
  have hta := tau_add_alpha G
  have hvar := varshamov_bound (n := n) (d := g) (r := alpha G) (by omega) (by omega) hvol_lt
  have hnr : n - alpha G = tau G := by omega
  rwa [hnr] at hvar

/-! ### Part 2: Fast computable Hamming volume and universal codingCheck -/

private lemma choose_step (m j : ℕ) :
    m.choose j * (m - j) / (j + 1) = m.choose (j + 1) := by
  have h : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) := by
    have h1 := Nat.choose_succ_right_eq m j
    omega
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos j)]

private def fastVolLoop (m r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, j, c, acc =>
    if j < r then
      let c' := c * (m - j) / (j + 1)
      fastVolLoop m r fuel (j + 1) c' (acc + c')
    else acc

private lemma fastVolLoop_eq (m r : ℕ) :
    ∀ fuel j acc, j + fuel = r →
      fastVolLoop m r fuel j (m.choose j) acc =
        acc + ∑ t ∈ Finset.range fuel, m.choose (j + 1 + t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j acc _
    simp [fastVolLoop]
  | succ fuel ih =>
    intro j acc hsum
    have hjr : j < r := by omega
    simp only [fastVolLoop, hjr, ↓reduceIte, choose_step]
    rw [ih (j + 1) (acc + m.choose (j + 1)) (by omega)]
    rw [Finset.sum_range_succ']
    have hcongr : ∑ t ∈ Finset.range fuel, m.choose (j + 1 + 1 + t) =
        ∑ t ∈ Finset.range fuel, m.choose (j + 1 + (t + 1)) := by
      apply Finset.sum_congr rfl
      intro t _
      congr 1
      omega
    rw [hcongr]
    simp only [Nat.add_zero]
    omega

private def fastVol (m r : ℕ) : ℕ :=
  fastVolLoop m (min m r) (min m r) 0 1 1

private lemma fastVol_eq_hammingVol (m r : ℕ) : fastVol m r = hammingVol m r := by
  unfold fastVol hammingVol
  have h1 := fastVolLoop_eq m (min m r) (min m r) 0 1 (by omega)
  simp only [Nat.choose_zero_right] at h1
  rw [h1]
  have hsum_min : 1 + ∑ t ∈ Finset.range (min m r), m.choose (0 + 1 + t) =
      ∑ j ∈ Finset.range (min m r + 1), m.choose j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right]
    have hcongr : ∑ x ∈ Finset.range (min m r), m.choose (0 + 1 + x) =
        ∑ x ∈ Finset.range (min m r), m.choose (x + 1) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      omega
    rw [hcongr]
    omega
  rw [hsum_min]
  by_cases hmr : m ≤ r
  · rw [min_eq_left hmr]
    apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ r + 1))
    intro j hj hjnot
    simp only [Finset.mem_range] at hj hjnot
    exact Nat.choose_eq_zero_of_lt (by omega)
  · rw [min_eq_right (by omega : r ≤ m)]

private def codingCheckAtom (g n k : ℕ) : Bool :=
  (k == 0) ||
  (g == 1 && k ≤ n) ||
  (g == 2 && 1 ≤ n && k ≤ n - 1) ||
  (k == 1 && g ≤ n) ||
  (k == 2 && 3 * g ≤ 2 * n) ||
  (k == 3 && g ≤ fano7Dist n) ||
  (k == 4 && g ≤ simplex15Dist n) ||
  (k == 5 && g ≤ simplex31Dist n) ||
  (k == 6 && g ≤ simplex63Dist n) ||
  (2 ≤ k && g ≤ rm1Dist (k - 1) n) ||
  (k ≤ 7 && 16 ≤ n && g ≤ 5) ||
  (k ≤ 7 && 21 ≤ n && g ≤ 7) ||
  (k ≤ 8 && 19 ≤ n && g ≤ 7) ||
  (k ≤ 7 && 26 ≤ n && g ≤ 9) ||
  (k ≤ 8 && 28 ≤ n && g ≤ 11) ||
  (k ≤ 9 && 30 ≤ n && g ≤ 9) ||
  (k ≤ 8 && 68 ≤ n && g ≤ 27) ||
  (k ≤ 8 && 69 ≤ n && g ≤ 28) ||
  (k ≤ 8 && 76 ≤ n && g ≤ 30) ||
  (k ≤ 8 && 78 ≤ n && g ≤ 32) ||
  (k ≤ 8 && 86 ≤ n && g ≤ 35) ||
  (2 ≤ n && 2 ≤ g && g - 2 ≤ n - 1 && k ≤ n &&
    (100 * k + 59 * g ≤ 26 * n + 192 ||
     100 * k + 100 * g ≤ 41 * n + 259 ||
     100 * k + 159 * g ≤ 58 * n + 360 ||
     100 * k + 233 * g ≤ 73 * n + 493)) ||
  (2 ≤ g && k ≤ n && fastVol (n - 1) (g - 2) < 2 ^ (n - k))

private def codingCheckEP (g n k : ℕ) : Bool :=
  codingCheckAtom g n k ||
  (g % 2 == 0 && 2 ≤ g && 1 ≤ n && codingCheckAtom (g - 1) (n - 1) k)

private def codingCheck (g n k : ℕ) : Bool :=
  codingCheckEP g n k ||
  (k == 7 && 64 ≤ n && 33 ≤ g && codingCheckEP (g - 32) (n - 64) 7)

private lemma code_mono {n0 k0 g0 n k g : ℕ} (h : 2 ^ k0 ≤ A n0 g0)
    (hk : k ≤ k0) (hn : n0 ≤ n) (hg : g ≤ g0) : 2 ^ k ≤ A n g :=
  le_trans (Nat.pow_le_pow_right (by omega) hk)
    (le_trans h (le_trans (A_mono_len hn) (A_mono_dist hg)))

private lemma coding_of_atom {g n k : ℕ} (hg1 : 1 ≤ g) (h : codingCheckAtom g n k = true) :
    2 ^ k ≤ A n g := by
  unfold codingCheckAtom at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hg2, hkn⟩, hvol⟩
  · rcases h with h | ⟨⟨⟨⟨hn2, hg2⟩, hng⟩, hkn⟩, ((hr1 | hr2) | hr3) | hr4⟩
    · rcases h with h | ⟨⟨hk8, hn86⟩, hg35⟩
      · rcases h with h | ⟨⟨hk8, hn78⟩, hg32⟩
        · rcases h with h | ⟨⟨hk8, hn76⟩, hg30⟩
          · rcases h with h | ⟨⟨hk8, hn69⟩, hg28⟩
            · rcases h with h | ⟨⟨hk8, hn68⟩, hg27⟩
              · rcases h with h | ⟨⟨hk9, hn30⟩, hg9⟩
                · rcases h with h | ⟨⟨hk8, hn28⟩, hg11⟩
                  · rcases h with h | ⟨⟨hk7, hn26⟩, hg9⟩
                    · rcases h with h | ⟨⟨hk8, hn19⟩, hg7⟩
                      · rcases h with h | ⟨⟨hk7, hn21⟩, hg7⟩
                        · rcases h with h | ⟨⟨hk7, hn16⟩, hg5⟩
                          · rcases h with h | ⟨hk2, hrm⟩
                            · rcases h with h | ⟨hk6, hs63⟩
                              · rcases h with h | ⟨hk5, hs31⟩
                                · rcases h with h | ⟨hk4, hs15⟩
                                  · rcases h with h | ⟨hk3, hfano⟩
                                    · rcases h with h | ⟨hk2, h3g⟩
                                      · rcases h with h | ⟨hk1, hgn⟩
                                        · rcases h with (hk0 | ⟨hg1', hkn⟩) | ⟨⟨hg2, hn1⟩, hkn⟩
                                          · subst hk0; simpa using one_le_A n g
                                          · subst hg1'; exact le_trans (Nat.pow_le_pow_right (by omega) hkn) (pow_two_le_A_one n)
                                          · subst hg2; exact le_trans (Nat.pow_le_pow_right (by omega) hkn) (pow_two_le_A_two hn1)
                                        · subst hk1; simpa using two_le_A hg1 hgn
                                      · subst hk2; simpa using four_le_A_of_three_block hg1 h3g
                                    · subst hk3; simpa using eight_le_A_of_fano7 hg1 hfano
                                  · subst hk4; simpa using sixteen_le_A_of_simplex15 hg1 hs15
                                · subst hk5; simpa using thirtytwo_le_A_of_simplex31 hg1 hs31
                              · subst hk6; simpa using sixtyfour_le_A_of_simplex63 hg1 hs63
                            · have hrm' := rm1_le_A (r := k - 1) (n := n) (d := g) (by omega) hg1 hrm
                              have hk_eq : k - 1 + 1 = k := by omega
                              rwa [hk_eq] at hrm'
                          · exact code_mono code_16_7_5 hk7 hn16 hg5
                        · exact code_mono code_21_7_7 hk7 hn21 hg7
                      · exact code_mono code_19_8_7 hk8 hn19 hg7
                    · exact code_mono code_26_7_9 hk7 hn26 hg9
                  · exact code_mono code_28_8_11 hk8 hn28 hg11
                · exact code_mono code_30_9_9 hk9 hn30 hg9
              · exact code_mono code_68_8_27 hk8 hn68 hg27
            · exact code_mono code_69_8_28 hk8 hn69 hg28
          · exact code_mono code_76_8_30 hk8 hn76 hg30
        · exact code_mono code_78_8_32 hk8 hn78 hg32
      · exact code_mono code_86_8_35 hk8 hn86 hg35
    · exact varshamov_rule_3_2 hn2 hg2 hng hkn hr1
    · exact varshamov_rule_2_1 hn2 hg2 hng hkn hr2
    · exact varshamov_rule_3_1 hn2 hg2 hng hkn hr3
    · exact varshamov_rule_5_1 hn2 hg2 hng hkn hr4
  · rw [fastVol_eq_hammingVol] at hvol
    have hvar := varshamov_bound (n := n) (d := g) (r := n - k) hg2 (Nat.sub_le n k) hvol
    have hnk : n - (n - k) = k := by omega
    rwa [hnk] at hvar

private lemma coding_of_ep {g n k : ℕ} (hg1 : 1 ≤ g) (h : codingCheckEP g n k = true) :
    2 ^ k ≤ A n g := by
  unfold codingCheckEP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hatom | ⟨⟨⟨heven, hg2⟩, hn1⟩, hatom⟩
  · exact coding_of_atom hg1 hatom
  · have hprev := coding_of_atom (by omega : 1 ≤ g - 1) hatom
    have hEP := even_parity_extension (n := n - 1) (t := g / 2) (by omega)
    have hn_eq : n - 1 + 1 = n := by omega
    have hg_eq1 : 2 * (g / 2) - 1 = g - 1 := by omega
    have hg_eq2 : 2 * (g / 2) = g := by omega
    rw [hn_eq, hg_eq1, hg_eq2] at hEP
    exact le_trans hprev hEP

private lemma coding_of_check {g n k : ℕ} (hg1 : 1 ≤ g) (h : codingCheck g n k = true) :
    2 ^ k ≤ A n g := by
  unfold codingCheck at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hep | ⟨⟨⟨hk7, hn64⟩, hg33⟩, hep⟩
  · exact coding_of_ep hg1 hep
  · subst hk7
    have h1 : 2 ^ 7 ≤ A 64 32 := by
      have := rm1_le_A (r := 6) (n := 64) (d := 32) (by omega) (by omega) (by decide)
      simpa using this
    have h2 : 2 ^ 7 ≤ A (n - 64) (g - 32) := coding_of_ep (by omega) hep
    have hsum := A_add_len_dist h1 h2
    have hn_eq : 64 + (n - 64) = n := by omega
    have hg_eq : 32 + (g - 32) = g := by omega
    rwa [hn_eq, hg_eq] at hsum

/-! ### Part 3: Verified exact alpha tables for 4 <= g <= 25 -/

private inductive NTree where
  | leaf (v : ℕ)
  | node (l r : NTree)

private def NTree.get : NTree → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, idx =>
    if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => hi ≤ lo
  | d + 1, lo, hi =>
    if hi ≤ lo then true
    else if hi == lo + 1 then f lo
    else
      let mid := (lo + hi) / 2
      allRange f d lo mid && allRange f d mid hi

private lemma allRange_sound {f : ℕ → Bool} :
    ∀ d lo hi, allRange f d lo hi = true → ∀ x, lo ≤ x → x < hi → f x = true
  | 0, lo, hi, h, x, hlo, hhi => by
    simp only [allRange, decide_eq_true_eq] at h
    omega
  | d + 1, lo, hi, h, x, hlo, hhi => by
    simp only [allRange] at h
    split_ifs at h with h1 h2
    · omega
    · simp only [beq_iff_eq] at h2
      have hEq : x = lo := by omega
      subst hEq
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hx : x < (lo + hi) / 2
      · exact allRange_sound d lo ((lo + hi) / 2) h.1 x hlo hx
      · exact allRange_sound d ((lo + hi) / 2) hi h.2 x (by omega) hhi

private def iterMinSFast (tbl inv : NTree) (m K : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let prev := iterMinSFast tbl inv m K i
    if prev < m then
      let aPrev := tbl.get prev
      if K ≤ 1 + aPrev then m
      else max prev (m - inv.get (K - 1 - aPrev))
    else m

private def checkAlphaRowFast (g : ℕ) (tbl inv : NTree) (m : ℕ) : Bool :=
  let K := tbl.get m
  if K == 0 then true
  else if m < g then K ≤ m
  else if 2 * m < 3 * g then K ≤ m - 1
  else if 2 * (m - g) < 3 * ((g + 1) / 2) then K ≤ m - 2
  else m ≤ iterMinSFast tbl inv m K (g - 1)

private def checkAlphaFast (g N : ℕ) (tbl inv : NTree) : Bool :=
  let Kmax := tbl.get (N - 1)
  (1 ≤ N) &&
  allRange (fun i => tbl.get i ≤ tbl.get (i + 1)) 9 0 (N - 1) &&
  allRange (fun a => inv.get a < N && a ≤ tbl.get (inv.get a)) 9 0 (Kmax + 1) &&
  allRange (fun m => checkAlphaRowFast g tbl inv m) 9 0 N

private lemma alpha_fast_sound {g N : ℕ} (hg4 : 4 ≤ g) (tbl inv : NTree)
    (hcheck : checkAlphaFast g N tbl inv = true) :
    ∀ m, m < N → ∀ (G : Digraph (Fin m)), HasGirthAtLeast G g →
      tbl.get m ≤ alpha G := by
  unfold checkAlphaFast at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hN1, hmono_all⟩, hinv_all⟩, hrows_all⟩
  have hmono_step : ∀ i, 1 ≤ i → i ≤ N - 1 → tbl.get (i - 1) ≤ tbl.get i := by
    intro i hi hle
    have h1 := allRange_sound 9 0 (N - 1) hmono_all (i - 1) (by omega) (by omega)
    have hadd : i - 1 + 1 = i := by omega
    rw [hadd] at h1
    exact of_decide_eq_true h1
  have htbl_mono : ∀ u v, u ≤ v → v < N → tbl.get u ≤ tbl.get v :=
    fun u v huv hv => mono_le_of_step (a := fun i => tbl.get i) (m := N - 1) hmono_step u v huv (by omega)
  have hinv_spec : ∀ a, a ≤ tbl.get (N - 1) → inv.get a < N ∧ a ≤ tbl.get (inv.get a) := by
    intro a ha
    have h1 := allRange_sound 9 0 (tbl.get (N - 1) + 1) hinv_all a (by omega) (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G hg
    have hrow := allRange_sound 9 0 N hrows_all m (by omega) hm
    unfold checkAlphaRowFast at hrow
    set K := tbl.get m
    by_cases hK0 : K = 0
    · omega
    · simp only [beq_iff_eq, hK0, ↓reduceIte] at hrow
      by_cases hmg : m < g
      · rw [if_pos hmg] at hrow
        have hle : K ≤ m := of_decide_eq_true hrow
        have h0 := tau_eq_zero_of_lt_girth G hg hmg
        have hta := tau_add_alpha G
        omega
      · rw [if_neg hmg] at hrow
        by_cases h1 : 2 * m < 3 * g
        · rw [if_pos h1] at hrow
          have hle : K ≤ m - 1 := of_decide_eq_true hrow
          have ht := tau_le_one_of_three_girth_gt_two_n G (by omega) hg h1
          have hta := tau_add_alpha G
          omega
        · rw [if_neg h1] at hrow
          by_cases h2 : 2 * (m - g) < 3 * ((g + 1) / 2)
          · rw [if_pos h2] at hrow
            have hle : K ≤ m - 2 := of_decide_eq_true hrow
            have ht := tau_le_two_of_lemma2 G (by omega) hg h2
            have hta := tau_add_alpha G
            omega
          · rw [if_neg h2] at hrow
            have hiter : m ≤ iterMinSFast tbl inv m K (g - 1) := of_decide_eq_true hrow
            by_contra hbad
            push Not at hbad
            have hm1 : 1 ≤ m := by omega
            obtain ⟨S, a, hS0, _, hmonoS, hstep, _⟩ := bfsAlphaProp_of_girth g (by omega) m G hm1 hg
            have hle_S : ∀ i, i ≤ g - 1 → iterMinSFast tbl inv m K i ≤ S i := by
              intro i
              induction i with
              | zero => intro _; simp [iterMinSFast]
              | succ i ihi =>
                intro hig
                have hprev : iterMinSFast tbl inv m K i ≤ S i := ihi (by omega)
                have hstep_i := hstep (i + 1) (by omega) hig
                have hsub : i + 1 - 1 = i := by omega
                rw [hsub] at hstep_i
                obtain ⟨H1, H2, hSi1_le, hH1g, hH2g, hH1a, hcut⟩ := hstep_i
                dsimp only at hH1a hcut
                have hSi_le_Si1 : S i ≤ S (i + 1) := by
                  have := (hmonoS (i + 1) (by omega) hig).1
                  rwa [hsub] at this
                have hSi_lt : S i < m := by omega
                have hprev_lt : iterMinSFast tbl inv m K i < m := by omega
                simp only [iterMinSFast, hprev_lt, ↓reduceIte]
                have ha1 : tbl.get (S i) ≤ a i := by
                  have := ih (S i) hSi_lt (by omega) H1 hH1g
                  rwa [hH1a] at this
                have ha2 : tbl.get (m - 1 - S (i + 1)) ≤ alpha H2 :=
                  ih (m - 1 - S (i + 1)) (by omega) (by omega) H2 hH2g
                have hmono_prev : tbl.get (iterMinSFast tbl inv m K i) ≤ tbl.get (S i) :=
                  htbl_mono _ _ hprev (by omega)
                have hltK : 1 + tbl.get (iterMinSFast tbl inv m K i) + tbl.get (m - 1 - S (i + 1)) < K := by
                  omega
                have hnotK : ¬ (K ≤ 1 + tbl.get (iterMinSFast tbl inv m K i)) := by omega
                rw [if_neg hnotK]
                apply max_le (le_trans hprev hSi_le_Si1)
                set t := K - 1 - tbl.get (iterMinSFast tbl inv m K i)
                have ht_le_Kmax : t ≤ tbl.get (N - 1) := by
                  have hK_le : K ≤ tbl.get (N - 1) := htbl_mono m (N - 1) (by omega) (by omega)
                  omega
                obtain ⟨hinv_lt, hinv_ge⟩ := hinv_spec t ht_le_Kmax
                have hlt_inv : m - 1 - S (i + 1) < inv.get t := by
                  by_contra hge
                  have hle_tbl := htbl_mono (inv.get t) (m - 1 - S (i + 1)) (by omega) (by omega)
                  omega
                omega
            have hfin := hle_S (g - 1) le_rfl
            obtain ⟨_, _, hSg1_le, _, _, _, _⟩ := hstep (g - 1) (by omega) le_rfl
            omega
private def tblTree_4 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 13)) (.node (.leaf 10) (.leaf 15))) (.node (.node (.leaf 7) (.leaf 14)) (.leaf 12))) (.node (.node (.node (.leaf 5) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 12)))) (.node (.node (.node (.node (.leaf 3) (.leaf 13)) (.node (.leaf 10) (.leaf 15))) (.node (.node (.leaf 8) (.leaf 15)) (.leaf 12))) (.node (.node (.node (.leaf 6) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 13))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 13)) (.node (.leaf 10) (.leaf 15))) (.node (.node (.leaf 8) (.leaf 14)) (.leaf 12))) (.node (.node (.node (.leaf 6) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 13)))) (.node (.node (.node (.node (.leaf 4) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 8) (.leaf 15)) (.leaf 12))) (.node (.node (.node (.leaf 7) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 10) (.leaf 15)) (.leaf 13)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 13)) (.node (.leaf 10) (.leaf 15))) (.node (.node (.leaf 7) (.leaf 14)) (.leaf 12))) (.node (.node (.node (.leaf 5) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 13)))) (.node (.node (.node (.node (.leaf 4) (.leaf 13)) (.node (.leaf 11) (.leaf 16))) (.node (.node (.leaf 8) (.leaf 15)) (.leaf 12))) (.node (.node (.node (.leaf 7) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 13))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 13)) (.node (.leaf 10) (.leaf 15))) (.node (.node (.leaf 8) (.leaf 15)) (.leaf 12))) (.node (.node (.node (.leaf 6) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 13)))) (.node (.node (.node (.node (.leaf 5) (.leaf 14)) (.leaf 11)) (.node (.node (.leaf 9) (.leaf 15)) (.leaf 12))) (.node (.node (.node (.leaf 7) (.leaf 14)) (.leaf 12)) (.node (.node (.leaf 10) (.leaf 15)) (.leaf 13)))))))
private def invTree_4 : NTree := (.node (.node (.node (.node (.node (.leaf 0) (.leaf 101)) (.leaf 18)) (.node (.leaf 5) (.leaf 47))) (.node (.node (.leaf 2) (.leaf 30)) (.node (.leaf 10) (.leaf 70)))) (.node (.node (.node (.leaf 1) (.leaf 23)) (.node (.leaf 7) (.leaf 57))) (.node (.node (.leaf 3) (.leaf 37)) (.node (.leaf 13) (.leaf 83)))))
private def tblTree_5 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 20)) (.leaf 14)) (.node (.node (.leaf 9) (.leaf 22)) (.leaf 17))) (.node (.node (.node (.leaf 6) (.leaf 21)) (.leaf 16)) (.node (.node (.leaf 12) (.leaf 23)) (.leaf 18)))) (.node (.node (.node (.node (.leaf 4) (.leaf 20)) (.leaf 15)) (.node (.node (.leaf 11) (.leaf 22)) (.leaf 18))) (.node (.node (.node (.leaf 8) (.leaf 21)) (.leaf 16)) (.node (.node (.leaf 13) (.leaf 24)) (.leaf 19))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 20)) (.leaf 14)) (.node (.node (.leaf 10) (.leaf 22)) (.leaf 17))) (.node (.node (.node (.leaf 7) (.leaf 21)) (.leaf 16)) (.node (.node (.leaf 12) (.leaf 23)) (.leaf 19)))) (.node (.node (.node (.node (.leaf 5) (.leaf 20)) (.leaf 15)) (.node (.node (.leaf 11) (.leaf 23)) (.leaf 18))) (.node (.node (.node (.leaf 9) (.leaf 22)) (.leaf 17)) (.node (.leaf 13) (.leaf 19)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 20)) (.leaf 14)) (.node (.node (.leaf 10) (.leaf 22)) (.leaf 17))) (.node (.node (.node (.leaf 7) (.leaf 21)) (.leaf 16)) (.node (.node (.leaf 12) (.leaf 23)) (.leaf 18)))) (.node (.node (.node (.node (.leaf 4) (.leaf 20)) (.leaf 15)) (.node (.node (.leaf 11) (.leaf 23)) (.leaf 18))) (.node (.node (.node (.leaf 8) (.leaf 21)) (.leaf 16)) (.node (.leaf 13) (.leaf 19))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 20)) (.leaf 14)) (.node (.node (.leaf 10) (.leaf 22)) (.leaf 17))) (.node (.node (.node (.leaf 7) (.leaf 21)) (.leaf 16)) (.node (.node (.leaf 12) (.leaf 23)) (.leaf 19)))) (.node (.node (.node (.node (.leaf 6) (.leaf 21)) (.leaf 15)) (.node (.node (.leaf 11) (.leaf 23)) (.leaf 18))) (.node (.node (.node (.leaf 9) (.leaf 22)) (.leaf 17)) (.node (.leaf 13) (.leaf 19)))))))
private def invTree_5 : NTree := (.node (.node (.node (.node (.node (.leaf 0) (.leaf 40)) (.node (.leaf 12) (.leaf 92))) (.node (.node (.leaf 4) (.leaf 64)) (.leaf 24))) (.node (.node (.node (.leaf 2) (.leaf 52)) (.leaf 17)) (.node (.node (.leaf 7) (.leaf 78)) (.leaf 32)))) (.node (.node (.node (.node (.leaf 1) (.leaf 46)) (.leaf 14)) (.node (.node (.leaf 6) (.leaf 71)) (.leaf 28))) (.node (.node (.node (.leaf 3) (.leaf 58)) (.leaf 20)) (.node (.node (.leaf 9) (.leaf 85)) (.leaf 36)))))
private def tblTree_6 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 25)) (.node (.leaf 16) (.leaf 31))) (.node (.node (.leaf 11) (.leaf 28)) (.leaf 21))) (.node (.node (.node (.leaf 7) (.leaf 27)) (.leaf 19)) (.node (.node (.leaf 14) (.leaf 30)) (.leaf 23)))) (.node (.node (.node (.node (.leaf 4) (.leaf 26)) (.leaf 18)) (.node (.node (.leaf 12) (.leaf 29)) (.leaf 22))) (.node (.node (.node (.leaf 9) (.leaf 27)) (.leaf 20)) (.node (.node (.leaf 15) (.leaf 31)) (.leaf 24))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 25)) (.node (.leaf 17) (.leaf 32))) (.node (.node (.leaf 11) (.leaf 29)) (.leaf 21))) (.node (.node (.node (.leaf 8) (.leaf 27)) (.leaf 19)) (.node (.node (.leaf 14) (.leaf 30)) (.leaf 23)))) (.node (.node (.node (.node (.leaf 5) (.leaf 26)) (.leaf 18)) (.node (.node (.leaf 13) (.leaf 29)) (.leaf 22))) (.node (.node (.node (.leaf 10) (.leaf 28)) (.leaf 20)) (.node (.node (.leaf 16) (.leaf 31)) (.leaf 24)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 25)) (.node (.leaf 17) (.leaf 31))) (.node (.node (.leaf 11) (.leaf 28)) (.leaf 21))) (.node (.node (.node (.leaf 7) (.leaf 27)) (.leaf 19)) (.node (.node (.leaf 14) (.leaf 30)) (.leaf 23)))) (.node (.node (.node (.node (.leaf 5) (.leaf 26)) (.leaf 18)) (.node (.node (.leaf 13) (.leaf 29)) (.leaf 22))) (.node (.node (.node (.leaf 9) (.leaf 28)) (.leaf 20)) (.node (.node (.leaf 15) (.leaf 31)) (.leaf 24))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 25)) (.leaf 17)) (.node (.node (.leaf 12) (.leaf 29)) (.leaf 22))) (.node (.node (.node (.leaf 8) (.leaf 27)) (.leaf 20)) (.node (.node (.leaf 15) (.leaf 30)) (.leaf 24)))) (.node (.node (.node (.node (.leaf 6) (.leaf 26)) (.leaf 19)) (.node (.node (.leaf 13) (.leaf 30)) (.leaf 23))) (.node (.node (.node (.leaf 10) (.leaf 28)) (.leaf 21)) (.node (.node (.leaf 16) (.leaf 31)) (.leaf 25)))))))
private def invTree_6 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 98)) (.leaf 30)) (.node (.leaf 10) (.leaf 59))) (.node (.node (.leaf 4) (.leaf 43)) (.node (.leaf 19) (.leaf 77)))) (.node (.node (.node (.leaf 2) (.leaf 36)) (.node (.leaf 14) (.leaf 68))) (.node (.node (.leaf 7) (.leaf 51)) (.node (.leaf 24) (.leaf 87))))) (.node (.node (.node (.node (.leaf 1) (.leaf 33)) (.node (.leaf 12) (.leaf 63))) (.node (.node (.leaf 5) (.leaf 47)) (.node (.leaf 21) (.leaf 82)))) (.node (.node (.node (.leaf 3) (.leaf 39)) (.node (.leaf 16) (.leaf 72))) (.node (.node (.leaf 8) (.leaf 55)) (.node (.leaf 27) (.leaf 92))))))
private def tblTree_7 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 30)) (.node (.leaf 19) (.leaf 38))) (.node (.node (.leaf 12) (.leaf 34)) (.leaf 25))) (.node (.node (.node (.leaf 7) (.leaf 32)) (.leaf 22)) (.node (.node (.leaf 16) (.leaf 36)) (.leaf 27)))) (.node (.node (.node (.node (.leaf 4) (.leaf 31)) (.node (.leaf 21) (.leaf 39))) (.node (.node (.leaf 14) (.leaf 35)) (.leaf 26))) (.node (.node (.node (.leaf 10) (.leaf 33)) (.leaf 23)) (.node (.node (.leaf 18) (.leaf 37)) (.leaf 29))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 30)) (.node (.leaf 20) (.leaf 39))) (.node (.node (.leaf 13) (.leaf 35)) (.leaf 25))) (.node (.node (.node (.leaf 9) (.leaf 33)) (.leaf 23)) (.node (.node (.leaf 17) (.leaf 37)) (.leaf 28)))) (.node (.node (.node (.node (.leaf 6) (.leaf 31)) (.node (.leaf 21) (.leaf 40))) (.node (.node (.leaf 15) (.leaf 36)) (.leaf 27))) (.node (.node (.node (.leaf 11) (.leaf 34)) (.leaf 24)) (.node (.node (.leaf 18) (.leaf 38)) (.leaf 29)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 30)) (.node (.leaf 19) (.leaf 38))) (.node (.node (.leaf 12) (.leaf 34)) (.leaf 25))) (.node (.node (.node (.leaf 8) (.leaf 32)) (.leaf 22)) (.node (.node (.leaf 16) (.leaf 36)) (.leaf 28)))) (.node (.node (.node (.node (.leaf 5) (.leaf 31)) (.node (.leaf 21) (.leaf 39))) (.node (.node (.leaf 14) (.leaf 35)) (.leaf 26))) (.node (.node (.node (.leaf 10) (.leaf 33)) (.leaf 24)) (.node (.node (.leaf 18) (.leaf 37)) (.leaf 29))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 31)) (.node (.leaf 20) (.leaf 39))) (.node (.node (.leaf 13) (.leaf 35)) (.leaf 26))) (.node (.node (.node (.leaf 9) (.leaf 33)) (.leaf 23)) (.node (.node (.leaf 17) (.leaf 37)) (.leaf 28)))) (.node (.node (.node (.node (.leaf 6) (.leaf 32)) (.leaf 22)) (.node (.node (.leaf 15) (.leaf 36)) (.leaf 27))) (.node (.node (.node (.leaf 11) (.leaf 34)) (.leaf 24)) (.node (.node (.leaf 19) (.leaf 38)) (.leaf 30)))))))
private def invTree_7 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 71)) (.leaf 24)) (.node (.node (.leaf 9) (.leaf 102)) (.leaf 45))) (.node (.node (.node (.leaf 4) (.leaf 86)) (.leaf 34)) (.node (.leaf 16) (.leaf 57)))) (.node (.node (.node (.node (.leaf 2) (.leaf 78)) (.leaf 28)) (.node (.leaf 12) (.leaf 51))) (.node (.node (.node (.leaf 6) (.leaf 94)) (.leaf 39)) (.node (.leaf 20) (.leaf 63))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 74)) (.leaf 26)) (.node (.leaf 10) (.leaf 48))) (.node (.node (.node (.leaf 5) (.leaf 90)) (.leaf 36)) (.node (.leaf 18) (.leaf 60)))) (.node (.node (.node (.node (.leaf 3) (.leaf 82)) (.leaf 31)) (.node (.leaf 14) (.leaf 54))) (.node (.node (.node (.leaf 8) (.leaf 98)) (.leaf 42)) (.node (.leaf 22) (.leaf 67))))))
private def tblTree_8 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 33)) (.node (.leaf 21) (.leaf 44))) (.node (.node (.leaf 13) (.leaf 39)) (.leaf 28))) (.node (.node (.node (.leaf 7) (.leaf 36)) (.node (.leaf 24) (.leaf 46))) (.node (.node (.leaf 17) (.leaf 41)) (.leaf 31)))) (.node (.node (.node (.node (.leaf 4) (.leaf 35)) (.node (.leaf 23) (.leaf 45))) (.node (.node (.leaf 15) (.leaf 40)) (.leaf 29))) (.node (.node (.node (.leaf 10) (.leaf 37)) (.node (.leaf 26) (.leaf 47))) (.node (.node (.leaf 19) (.leaf 43)) (.leaf 32))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 34)) (.node (.leaf 22) (.leaf 44))) (.node (.node (.leaf 14) (.leaf 39)) (.leaf 29))) (.node (.node (.node (.leaf 9) (.leaf 37)) (.node (.leaf 25) (.leaf 47))) (.node (.node (.leaf 18) (.leaf 42)) (.leaf 31)))) (.node (.node (.node (.node (.leaf 6) (.leaf 35)) (.node (.leaf 23) (.leaf 46))) (.node (.node (.leaf 16) (.leaf 41)) (.leaf 30))) (.node (.node (.node (.leaf 11) (.leaf 38)) (.leaf 27)) (.node (.node (.leaf 20) (.leaf 43)) (.leaf 33)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 34)) (.node (.leaf 21) (.leaf 44))) (.node (.node (.leaf 13) (.leaf 39)) (.leaf 28))) (.node (.node (.node (.leaf 8) (.leaf 36)) (.node (.leaf 25) (.leaf 47))) (.node (.node (.leaf 17) (.leaf 42)) (.leaf 31)))) (.node (.node (.node (.node (.leaf 5) (.leaf 35)) (.node (.leaf 23) (.leaf 45))) (.node (.node (.leaf 15) (.leaf 40)) (.leaf 30))) (.node (.node (.node (.leaf 11) (.leaf 38)) (.node (.leaf 26) (.leaf 48))) (.node (.node (.leaf 19) (.leaf 43)) (.leaf 32))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 34)) (.node (.leaf 22) (.leaf 45))) (.node (.node (.leaf 14) (.leaf 40)) (.leaf 29))) (.node (.node (.node (.leaf 10) (.leaf 37)) (.node (.leaf 26) (.leaf 47))) (.node (.node (.leaf 18) (.leaf 42)) (.leaf 32)))) (.node (.node (.node (.node (.leaf 7) (.leaf 36)) (.node (.leaf 24) (.leaf 46))) (.node (.node (.leaf 16) (.leaf 41)) (.leaf 30))) (.node (.node (.node (.leaf 12) (.leaf 38)) (.leaf 27)) (.node (.node (.leaf 20) (.leaf 43)) (.leaf 33)))))))
private def invTree_8 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 59)) (.node (.leaf 22) (.leaf 109))) (.node (.node (.leaf 9) (.leaf 83)) (.leaf 39))) (.node (.node (.node (.leaf 4) (.leaf 71)) (.leaf 30)) (.node (.node (.leaf 15) (.leaf 96)) (.leaf 48)))) (.node (.node (.node (.node (.leaf 2) (.leaf 65)) (.leaf 26)) (.node (.node (.leaf 11) (.leaf 89)) (.leaf 43))) (.node (.node (.node (.leaf 6) (.leaf 77)) (.leaf 34)) (.node (.node (.leaf 18) (.leaf 102)) (.leaf 53))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 62)) (.leaf 24)) (.node (.node (.leaf 10) (.leaf 86)) (.leaf 41))) (.node (.node (.node (.leaf 5) (.leaf 74)) (.leaf 32)) (.node (.node (.leaf 16) (.leaf 99)) (.leaf 50)))) (.node (.node (.node (.node (.leaf 3) (.leaf 68)) (.leaf 28)) (.node (.node (.leaf 13) (.leaf 92)) (.leaf 46))) (.node (.node (.node (.leaf 7) (.leaf 80)) (.leaf 36)) (.node (.node (.leaf 20) (.leaf 105)) (.leaf 56))))))
private def tblTree_9 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 37)) (.leaf 22)) (.node (.leaf 14) (.leaf 30))) (.node (.node (.node (.leaf 8) (.leaf 40)) (.leaf 26)) (.node (.leaf 18) (.leaf 34)))) (.node (.node (.node (.node (.leaf 4) (.leaf 39)) (.leaf 24)) (.node (.leaf 16) (.leaf 32))) (.node (.node (.node (.leaf 11) (.leaf 42)) (.leaf 28)) (.node (.leaf 20) (.leaf 35))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 38)) (.leaf 23)) (.node (.leaf 15) (.leaf 31))) (.node (.node (.node (.leaf 9) (.leaf 41)) (.leaf 27)) (.node (.leaf 19) (.leaf 35)))) (.node (.node (.node (.node (.leaf 6) (.leaf 40)) (.leaf 25)) (.node (.leaf 17) (.leaf 33))) (.node (.node (.leaf 12) (.leaf 29)) (.node (.leaf 21) (.leaf 36)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 38)) (.leaf 23)) (.node (.leaf 14) (.leaf 31))) (.node (.node (.node (.leaf 8) (.leaf 41)) (.leaf 27)) (.node (.leaf 19) (.leaf 34)))) (.node (.node (.node (.node (.leaf 5) (.leaf 39)) (.leaf 25)) (.node (.leaf 16) (.leaf 32))) (.node (.node (.leaf 12) (.leaf 29)) (.node (.leaf 21) (.leaf 36))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 38)) (.leaf 24)) (.node (.leaf 15) (.leaf 32))) (.node (.node (.node (.leaf 10) (.leaf 41)) (.leaf 28)) (.node (.leaf 20) (.leaf 35)))) (.node (.node (.node (.node (.leaf 7) (.leaf 40)) (.leaf 26)) (.node (.leaf 18) (.leaf 33))) (.node (.node (.leaf 13) (.leaf 30)) (.node (.leaf 22) (.leaf 37)))))))
private def invTree_9 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 51)) (.leaf 20)) (.node (.node (.leaf 8) (.leaf 70)) (.leaf 35))) (.node (.node (.node (.leaf 4) (.leaf 61)) (.leaf 27)) (.node (.leaf 13) (.leaf 43)))) (.node (.node (.node (.node (.leaf 2) (.leaf 56)) (.leaf 23)) (.node (.node (.leaf 11) (.leaf 76)) (.leaf 39))) (.node (.node (.node (.leaf 6) (.leaf 65)) (.leaf 31)) (.node (.leaf 16) (.leaf 47))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 54)) (.leaf 22)) (.node (.node (.leaf 10) (.leaf 73)) (.leaf 37))) (.node (.node (.node (.leaf 5) (.leaf 63)) (.leaf 29)) (.node (.leaf 15) (.leaf 45)))) (.node (.node (.node (.node (.leaf 3) (.leaf 58)) (.leaf 25)) (.node (.leaf 12) (.leaf 41))) (.node (.node (.node (.leaf 7) (.leaf 68)) (.leaf 33)) (.node (.leaf 18) (.leaf 49))))))
private def tblTree_10 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 40)) (.leaf 24)) (.node (.node (.leaf 14) (.leaf 47)) (.leaf 32))) (.node (.node (.node (.leaf 8) (.leaf 44)) (.leaf 28)) (.node (.leaf 19) (.leaf 36)))) (.node (.node (.node (.node (.leaf 4) (.leaf 42)) (.leaf 26)) (.node (.leaf 17) (.leaf 34))) (.node (.node (.node (.leaf 11) (.leaf 46)) (.leaf 30)) (.node (.leaf 21) (.leaf 38))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 41)) (.leaf 25)) (.node (.leaf 15) (.leaf 33))) (.node (.node (.node (.leaf 9) (.leaf 45)) (.leaf 29)) (.node (.leaf 20) (.leaf 37)))) (.node (.node (.node (.node (.leaf 6) (.leaf 43)) (.leaf 27)) (.node (.leaf 18) (.leaf 35))) (.node (.node (.node (.leaf 13) (.leaf 46)) (.leaf 31)) (.node (.leaf 23) (.leaf 39)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 41)) (.leaf 24)) (.node (.node (.leaf 15) (.leaf 48)) (.leaf 33))) (.node (.node (.node (.leaf 9) (.leaf 44)) (.leaf 29)) (.node (.leaf 20) (.leaf 37)))) (.node (.node (.node (.node (.leaf 5) (.leaf 43)) (.leaf 27)) (.node (.leaf 17) (.leaf 35))) (.node (.node (.node (.leaf 12) (.leaf 46)) (.leaf 31)) (.node (.leaf 22) (.leaf 39))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 42)) (.leaf 25)) (.node (.leaf 16) (.leaf 34))) (.node (.node (.node (.leaf 10) (.leaf 45)) (.leaf 30)) (.node (.leaf 21) (.leaf 38)))) (.node (.node (.node (.node (.leaf 7) (.leaf 43)) (.leaf 28)) (.node (.leaf 19) (.leaf 36))) (.node (.node (.node (.leaf 13) (.leaf 47)) (.leaf 32)) (.node (.leaf 23) (.leaf 40)))))))
private def invTree_10 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 47)) (.node (.leaf 19) (.leaf 81))) (.node (.node (.leaf 8) (.leaf 63)) (.leaf 32))) (.node (.node (.node (.leaf 4) (.leaf 55)) (.leaf 25)) (.node (.node (.leaf 13) (.leaf 72)) (.leaf 39)))) (.node (.node (.node (.node (.leaf 2) (.leaf 51)) (.leaf 22)) (.node (.node (.leaf 11) (.leaf 67)) (.leaf 36))) (.node (.node (.node (.leaf 6) (.leaf 59)) (.leaf 29)) (.node (.node (.leaf 16) (.leaf 76)) (.leaf 43))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 49)) (.leaf 20)) (.node (.node (.leaf 9) (.leaf 65)) (.leaf 34))) (.node (.node (.node (.leaf 5) (.leaf 57)) (.leaf 27)) (.node (.node (.leaf 14) (.leaf 74)) (.leaf 41)))) (.node (.node (.node (.node (.leaf 3) (.leaf 53)) (.leaf 23)) (.node (.node (.leaf 12) (.leaf 69)) (.leaf 37))) (.node (.node (.node (.leaf 7) (.leaf 61)) (.leaf 30)) (.node (.node (.leaf 17) (.leaf 79)) (.leaf 45))))))
private def tblTree_11 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 42)) (.leaf 25)) (.node (.node (.leaf 15) (.leaf 50)) (.leaf 34))) (.node (.node (.node (.leaf 8) (.leaf 46)) (.leaf 30)) (.node (.leaf 20) (.leaf 38)))) (.node (.node (.node (.node (.leaf 4) (.leaf 44)) (.leaf 27)) (.node (.node (.leaf 17) (.leaf 52)) (.leaf 36))) (.node (.node (.node (.leaf 11) (.leaf 48)) (.leaf 32)) (.node (.leaf 23) (.leaf 40))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 43)) (.leaf 26)) (.node (.node (.leaf 16) (.leaf 51)) (.leaf 35))) (.node (.node (.node (.leaf 10) (.leaf 47)) (.leaf 31)) (.node (.leaf 21) (.leaf 39)))) (.node (.node (.node (.node (.leaf 6) (.leaf 45)) (.leaf 29)) (.node (.node (.leaf 19) (.leaf 53)) (.leaf 37))) (.node (.node (.node (.leaf 13) (.leaf 49)) (.leaf 33)) (.node (.leaf 24) (.leaf 41)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 43)) (.leaf 26)) (.node (.node (.leaf 15) (.leaf 51)) (.leaf 35))) (.node (.node (.node (.leaf 9) (.leaf 47)) (.leaf 30)) (.node (.leaf 21) (.leaf 39)))) (.node (.node (.node (.node (.leaf 5) (.leaf 45)) (.leaf 28)) (.node (.node (.leaf 18) (.leaf 53)) (.leaf 37))) (.node (.node (.node (.leaf 12) (.leaf 49)) (.leaf 33)) (.node (.leaf 23) (.leaf 41))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 44)) (.leaf 27)) (.node (.node (.leaf 17) (.leaf 52)) (.leaf 36))) (.node (.node (.node (.leaf 10) (.leaf 48)) (.leaf 31)) (.node (.leaf 22) (.leaf 40)))) (.node (.node (.node (.node (.leaf 7) (.leaf 46)) (.leaf 29)) (.node (.node (.leaf 19) (.leaf 54)) (.leaf 38))) (.node (.node (.node (.leaf 14) (.leaf 50)) (.leaf 34)) (.node (.leaf 25) (.leaf 42)))))))
private def invTree_11 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 44)) (.node (.leaf 18) (.leaf 75))) (.node (.node (.leaf 8) (.leaf 59)) (.leaf 30))) (.node (.node (.node (.leaf 4) (.leaf 51)) (.node (.leaf 24) (.leaf 83))) (.node (.node (.leaf 13) (.leaf 67)) (.leaf 37)))) (.node (.node (.node (.node (.leaf 2) (.leaf 47)) (.node (.leaf 21) (.leaf 79))) (.node (.node (.leaf 10) (.leaf 63)) (.leaf 33))) (.node (.node (.node (.leaf 6) (.leaf 55)) (.node (.leaf 27) (.leaf 87))) (.node (.node (.leaf 15) (.leaf 71)) (.leaf 40))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 45)) (.node (.leaf 19) (.leaf 77))) (.node (.node (.leaf 9) (.leaf 61)) (.leaf 31))) (.node (.node (.node (.leaf 5) (.leaf 53)) (.node (.leaf 25) (.leaf 85))) (.node (.node (.leaf 14) (.leaf 69)) (.leaf 38)))) (.node (.node (.node (.node (.leaf 3) (.leaf 49)) (.node (.leaf 22) (.leaf 81))) (.node (.node (.leaf 12) (.leaf 65)) (.leaf 35))) (.node (.node (.node (.leaf 7) (.leaf 57)) (.leaf 28)) (.node (.node (.leaf 16) (.leaf 73)) (.leaf 42))))))
private def tblTree_12 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 45)) (.leaf 26)) (.node (.node (.leaf 15) (.leaf 53)) (.leaf 36))) (.node (.node (.node (.leaf 8) (.leaf 49)) (.leaf 31)) (.node (.node (.leaf 21) (.leaf 57)) (.leaf 40)))) (.node (.node (.node (.node (.leaf 4) (.leaf 47)) (.leaf 29)) (.node (.node (.leaf 18) (.leaf 55)) (.leaf 38))) (.node (.node (.node (.leaf 11) (.leaf 51)) (.leaf 33)) (.node (.node (.leaf 23) (.leaf 59)) (.leaf 43))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 46)) (.leaf 27)) (.node (.node (.leaf 16) (.leaf 54)) (.leaf 37))) (.node (.node (.node (.leaf 10) (.leaf 50)) (.leaf 32)) (.node (.node (.leaf 22) (.leaf 58)) (.leaf 41)))) (.node (.node (.node (.node (.leaf 6) (.leaf 48)) (.leaf 30)) (.node (.node (.leaf 19) (.leaf 56)) (.leaf 39))) (.node (.node (.node (.leaf 13) (.leaf 52)) (.leaf 35)) (.node (.node (.leaf 25) (.leaf 60)) (.leaf 44)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 45)) (.leaf 27)) (.node (.node (.leaf 16) (.leaf 53)) (.leaf 36))) (.node (.node (.node (.leaf 9) (.leaf 49)) (.leaf 32)) (.node (.node (.leaf 21) (.leaf 57)) (.leaf 41)))) (.node (.node (.node (.node (.leaf 5) (.leaf 47)) (.leaf 29)) (.node (.node (.leaf 18) (.leaf 55)) (.leaf 39))) (.node (.node (.node (.leaf 12) (.leaf 51)) (.leaf 34)) (.node (.node (.leaf 24) (.leaf 59)) (.leaf 43))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 46)) (.leaf 28)) (.node (.node (.leaf 17) (.leaf 54)) (.leaf 37))) (.node (.node (.node (.leaf 11) (.leaf 50)) (.leaf 33)) (.node (.node (.leaf 23) (.leaf 58)) (.leaf 42)))) (.node (.node (.node (.node (.leaf 7) (.leaf 48)) (.leaf 31)) (.node (.node (.leaf 20) (.leaf 56)) (.leaf 40))) (.node (.node (.node (.leaf 14) (.leaf 52)) (.leaf 35)) (.node (.leaf 25) (.leaf 44)))))))
private def invTree_12 : NTree := (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 41)) (.node (.leaf 17) (.leaf 70))) (.node (.node (.leaf 8) (.leaf 55)) (.node (.leaf 29) (.leaf 86)))) (.node (.node (.node (.leaf 4) (.leaf 48)) (.node (.leaf 23) (.leaf 78))) (.node (.node (.leaf 13) (.leaf 62)) (.node (.leaf 35) (.leaf 94))))) (.node (.node (.node (.node (.leaf 2) (.leaf 45)) (.node (.leaf 20) (.leaf 74))) (.node (.node (.leaf 10) (.leaf 59)) (.node (.leaf 32) (.leaf 90)))) (.node (.node (.node (.leaf 6) (.leaf 52)) (.node (.leaf 26) (.leaf 82))) (.node (.node (.leaf 15) (.leaf 66)) (.leaf 38))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 43)) (.node (.leaf 19) (.leaf 72))) (.node (.node (.leaf 9) (.leaf 57)) (.node (.leaf 30) (.leaf 88)))) (.node (.node (.node (.leaf 5) (.leaf 50)) (.node (.leaf 24) (.leaf 80))) (.node (.node (.leaf 14) (.leaf 64)) (.leaf 36)))) (.node (.node (.node (.node (.leaf 3) (.leaf 46)) (.node (.leaf 22) (.leaf 76))) (.node (.node (.leaf 11) (.leaf 60)) (.node (.leaf 33) (.leaf 92)))) (.node (.node (.node (.leaf 7) (.leaf 53)) (.node (.leaf 27) (.leaf 84))) (.node (.node (.leaf 16) (.leaf 68)) (.leaf 39))))))
private def tblTree_13 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 47)) (.node (.leaf 27) (.leaf 64))) (.node (.node (.leaf 15) (.leaf 56)) (.leaf 37))) (.node (.node (.node (.leaf 8) (.leaf 51)) (.leaf 32)) (.node (.node (.leaf 21) (.leaf 60)) (.leaf 42)))) (.node (.node (.node (.node (.leaf 4) (.leaf 49)) (.node (.leaf 30) (.leaf 66))) (.node (.node (.leaf 18) (.leaf 58)) (.leaf 40))) (.node (.node (.node (.leaf 12) (.leaf 53)) (.leaf 35)) (.node (.node (.leaf 24) (.leaf 62)) (.leaf 45))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 48)) (.node (.leaf 28) (.leaf 65))) (.node (.node (.leaf 17) (.leaf 57)) (.leaf 39))) (.node (.node (.node (.leaf 10) (.leaf 52)) (.leaf 34)) (.node (.node (.leaf 23) (.leaf 61)) (.leaf 44)))) (.node (.node (.node (.node (.leaf 6) (.leaf 50)) (.leaf 31)) (.node (.node (.leaf 20) (.leaf 59)) (.leaf 41))) (.node (.node (.node (.leaf 13) (.leaf 55)) (.leaf 36)) (.node (.node (.leaf 26) (.leaf 63)) (.leaf 46)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 47)) (.node (.leaf 28) (.leaf 64))) (.node (.node (.leaf 16) (.leaf 56)) (.leaf 38))) (.node (.node (.node (.leaf 9) (.leaf 52)) (.leaf 33)) (.node (.node (.leaf 22) (.leaf 60)) (.leaf 43)))) (.node (.node (.node (.node (.leaf 5) (.leaf 50)) (.leaf 30)) (.node (.node (.leaf 19) (.leaf 58)) (.leaf 41))) (.node (.node (.node (.leaf 12) (.leaf 54)) (.leaf 36)) (.node (.node (.leaf 25) (.leaf 62)) (.leaf 45))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 49)) (.node (.leaf 29) (.leaf 65))) (.node (.node (.leaf 18) (.leaf 57)) (.leaf 39))) (.node (.node (.node (.leaf 11) (.leaf 53)) (.leaf 34)) (.node (.node (.leaf 23) (.leaf 61)) (.leaf 44)))) (.node (.node (.node (.node (.leaf 7) (.leaf 51)) (.leaf 32)) (.node (.node (.leaf 21) (.leaf 59)) (.leaf 42))) (.node (.node (.node (.leaf 14) (.leaf 55)) (.leaf 37)) (.node (.node (.leaf 26) (.leaf 63)) (.leaf 46)))))))
private def invTree_13 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 96)) (.leaf 39)) (.node (.leaf 17) (.leaf 66))) (.node (.node (.leaf 8) (.leaf 52)) (.node (.leaf 28) (.leaf 80)))) (.node (.node (.node (.leaf 4) (.leaf 45)) (.node (.leaf 22) (.leaf 73))) (.node (.node (.leaf 12) (.leaf 58)) (.node (.leaf 33) (.leaf 88))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 100)) (.leaf 42)) (.node (.leaf 19) (.leaf 69))) (.node (.node (.leaf 10) (.leaf 55)) (.node (.leaf 30) (.leaf 84)))) (.node (.node (.node (.leaf 6) (.leaf 49)) (.node (.leaf 25) (.leaf 77))) (.node (.node (.leaf 15) (.leaf 62)) (.node (.leaf 36) (.leaf 92)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 98)) (.leaf 41)) (.node (.leaf 18) (.leaf 67))) (.node (.node (.leaf 9) (.leaf 53)) (.node (.leaf 29) (.leaf 82)))) (.node (.node (.node (.leaf 5) (.leaf 47)) (.node (.leaf 23) (.leaf 75))) (.node (.node (.leaf 14) (.leaf 60)) (.node (.leaf 35) (.leaf 90))))) (.node (.node (.node (.node (.leaf 3) (.leaf 44)) (.node (.leaf 21) (.leaf 71))) (.node (.node (.leaf 11) (.leaf 57)) (.node (.leaf 32) (.leaf 86)))) (.node (.node (.node (.leaf 7) (.leaf 50)) (.node (.leaf 26) (.leaf 78))) (.node (.node (.leaf 16) (.leaf 64)) (.node (.leaf 38) (.leaf 94)))))))
private def tblTree_14 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 49)) (.node (.leaf 27) (.leaf 67))) (.node (.node (.leaf 15) (.leaf 58)) (.leaf 38))) (.node (.node (.node (.leaf 8) (.leaf 53)) (.node (.leaf 33) (.leaf 71))) (.node (.node (.leaf 22) (.leaf 62)) (.leaf 43)))) (.node (.node (.node (.node (.leaf 4) (.leaf 51)) (.node (.leaf 30) (.leaf 69))) (.node (.node (.leaf 19) (.leaf 60)) (.leaf 41))) (.node (.node (.node (.leaf 12) (.leaf 55)) (.leaf 36)) (.node (.node (.leaf 25) (.leaf 65)) (.leaf 46))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 50)) (.node (.leaf 29) (.leaf 68))) (.node (.node (.leaf 17) (.leaf 59)) (.leaf 40))) (.node (.node (.node (.leaf 10) (.leaf 54)) (.node (.leaf 34) (.leaf 72))) (.node (.node (.leaf 23) (.leaf 63)) (.leaf 45)))) (.node (.node (.node (.node (.leaf 6) (.leaf 52)) (.node (.leaf 32) (.leaf 70))) (.node (.node (.leaf 20) (.leaf 61)) (.leaf 42))) (.node (.node (.node (.leaf 13) (.leaf 57)) (.leaf 37)) (.node (.node (.leaf 26) (.leaf 66)) (.leaf 47)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 49)) (.node (.leaf 28) (.leaf 67))) (.node (.node (.leaf 16) (.leaf 58)) (.leaf 39))) (.node (.node (.node (.leaf 9) (.leaf 54)) (.node (.leaf 34) (.leaf 71))) (.node (.node (.leaf 22) (.leaf 63)) (.leaf 44)))) (.node (.node (.node (.node (.leaf 5) (.leaf 51)) (.node (.leaf 31) (.leaf 69))) (.node (.node (.leaf 19) (.leaf 61)) (.leaf 42))) (.node (.node (.node (.leaf 13) (.leaf 56)) (.leaf 36)) (.node (.node (.leaf 25) (.leaf 65)) (.leaf 47))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 50)) (.node (.leaf 30) (.leaf 68))) (.node (.node (.leaf 18) (.leaf 59)) (.leaf 40))) (.node (.node (.node (.leaf 11) (.leaf 55)) (.leaf 35)) (.node (.node (.leaf 24) (.leaf 64)) (.leaf 45)))) (.node (.node (.node (.node (.leaf 7) (.leaf 53)) (.node (.leaf 32) (.leaf 70))) (.node (.node (.leaf 21) (.leaf 62)) (.leaf 43))) (.node (.node (.node (.leaf 14) (.leaf 57)) (.leaf 38)) (.node (.node (.leaf 27) (.leaf 66)) (.leaf 48)))))))
private def invTree_14 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 91)) (.leaf 38)) (.node (.leaf 17) (.leaf 63))) (.node (.node (.node (.leaf 8) (.leaf 106)) (.leaf 50)) (.node (.leaf 27) (.leaf 77)))) (.node (.node (.node (.node (.leaf 4) (.leaf 98)) (.leaf 44)) (.node (.leaf 22) (.leaf 70))) (.node (.node (.leaf 12) (.leaf 57)) (.node (.leaf 33) (.leaf 84))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 94)) (.leaf 41)) (.node (.leaf 19) (.leaf 66))) (.node (.node (.leaf 10) (.leaf 53)) (.node (.leaf 30) (.leaf 80)))) (.node (.node (.node (.node (.leaf 6) (.leaf 102)) (.leaf 47)) (.node (.leaf 24) (.leaf 73))) (.node (.node (.leaf 15) (.leaf 60)) (.node (.leaf 35) (.leaf 87)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 92)) (.leaf 40)) (.node (.leaf 18) (.leaf 64))) (.node (.node (.leaf 9) (.leaf 52)) (.node (.leaf 28) (.leaf 78)))) (.node (.node (.node (.node (.leaf 5) (.leaf 100)) (.leaf 46)) (.node (.leaf 23) (.leaf 71))) (.node (.node (.leaf 13) (.leaf 58)) (.node (.leaf 34) (.leaf 85))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 96)) (.leaf 43)) (.node (.leaf 20) (.leaf 68))) (.node (.node (.leaf 11) (.leaf 55)) (.node (.leaf 31) (.leaf 82)))) (.node (.node (.node (.node (.leaf 7) (.leaf 104)) (.leaf 49)) (.node (.leaf 26) (.leaf 75))) (.node (.node (.leaf 16) (.leaf 61)) (.node (.leaf 37) (.leaf 89)))))))
private def tblTree_15 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 50)) (.node (.leaf 28) (.leaf 69))) (.node (.node (.leaf 15) (.leaf 60)) (.leaf 39))) (.node (.node (.node (.leaf 8) (.leaf 55)) (.node (.leaf 34) (.leaf 74))) (.node (.node (.leaf 22) (.leaf 65)) (.leaf 45)))) (.node (.node (.node (.node (.leaf 4) (.leaf 53)) (.node (.leaf 31) (.leaf 72))) (.node (.node (.leaf 19) (.leaf 62)) (.leaf 42))) (.node (.node (.node (.leaf 12) (.leaf 57)) (.node (.leaf 37) (.leaf 76))) (.node (.node (.leaf 25) (.leaf 67)) (.leaf 47))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 51)) (.node (.leaf 30) (.leaf 71))) (.node (.node (.leaf 17) (.leaf 61)) (.leaf 41))) (.node (.node (.node (.leaf 10) (.leaf 56)) (.node (.leaf 35) (.leaf 75))) (.node (.node (.leaf 24) (.leaf 66)) (.leaf 46)))) (.node (.node (.node (.node (.leaf 6) (.leaf 54)) (.node (.leaf 32) (.leaf 73))) (.node (.node (.leaf 21) (.leaf 64)) (.leaf 43))) (.node (.node (.node (.leaf 14) (.leaf 59)) (.node (.leaf 38) (.leaf 77))) (.node (.node (.leaf 27) (.leaf 68)) (.leaf 49)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 51)) (.node (.leaf 29) (.leaf 70))) (.node (.node (.leaf 16) (.leaf 61)) (.leaf 40))) (.node (.node (.node (.leaf 9) (.leaf 56)) (.node (.leaf 35) (.leaf 75))) (.node (.node (.leaf 23) (.leaf 65)) (.leaf 45)))) (.node (.node (.node (.node (.leaf 5) (.leaf 53)) (.node (.leaf 32) (.leaf 72))) (.node (.node (.leaf 20) (.leaf 63)) (.leaf 43))) (.node (.node (.node (.leaf 13) (.leaf 58)) (.node (.leaf 37) (.leaf 77))) (.node (.node (.leaf 26) (.leaf 68)) (.leaf 48))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 52)) (.node (.leaf 30) (.leaf 71))) (.node (.node (.leaf 18) (.leaf 62)) (.leaf 41))) (.node (.node (.node (.leaf 11) (.leaf 57)) (.node (.leaf 36) (.leaf 76))) (.node (.node (.leaf 24) (.leaf 66)) (.leaf 47)))) (.node (.node (.node (.node (.leaf 7) (.leaf 54)) (.node (.leaf 33) (.leaf 73))) (.node (.node (.leaf 21) (.leaf 64)) (.leaf 44))) (.node (.node (.node (.leaf 14) (.leaf 59)) (.node (.leaf 39) (.leaf 78))) (.node (.node (.leaf 27) (.leaf 69)) (.leaf 49)))))))
private def invTree_15 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 86)) (.leaf 37)) (.node (.leaf 17) (.leaf 61))) (.node (.node (.node (.leaf 8) (.leaf 100)) (.leaf 49)) (.node (.leaf 26) (.leaf 73)))) (.node (.node (.node (.node (.leaf 4) (.leaf 93)) (.leaf 43)) (.node (.leaf 21) (.leaf 67))) (.node (.node (.node (.leaf 12) (.leaf 107)) (.leaf 55)) (.node (.leaf 32) (.leaf 80))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 90)) (.leaf 40)) (.node (.leaf 19) (.leaf 64))) (.node (.node (.node (.leaf 10) (.leaf 104)) (.leaf 52)) (.node (.leaf 29) (.leaf 77)))) (.node (.node (.node (.node (.leaf 6) (.leaf 97)) (.leaf 46)) (.node (.leaf 24) (.leaf 70))) (.node (.node (.node (.leaf 14) (.leaf 111)) (.leaf 58)) (.node (.leaf 34) (.leaf 83)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 88)) (.leaf 39)) (.node (.leaf 18) (.leaf 62))) (.node (.node (.node (.leaf 9) (.leaf 102)) (.leaf 50)) (.node (.leaf 28) (.leaf 75)))) (.node (.node (.node (.node (.leaf 5) (.leaf 95)) (.leaf 44)) (.node (.leaf 22) (.leaf 68))) (.node (.node (.node (.leaf 13) (.leaf 109)) (.leaf 56)) (.node (.leaf 33) (.leaf 81))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 92)) (.leaf 41)) (.node (.leaf 20) (.leaf 65))) (.node (.node (.node (.leaf 11) (.leaf 105)) (.leaf 53)) (.node (.leaf 30) (.leaf 78)))) (.node (.node (.node (.node (.leaf 7) (.leaf 98)) (.leaf 47)) (.node (.leaf 25) (.leaf 72))) (.node (.node (.leaf 16) (.leaf 59)) (.node (.leaf 36) (.leaf 85)))))))
private def tblTree_16 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 51)) (.node (.leaf 28) (.leaf 71))) (.node (.node (.leaf 15) (.leaf 61)) (.node (.leaf 40) (.leaf 81)))) (.node (.node (.node (.leaf 8) (.leaf 56)) (.node (.leaf 34) (.leaf 76))) (.node (.node (.leaf 22) (.leaf 66)) (.leaf 45)))) (.node (.node (.node (.node (.leaf 4) (.leaf 53)) (.node (.leaf 31) (.leaf 73))) (.node (.node (.leaf 19) (.leaf 64)) (.node (.leaf 43) (.leaf 83)))) (.node (.node (.node (.leaf 12) (.leaf 59)) (.node (.leaf 37) (.leaf 78))) (.node (.node (.leaf 25) (.leaf 69)) (.leaf 48))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 52)) (.node (.leaf 30) (.leaf 72))) (.node (.node (.leaf 17) (.leaf 62)) (.node (.leaf 41) (.leaf 82)))) (.node (.node (.node (.leaf 10) (.leaf 57)) (.node (.leaf 36) (.leaf 77))) (.node (.node (.leaf 24) (.leaf 68)) (.leaf 47)))) (.node (.node (.node (.node (.leaf 6) (.leaf 55)) (.node (.leaf 33) (.leaf 75))) (.node (.node (.leaf 21) (.leaf 65)) (.node (.leaf 44) (.leaf 84)))) (.node (.node (.node (.leaf 14) (.leaf 60)) (.node (.leaf 39) (.leaf 79))) (.node (.node (.leaf 27) (.leaf 70)) (.leaf 49)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 51)) (.node (.leaf 29) (.leaf 72))) (.node (.node (.leaf 16) (.leaf 62)) (.node (.leaf 41) (.leaf 81)))) (.node (.node (.node (.leaf 9) (.leaf 57)) (.node (.leaf 35) (.leaf 76))) (.node (.node (.leaf 23) (.leaf 67)) (.leaf 46)))) (.node (.node (.node (.node (.leaf 5) (.leaf 54)) (.node (.leaf 32) (.leaf 74))) (.node (.node (.leaf 20) (.leaf 64)) (.node (.leaf 43) (.leaf 83)))) (.node (.node (.node (.leaf 13) (.leaf 59)) (.node (.leaf 38) (.leaf 79))) (.node (.node (.leaf 26) (.leaf 69)) (.leaf 49))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 53)) (.node (.leaf 31) (.leaf 73))) (.node (.node (.leaf 18) (.leaf 63)) (.node (.leaf 42) (.leaf 82)))) (.node (.node (.node (.leaf 11) (.leaf 58)) (.node (.leaf 36) (.leaf 78))) (.node (.node (.leaf 25) (.leaf 68)) (.leaf 47)))) (.node (.node (.node (.node (.leaf 7) (.leaf 55)) (.node (.leaf 34) (.leaf 75))) (.node (.node (.leaf 22) (.leaf 66)) (.leaf 45))) (.node (.node (.node (.leaf 15) (.leaf 61)) (.node (.leaf 39) (.leaf 80))) (.node (.node (.leaf 28) (.leaf 71)) (.leaf 50)))))))
private def invTree_16 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 84)) (.leaf 37)) (.node (.node (.leaf 17) (.leaf 111)) (.leaf 60))) (.node (.node (.node (.leaf 8) (.leaf 97)) (.leaf 48)) (.node (.leaf 26) (.leaf 72)))) (.node (.node (.node (.node (.leaf 4) (.leaf 90)) (.leaf 42)) (.node (.node (.leaf 21) (.leaf 118)) (.leaf 66))) (.node (.node (.node (.leaf 12) (.leaf 104)) (.leaf 54)) (.node (.leaf 31) (.leaf 78))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 87)) (.leaf 39)) (.node (.node (.leaf 19) (.leaf 114)) (.leaf 63))) (.node (.node (.node (.leaf 10) (.leaf 101)) (.leaf 51)) (.node (.leaf 29) (.leaf 75)))) (.node (.node (.node (.node (.leaf 6) (.leaf 94)) (.leaf 45)) (.node (.leaf 23) (.leaf 69))) (.node (.node (.node (.leaf 14) (.leaf 107)) (.leaf 57)) (.node (.leaf 34) (.leaf 81)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 86)) (.leaf 38)) (.node (.node (.leaf 18) (.leaf 112)) (.leaf 61))) (.node (.node (.node (.leaf 9) (.leaf 99)) (.leaf 49)) (.node (.leaf 27) (.leaf 73)))) (.node (.node (.node (.node (.leaf 5) (.leaf 92)) (.leaf 44)) (.node (.leaf 22) (.leaf 67))) (.node (.node (.node (.leaf 13) (.leaf 106)) (.leaf 55)) (.node (.leaf 33) (.leaf 79))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 89)) (.leaf 41)) (.node (.node (.leaf 20) (.leaf 116)) (.leaf 64))) (.node (.node (.node (.leaf 11) (.leaf 102)) (.leaf 52)) (.node (.leaf 30) (.leaf 76)))) (.node (.node (.node (.node (.leaf 7) (.leaf 95)) (.leaf 46)) (.node (.leaf 25) (.leaf 70))) (.node (.node (.node (.leaf 15) (.leaf 109)) (.leaf 58)) (.node (.leaf 35) (.leaf 83)))))))
private def tblTree_17 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 52)) (.node (.leaf 29) (.leaf 74))) (.node (.node (.leaf 16) (.leaf 63)) (.node (.leaf 41) (.leaf 84)))) (.node (.node (.node (.leaf 8) (.leaf 58)) (.node (.leaf 35) (.leaf 79))) (.node (.node (.leaf 23) (.leaf 68)) (.node (.leaf 47) (.leaf 89))))) (.node (.node (.node (.node (.leaf 4) (.leaf 55)) (.node (.leaf 32) (.leaf 76))) (.node (.node (.leaf 19) (.leaf 66)) (.node (.leaf 44) (.leaf 86)))) (.node (.node (.node (.leaf 12) (.leaf 60)) (.node (.leaf 38) (.leaf 81))) (.node (.node (.leaf 26) (.leaf 71)) (.leaf 50))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 54)) (.node (.leaf 31) (.leaf 75))) (.node (.node (.leaf 17) (.leaf 64)) (.node (.leaf 42) (.leaf 85)))) (.node (.node (.node (.leaf 10) (.leaf 59)) (.node (.leaf 37) (.leaf 80))) (.node (.node (.leaf 24) (.leaf 70)) (.node (.leaf 48) (.leaf 90))))) (.node (.node (.node (.node (.leaf 6) (.leaf 56)) (.node (.leaf 34) (.leaf 77))) (.node (.node (.leaf 21) (.leaf 67)) (.node (.leaf 45) (.leaf 87)))) (.node (.node (.node (.leaf 14) (.leaf 62)) (.node (.leaf 40) (.leaf 82))) (.node (.node (.leaf 28) (.leaf 72)) (.leaf 51)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 53)) (.node (.leaf 30) (.leaf 74))) (.node (.node (.leaf 16) (.leaf 64)) (.node (.leaf 42) (.leaf 84)))) (.node (.node (.node (.leaf 9) (.leaf 58)) (.node (.leaf 36) (.leaf 79))) (.node (.node (.leaf 24) (.leaf 69)) (.node (.leaf 47) (.leaf 89))))) (.node (.node (.node (.node (.leaf 5) (.leaf 56)) (.node (.leaf 33) (.leaf 77))) (.node (.node (.leaf 20) (.leaf 66)) (.node (.leaf 45) (.leaf 87)))) (.node (.node (.node (.leaf 13) (.leaf 61)) (.node (.leaf 39) (.leaf 82))) (.node (.node (.leaf 27) (.leaf 72)) (.leaf 50))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 54)) (.node (.leaf 31) (.leaf 76))) (.node (.node (.leaf 18) (.leaf 65)) (.node (.leaf 43) (.leaf 85)))) (.node (.node (.node (.leaf 11) (.leaf 60)) (.node (.leaf 37) (.leaf 80))) (.node (.node (.leaf 25) (.leaf 70)) (.leaf 49)))) (.node (.node (.node (.node (.leaf 7) (.leaf 57)) (.node (.leaf 34) (.leaf 78))) (.node (.node (.leaf 22) (.leaf 68)) (.node (.leaf 46) (.leaf 88)))) (.node (.node (.node (.leaf 15) (.leaf 62)) (.node (.leaf 40) (.leaf 83))) (.node (.node (.leaf 28) (.leaf 73)) (.leaf 52)))))))
private def invTree_17 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 81)) (.leaf 36)) (.node (.node (.leaf 16) (.leaf 106)) (.leaf 58))) (.node (.node (.node (.leaf 8) (.leaf 93)) (.leaf 46)) (.node (.node (.leaf 25) (.leaf 119)) (.leaf 69)))) (.node (.node (.node (.node (.leaf 4) (.leaf 87)) (.leaf 41)) (.node (.node (.leaf 21) (.leaf 112)) (.leaf 63))) (.node (.node (.node (.leaf 12) (.leaf 99)) (.leaf 52)) (.node (.leaf 30) (.leaf 75))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 84)) (.leaf 38)) (.node (.node (.leaf 19) (.leaf 109)) (.leaf 60))) (.node (.node (.node (.leaf 10) (.leaf 96)) (.leaf 49)) (.node (.node (.leaf 28) (.leaf 122)) (.leaf 72)))) (.node (.node (.node (.node (.leaf 6) (.leaf 90)) (.leaf 44)) (.node (.node (.leaf 23) (.leaf 116)) (.leaf 66))) (.node (.node (.node (.leaf 14) (.leaf 103)) (.leaf 55)) (.node (.leaf 33) (.leaf 78)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 83)) (.leaf 37)) (.node (.node (.leaf 18) (.leaf 108)) (.leaf 59))) (.node (.node (.node (.leaf 9) (.leaf 95)) (.leaf 48)) (.node (.node (.leaf 27) (.leaf 120)) (.leaf 71)))) (.node (.node (.node (.node (.leaf 5) (.leaf 89)) (.leaf 42)) (.node (.node (.leaf 22) (.leaf 114)) (.leaf 65))) (.node (.node (.node (.leaf 13) (.leaf 101)) (.leaf 53)) (.node (.leaf 32) (.leaf 77))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 86)) (.leaf 40)) (.node (.node (.leaf 20) (.leaf 111)) (.leaf 62))) (.node (.node (.node (.leaf 11) (.leaf 98)) (.leaf 51)) (.node (.leaf 29) (.leaf 74)))) (.node (.node (.node (.node (.leaf 7) (.leaf 92)) (.leaf 45)) (.node (.node (.leaf 24) (.leaf 117)) (.leaf 68))) (.node (.node (.node (.leaf 15) (.leaf 104)) (.leaf 56)) (.node (.leaf 34) (.leaf 80)))))))
private def tblTree_18 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 96)) (.leaf 53)) (.node (.leaf 29) (.leaf 75))) (.node (.node (.leaf 16) (.leaf 64)) (.node (.leaf 42) (.leaf 86)))) (.node (.node (.node (.leaf 8) (.leaf 59)) (.node (.leaf 36) (.leaf 80))) (.node (.node (.leaf 23) (.leaf 70)) (.node (.leaf 47) (.leaf 91))))) (.node (.node (.node (.node (.leaf 4) (.leaf 56)) (.node (.leaf 33) (.leaf 78))) (.node (.node (.leaf 19) (.leaf 67)) (.node (.leaf 45) (.leaf 88)))) (.node (.node (.node (.leaf 12) (.leaf 62)) (.node (.leaf 39) (.leaf 83))) (.node (.node (.leaf 26) (.leaf 72)) (.node (.leaf 50) (.leaf 93)))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 55)) (.node (.leaf 31) (.leaf 76))) (.node (.node (.leaf 17) (.leaf 66)) (.node (.leaf 43) (.leaf 87)))) (.node (.node (.node (.leaf 10) (.leaf 60)) (.node (.leaf 37) (.leaf 82))) (.node (.node (.leaf 25) (.leaf 71)) (.node (.leaf 49) (.leaf 92))))) (.node (.node (.node (.node (.leaf 6) (.leaf 57)) (.node (.leaf 34) (.leaf 79))) (.node (.node (.leaf 21) (.leaf 68)) (.node (.leaf 46) (.leaf 89)))) (.node (.node (.node (.leaf 14) (.leaf 63)) (.node (.leaf 40) (.leaf 84))) (.node (.node (.leaf 28) (.leaf 74)) (.node (.leaf 52) (.leaf 94))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 54)) (.node (.leaf 30) (.leaf 76))) (.node (.node (.leaf 17) (.leaf 65)) (.node (.leaf 42) (.leaf 86)))) (.node (.node (.node (.leaf 9) (.leaf 59)) (.node (.leaf 36) (.leaf 81))) (.node (.node (.leaf 24) (.leaf 70)) (.node (.leaf 48) (.leaf 91))))) (.node (.node (.node (.node (.leaf 5) (.leaf 57)) (.node (.leaf 33) (.leaf 78))) (.node (.node (.leaf 20) (.leaf 68)) (.node (.leaf 45) (.leaf 89)))) (.node (.node (.node (.leaf 13) (.leaf 62)) (.node (.leaf 39) (.leaf 84))) (.node (.node (.leaf 27) (.leaf 73)) (.node (.leaf 51) (.leaf 94)))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 55)) (.node (.leaf 32) (.leaf 77))) (.node (.node (.leaf 18) (.leaf 66)) (.node (.leaf 44) (.leaf 87)))) (.node (.node (.node (.leaf 11) (.leaf 61)) (.node (.leaf 38) (.leaf 82))) (.node (.node (.leaf 25) (.leaf 72)) (.node (.leaf 50) (.leaf 93))))) (.node (.node (.node (.node (.leaf 7) (.leaf 58)) (.node (.leaf 35) (.leaf 80))) (.node (.node (.leaf 22) (.leaf 69)) (.node (.leaf 47) (.leaf 90)))) (.node (.node (.node (.leaf 15) (.leaf 64)) (.node (.leaf 41) (.leaf 85))) (.node (.node (.leaf 29) (.leaf 74)) (.node (.leaf 52) (.leaf 95))))))))
private def invTree_18 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 79)) (.node (.leaf 35) (.leaf 128))) (.node (.node (.leaf 16) (.leaf 103)) (.leaf 57))) (.node (.node (.node (.leaf 8) (.leaf 91)) (.leaf 46)) (.node (.node (.leaf 25) (.leaf 116)) (.leaf 68)))) (.node (.node (.node (.node (.leaf 4) (.leaf 85)) (.leaf 40)) (.node (.node (.leaf 21) (.leaf 109)) (.leaf 62))) (.node (.node (.node (.leaf 12) (.leaf 97)) (.leaf 51)) (.node (.node (.leaf 30) (.leaf 122)) (.leaf 74))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 82)) (.leaf 38)) (.node (.node (.leaf 19) (.leaf 106)) (.leaf 59))) (.node (.node (.node (.leaf 10) (.leaf 94)) (.leaf 48)) (.node (.node (.leaf 28) (.leaf 119)) (.leaf 71)))) (.node (.node (.node (.node (.leaf 6) (.leaf 88)) (.leaf 43)) (.node (.node (.leaf 23) (.leaf 112)) (.leaf 65))) (.node (.node (.node (.leaf 14) (.leaf 100)) (.leaf 54)) (.node (.node (.leaf 33) (.leaf 125)) (.leaf 76)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 81)) (.leaf 36)) (.node (.node (.leaf 17) (.leaf 105)) (.leaf 58))) (.node (.node (.node (.leaf 9) (.leaf 93)) (.leaf 47)) (.node (.node (.leaf 26) (.leaf 117)) (.leaf 69)))) (.node (.node (.node (.node (.leaf 5) (.leaf 87)) (.leaf 42)) (.node (.node (.leaf 22) (.leaf 111)) (.leaf 64))) (.node (.node (.node (.leaf 13) (.leaf 99)) (.leaf 52)) (.node (.node (.leaf 31) (.leaf 123)) (.leaf 75))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 84)) (.leaf 39)) (.node (.node (.leaf 20) (.leaf 108)) (.leaf 61))) (.node (.node (.node (.leaf 11) (.leaf 96)) (.leaf 50)) (.node (.node (.leaf 29) (.leaf 120)) (.leaf 72)))) (.node (.node (.node (.node (.leaf 7) (.leaf 90)) (.leaf 44)) (.node (.node (.leaf 24) (.leaf 114)) (.leaf 66))) (.node (.node (.node (.leaf 15) (.leaf 102)) (.leaf 55)) (.node (.node (.leaf 34) (.leaf 127)) (.leaf 78)))))))
private def tblTree_19 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 98)) (.leaf 54)) (.node (.leaf 30) (.leaf 76))) (.node (.node (.leaf 16) (.leaf 66)) (.node (.leaf 42) (.leaf 87)))) (.node (.node (.node (.leaf 8) (.leaf 60)) (.node (.leaf 36) (.leaf 82))) (.node (.node (.leaf 23) (.leaf 71)) (.node (.leaf 48) (.leaf 92))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 100)) (.leaf 57)) (.node (.leaf 33) (.leaf 79))) (.node (.node (.leaf 19) (.leaf 68)) (.node (.leaf 45) (.leaf 90)))) (.node (.node (.node (.leaf 12) (.leaf 63)) (.node (.leaf 39) (.leaf 84))) (.node (.node (.leaf 27) (.leaf 74)) (.node (.leaf 51) (.leaf 95)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 99)) (.leaf 56)) (.node (.leaf 31) (.leaf 78))) (.node (.node (.leaf 18) (.leaf 67)) (.node (.leaf 44) (.leaf 88)))) (.node (.node (.node (.leaf 10) (.leaf 61)) (.node (.leaf 38) (.leaf 83))) (.node (.node (.leaf 25) (.leaf 72)) (.node (.leaf 50) (.leaf 94))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 102)) (.leaf 58)) (.node (.leaf 35) (.leaf 80))) (.node (.node (.leaf 21) (.leaf 70)) (.node (.leaf 47) (.leaf 91)))) (.node (.node (.node (.leaf 14) (.leaf 64)) (.node (.leaf 41) (.leaf 86))) (.node (.node (.leaf 28) (.leaf 75)) (.node (.leaf 53) (.leaf 96))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 98)) (.leaf 55)) (.node (.leaf 31) (.leaf 77))) (.node (.node (.leaf 17) (.leaf 66)) (.node (.leaf 43) (.leaf 88)))) (.node (.node (.node (.leaf 9) (.leaf 61)) (.node (.leaf 37) (.leaf 82))) (.node (.node (.leaf 24) (.leaf 72)) (.node (.leaf 49) (.leaf 93))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 101)) (.leaf 58)) (.node (.leaf 34) (.leaf 80))) (.node (.node (.leaf 20) (.leaf 69)) (.node (.leaf 46) (.leaf 90)))) (.node (.node (.node (.leaf 13) (.leaf 63)) (.node (.leaf 40) (.leaf 85))) (.node (.node (.leaf 27) (.leaf 74)) (.node (.leaf 52) (.leaf 96)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 100)) (.leaf 56)) (.node (.leaf 32) (.leaf 78))) (.node (.node (.leaf 18) (.leaf 68)) (.node (.leaf 44) (.leaf 89)))) (.node (.node (.node (.leaf 11) (.leaf 62)) (.node (.leaf 38) (.leaf 84))) (.node (.node (.leaf 26) (.leaf 73)) (.node (.leaf 50) (.leaf 94))))) (.node (.node (.node (.node (.leaf 7) (.leaf 59)) (.node (.leaf 35) (.leaf 81))) (.node (.node (.leaf 22) (.leaf 70)) (.node (.leaf 47) (.leaf 92)))) (.node (.node (.node (.leaf 15) (.leaf 65)) (.node (.leaf 41) (.leaf 86))) (.node (.node (.leaf 29) (.leaf 76)) (.node (.leaf 53) (.leaf 97))))))))
private def invTree_19 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 78)) (.node (.leaf 35) (.leaf 125))) (.node (.node (.leaf 16) (.leaf 101)) (.leaf 56))) (.node (.node (.node (.leaf 8) (.leaf 89)) (.leaf 45)) (.node (.node (.leaf 25) (.leaf 113)) (.leaf 66)))) (.node (.node (.node (.node (.leaf 4) (.leaf 83)) (.node (.leaf 40) (.leaf 131))) (.node (.node (.leaf 21) (.leaf 107)) (.leaf 61))) (.node (.node (.node (.leaf 12) (.leaf 95)) (.leaf 50)) (.node (.node (.leaf 30) (.leaf 119)) (.leaf 72))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 80)) (.node (.leaf 37) (.leaf 128))) (.node (.node (.leaf 18) (.leaf 104)) (.leaf 58))) (.node (.node (.node (.leaf 10) (.leaf 92)) (.leaf 48)) (.node (.node (.leaf 27) (.leaf 116)) (.leaf 69)))) (.node (.node (.node (.node (.leaf 6) (.leaf 86)) (.node (.leaf 42) (.leaf 134))) (.node (.node (.leaf 23) (.leaf 110)) (.leaf 64))) (.node (.node (.node (.leaf 14) (.leaf 98)) (.leaf 53)) (.node (.node (.leaf 32) (.leaf 122)) (.leaf 75)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 79)) (.node (.leaf 36) (.leaf 127))) (.node (.node (.leaf 17) (.leaf 103)) (.leaf 57))) (.node (.node (.node (.leaf 9) (.leaf 91)) (.leaf 46)) (.node (.node (.leaf 26) (.leaf 115)) (.leaf 68)))) (.node (.node (.node (.node (.leaf 5) (.leaf 85)) (.node (.leaf 41) (.leaf 133))) (.node (.node (.leaf 22) (.leaf 109)) (.leaf 62))) (.node (.node (.node (.leaf 13) (.leaf 97)) (.leaf 52)) (.node (.node (.leaf 31) (.leaf 121)) (.leaf 73))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 82)) (.node (.leaf 38) (.leaf 130))) (.node (.node (.leaf 20) (.leaf 106)) (.leaf 60))) (.node (.node (.node (.leaf 11) (.leaf 94)) (.leaf 49)) (.node (.node (.leaf 28) (.leaf 118)) (.leaf 71)))) (.node (.node (.node (.node (.leaf 7) (.leaf 88)) (.leaf 44)) (.node (.node (.leaf 24) (.leaf 112)) (.leaf 65))) (.node (.node (.node (.leaf 15) (.leaf 100)) (.leaf 54)) (.node (.node (.leaf 33) (.leaf 124)) (.leaf 76)))))))
private def tblTree_20 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 99)) (.leaf 55)) (.node (.leaf 30) (.leaf 78))) (.node (.node (.leaf 16) (.leaf 67)) (.node (.leaf 43) (.leaf 89)))) (.node (.node (.node (.node (.leaf 8) (.leaf 105)) (.leaf 61)) (.node (.leaf 36) (.leaf 83))) (.node (.node (.leaf 23) (.leaf 72)) (.node (.leaf 49) (.leaf 94))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 102)) (.leaf 58)) (.node (.leaf 33) (.leaf 81))) (.node (.node (.leaf 19) (.leaf 69)) (.node (.leaf 46) (.leaf 91)))) (.node (.node (.node (.node (.leaf 12) (.leaf 107)) (.leaf 64)) (.node (.leaf 40) (.leaf 86))) (.node (.node (.leaf 27) (.leaf 75)) (.node (.leaf 52) (.leaf 97)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 101)) (.leaf 56)) (.node (.leaf 32) (.leaf 79))) (.node (.node (.leaf 18) (.leaf 68)) (.node (.leaf 44) (.leaf 90)))) (.node (.node (.node (.node (.leaf 10) (.leaf 106)) (.leaf 62)) (.node (.leaf 38) (.leaf 85))) (.node (.node (.leaf 25) (.leaf 74)) (.node (.leaf 50) (.leaf 95))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 103)) (.leaf 59)) (.node (.leaf 35) (.leaf 82))) (.node (.node (.leaf 21) (.leaf 71)) (.node (.leaf 47) (.leaf 93)))) (.node (.node (.node (.leaf 14) (.leaf 65)) (.node (.leaf 41) (.leaf 87))) (.node (.node (.leaf 28) (.leaf 76)) (.node (.leaf 53) (.leaf 98))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 100)) (.leaf 56)) (.node (.leaf 31) (.leaf 79))) (.node (.node (.leaf 17) (.leaf 67)) (.node (.leaf 43) (.leaf 89)))) (.node (.node (.node (.node (.leaf 9) (.leaf 105)) (.leaf 61)) (.node (.leaf 37) (.leaf 84))) (.node (.node (.leaf 24) (.leaf 73)) (.node (.leaf 50) (.leaf 95))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 103)) (.leaf 59)) (.node (.leaf 34) (.leaf 81))) (.node (.node (.leaf 20) (.leaf 70)) (.node (.leaf 47) (.leaf 92)))) (.node (.node (.node (.node (.leaf 13) (.leaf 108)) (.leaf 64)) (.node (.leaf 40) (.leaf 87))) (.node (.node (.leaf 28) (.leaf 76)) (.node (.leaf 53) (.leaf 97)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 101)) (.leaf 57)) (.node (.leaf 32) (.leaf 80))) (.node (.node (.leaf 19) (.leaf 69)) (.node (.leaf 45) (.leaf 91)))) (.node (.node (.node (.node (.leaf 11) (.leaf 107)) (.leaf 63)) (.node (.leaf 39) (.leaf 85))) (.node (.node (.leaf 26) (.leaf 74)) (.node (.leaf 51) (.leaf 96))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 104)) (.leaf 60)) (.node (.leaf 36) (.leaf 83))) (.node (.node (.leaf 22) (.leaf 72)) (.node (.leaf 48) (.leaf 93)))) (.node (.node (.node (.leaf 15) (.leaf 66)) (.node (.leaf 42) (.leaf 88))) (.node (.node (.leaf 29) (.leaf 77)) (.node (.leaf 54) (.leaf 99))))))))
private def invTree_20 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 76)) (.node (.leaf 34) (.leaf 123))) (.node (.node (.leaf 16) (.leaf 99)) (.leaf 55))) (.node (.node (.node (.leaf 8) (.leaf 87)) (.node (.leaf 44) (.leaf 135))) (.node (.node (.leaf 25) (.leaf 111)) (.leaf 65)))) (.node (.node (.node (.node (.leaf 4) (.leaf 82)) (.node (.leaf 39) (.leaf 129))) (.node (.node (.leaf 21) (.leaf 105)) (.leaf 60))) (.node (.node (.node (.leaf 12) (.leaf 93)) (.node (.leaf 50) (.leaf 141))) (.node (.node (.leaf 29) (.leaf 117)) (.leaf 71))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 79)) (.node (.leaf 37) (.leaf 126))) (.node (.node (.leaf 18) (.leaf 102)) (.leaf 57))) (.node (.node (.node (.leaf 10) (.leaf 90)) (.node (.leaf 47) (.leaf 138))) (.node (.node (.leaf 27) (.leaf 114)) (.leaf 68)))) (.node (.node (.node (.node (.leaf 6) (.leaf 85)) (.node (.leaf 42) (.leaf 132))) (.node (.node (.leaf 23) (.leaf 108)) (.leaf 63))) (.node (.node (.node (.leaf 14) (.leaf 96)) (.leaf 52)) (.node (.node (.leaf 32) (.leaf 120)) (.leaf 74)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 78)) (.node (.leaf 36) (.leaf 124))) (.node (.node (.leaf 17) (.leaf 100)) (.leaf 56))) (.node (.node (.node (.leaf 9) (.leaf 89)) (.node (.leaf 46) (.leaf 136))) (.node (.node (.leaf 26) (.leaf 112)) (.leaf 67)))) (.node (.node (.node (.node (.leaf 5) (.leaf 83)) (.node (.leaf 41) (.leaf 130))) (.node (.node (.leaf 22) (.leaf 106)) (.leaf 61))) (.node (.node (.node (.leaf 13) (.leaf 95)) (.leaf 51)) (.node (.node (.leaf 31) (.leaf 118)) (.leaf 72))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 80)) (.node (.leaf 38) (.leaf 127))) (.node (.node (.leaf 19) (.leaf 103)) (.leaf 59))) (.node (.node (.node (.leaf 11) (.leaf 92)) (.node (.leaf 48) (.leaf 139))) (.node (.node (.leaf 28) (.leaf 115)) (.leaf 69)))) (.node (.node (.node (.node (.leaf 7) (.leaf 86)) (.node (.leaf 43) (.leaf 133))) (.node (.node (.leaf 24) (.leaf 109)) (.leaf 64))) (.node (.node (.node (.leaf 15) (.leaf 97)) (.leaf 53)) (.node (.node (.leaf 33) (.leaf 121)) (.leaf 75)))))))
private def tblTree_21 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 102)) (.leaf 56)) (.node (.leaf 30) (.leaf 79))) (.node (.node (.node (.leaf 16) (.leaf 112)) (.leaf 68)) (.node (.leaf 43) (.leaf 91)))) (.node (.node (.node (.node (.leaf 8) (.leaf 107)) (.leaf 62)) (.node (.leaf 37) (.leaf 85))) (.node (.node (.leaf 23) (.leaf 74)) (.node (.leaf 50) (.leaf 96))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 104)) (.leaf 59)) (.node (.leaf 34) (.leaf 82))) (.node (.node (.leaf 20) (.leaf 71)) (.node (.leaf 47) (.leaf 93)))) (.node (.node (.node (.node (.leaf 12) (.leaf 110)) (.leaf 65)) (.node (.leaf 40) (.leaf 88))) (.node (.node (.leaf 27) (.leaf 77)) (.node (.leaf 53) (.leaf 99)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 103)) (.leaf 57)) (.node (.leaf 32) (.leaf 81))) (.node (.node (.node (.leaf 18) (.leaf 114)) (.leaf 69)) (.node (.leaf 45) (.leaf 92)))) (.node (.node (.node (.node (.leaf 10) (.leaf 108)) (.leaf 63)) (.node (.leaf 39) (.leaf 87))) (.node (.node (.leaf 25) (.leaf 75)) (.node (.leaf 51) (.leaf 98))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 106)) (.leaf 60)) (.node (.leaf 35) (.leaf 84))) (.node (.node (.leaf 21) (.leaf 72)) (.node (.leaf 48) (.leaf 95)))) (.node (.node (.node (.node (.leaf 14) (.leaf 111)) (.leaf 66)) (.node (.leaf 42) (.leaf 89))) (.node (.node (.leaf 29) (.leaf 78)) (.node (.leaf 54) (.leaf 100))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 102)) (.leaf 57)) (.node (.leaf 31) (.leaf 80))) (.node (.node (.node (.leaf 17) (.leaf 113)) (.leaf 68)) (.node (.leaf 44) (.leaf 91)))) (.node (.node (.node (.node (.leaf 9) (.leaf 108)) (.leaf 63)) (.node (.leaf 38) (.leaf 86))) (.node (.node (.leaf 24) (.leaf 74)) (.node (.leaf 50) (.leaf 97))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 105)) (.leaf 60)) (.node (.leaf 35) (.leaf 83))) (.node (.node (.leaf 20) (.leaf 71)) (.node (.leaf 47) (.leaf 94)))) (.node (.node (.node (.node (.leaf 13) (.leaf 110)) (.leaf 66)) (.node (.leaf 41) (.leaf 89))) (.node (.node (.leaf 28) (.leaf 77)) (.node (.leaf 54) (.leaf 100)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 104)) (.leaf 58)) (.node (.leaf 33) (.leaf 82))) (.node (.node (.leaf 19) (.leaf 70)) (.node (.leaf 46) (.leaf 93)))) (.node (.node (.node (.node (.leaf 11) (.leaf 109)) (.leaf 64)) (.node (.leaf 39) (.leaf 87))) (.node (.node (.leaf 26) (.leaf 76)) (.node (.leaf 52) (.leaf 98))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 106)) (.leaf 61)) (.node (.leaf 36) (.leaf 84))) (.node (.node (.leaf 22) (.leaf 73)) (.node (.leaf 49) (.leaf 96)))) (.node (.node (.node (.node (.leaf 15) (.leaf 112)) (.leaf 67)) (.node (.leaf 43) (.leaf 90))) (.node (.node (.leaf 30) (.leaf 79)) (.node (.leaf 55) (.leaf 101))))))))
private def invTree_21 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 75)) (.node (.leaf 34) (.leaf 119))) (.node (.node (.leaf 16) (.leaf 97)) (.node (.leaf 54) (.leaf 143)))) (.node (.node (.node (.leaf 8) (.leaf 86)) (.node (.leaf 44) (.leaf 131))) (.node (.node (.leaf 25) (.leaf 108)) (.leaf 64)))) (.node (.node (.node (.node (.leaf 4) (.leaf 80)) (.node (.leaf 39) (.leaf 125))) (.node (.node (.leaf 20) (.leaf 102)) (.leaf 59))) (.node (.node (.node (.leaf 12) (.leaf 91)) (.node (.leaf 49) (.leaf 137))) (.node (.node (.leaf 29) (.leaf 114)) (.leaf 69))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 77)) (.node (.leaf 36) (.leaf 122))) (.node (.node (.leaf 18) (.leaf 99)) (.node (.leaf 56) (.leaf 146)))) (.node (.node (.node (.leaf 10) (.leaf 88)) (.node (.leaf 46) (.leaf 134))) (.node (.node (.leaf 27) (.leaf 111)) (.leaf 67)))) (.node (.node (.node (.node (.leaf 6) (.leaf 83)) (.node (.leaf 41) (.leaf 128))) (.node (.node (.leaf 23) (.leaf 105)) (.leaf 61))) (.node (.node (.node (.leaf 14) (.leaf 94)) (.node (.leaf 51) (.leaf 140))) (.node (.node (.leaf 31) (.leaf 117)) (.leaf 72)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 76)) (.node (.leaf 35) (.leaf 121))) (.node (.node (.leaf 17) (.leaf 98)) (.node (.leaf 55) (.leaf 145)))) (.node (.node (.node (.leaf 9) (.leaf 87)) (.node (.leaf 45) (.leaf 133))) (.node (.node (.leaf 26) (.leaf 109)) (.leaf 65)))) (.node (.node (.node (.node (.leaf 5) (.leaf 82)) (.node (.leaf 40) (.leaf 127))) (.node (.node (.leaf 22) (.leaf 104)) (.leaf 60))) (.node (.node (.node (.leaf 13) (.leaf 92)) (.node (.leaf 50) (.leaf 139))) (.node (.node (.leaf 30) (.leaf 115)) (.leaf 71))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 79)) (.node (.leaf 37) (.leaf 124))) (.node (.node (.leaf 19) (.leaf 101)) (.leaf 58))) (.node (.node (.node (.leaf 11) (.leaf 90)) (.node (.leaf 47) (.leaf 136))) (.node (.node (.leaf 28) (.leaf 112)) (.leaf 68)))) (.node (.node (.node (.node (.leaf 7) (.leaf 84)) (.node (.leaf 42) (.leaf 130))) (.node (.node (.leaf 24) (.leaf 106)) (.leaf 63))) (.node (.node (.node (.leaf 15) (.leaf 95)) (.node (.leaf 52) (.leaf 142))) (.node (.node (.leaf 33) (.leaf 118)) (.leaf 73)))))))
private def tblTree_22 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 103)) (.leaf 56)) (.node (.leaf 31) (.leaf 80))) (.node (.node (.node (.leaf 16) (.leaf 114)) (.leaf 68)) (.node (.leaf 44) (.leaf 92)))) (.node (.node (.node (.node (.leaf 8) (.leaf 109)) (.leaf 62)) (.node (.leaf 37) (.leaf 86))) (.node (.node (.node (.leaf 23) (.leaf 119)) (.leaf 74)) (.node (.leaf 50) (.leaf 97))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 106)) (.leaf 59)) (.node (.leaf 34) (.leaf 83))) (.node (.node (.node (.leaf 20) (.leaf 117)) (.leaf 71)) (.node (.leaf 47) (.leaf 95)))) (.node (.node (.node (.node (.leaf 12) (.leaf 111)) (.leaf 65)) (.node (.leaf 40) (.leaf 89))) (.node (.node (.leaf 27) (.leaf 77)) (.node (.leaf 53) (.leaf 100)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 104)) (.leaf 58)) (.node (.leaf 32) (.leaf 82))) (.node (.node (.node (.leaf 18) (.leaf 115)) (.leaf 70)) (.node (.leaf 45) (.leaf 93)))) (.node (.node (.node (.node (.leaf 10) (.leaf 110)) (.leaf 64)) (.node (.leaf 39) (.leaf 87))) (.node (.node (.leaf 25) (.leaf 76)) (.node (.leaf 52) (.leaf 99))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 107)) (.leaf 61)) (.node (.leaf 36) (.leaf 85))) (.node (.node (.node (.leaf 21) (.leaf 118)) (.leaf 73)) (.node (.leaf 48) (.leaf 96)))) (.node (.node (.node (.node (.leaf 14) (.leaf 113)) (.leaf 67)) (.node (.leaf 42) (.leaf 90))) (.node (.node (.leaf 29) (.leaf 79)) (.node (.leaf 55) (.leaf 102))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 104)) (.leaf 57)) (.node (.leaf 31) (.leaf 81))) (.node (.node (.node (.leaf 17) (.leaf 115)) (.leaf 69)) (.node (.leaf 44) (.leaf 92)))) (.node (.node (.node (.node (.leaf 9) (.leaf 109)) (.leaf 63)) (.node (.leaf 38) (.leaf 87))) (.node (.node (.node (.leaf 24) (.leaf 120)) (.leaf 75)) (.node (.leaf 51) (.leaf 98))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 107)) (.leaf 60)) (.node (.leaf 35) (.leaf 84))) (.node (.node (.node (.leaf 21) (.leaf 117)) (.leaf 72)) (.node (.leaf 48) (.leaf 95)))) (.node (.node (.node (.node (.leaf 13) (.leaf 112)) (.leaf 66)) (.node (.leaf 41) (.leaf 90))) (.node (.node (.leaf 28) (.leaf 78)) (.node (.leaf 54) (.leaf 101)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 105)) (.leaf 59)) (.node (.leaf 33) (.leaf 82))) (.node (.node (.node (.leaf 19) (.leaf 116)) (.leaf 71)) (.node (.leaf 46) (.leaf 94)))) (.node (.node (.node (.node (.leaf 11) (.leaf 111)) (.leaf 65)) (.node (.leaf 40) (.leaf 88))) (.node (.node (.leaf 26) (.leaf 77)) (.node (.leaf 52) (.leaf 100))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 108)) (.leaf 62)) (.node (.leaf 36) (.leaf 85))) (.node (.node (.node (.leaf 22) (.leaf 119)) (.leaf 74)) (.node (.leaf 49) (.leaf 97)))) (.node (.node (.node (.node (.leaf 15) (.leaf 113)) (.leaf 68)) (.node (.leaf 43) (.leaf 91))) (.node (.node (.leaf 30) (.leaf 79)) (.node (.leaf 55) (.leaf 102))))))))
private def invTree_22 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 74)) (.node (.leaf 34) (.leaf 118))) (.node (.node (.leaf 16) (.leaf 96)) (.node (.leaf 53) (.leaf 141)))) (.node (.node (.node (.leaf 8) (.leaf 85)) (.node (.leaf 43) (.leaf 129))) (.node (.node (.leaf 25) (.leaf 107)) (.node (.leaf 64) (.leaf 153))))) (.node (.node (.node (.node (.leaf 4) (.leaf 79)) (.node (.leaf 38) (.leaf 123))) (.node (.node (.leaf 20) (.leaf 101)) (.node (.leaf 58) (.leaf 147)))) (.node (.node (.node (.leaf 12) (.leaf 90)) (.node (.leaf 48) (.leaf 135))) (.node (.node (.leaf 29) (.leaf 112)) (.leaf 69))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 77)) (.node (.leaf 36) (.leaf 121))) (.node (.node (.leaf 18) (.leaf 98)) (.node (.leaf 56) (.leaf 144)))) (.node (.node (.node (.leaf 10) (.leaf 87)) (.node (.leaf 46) (.leaf 132))) (.node (.node (.leaf 27) (.leaf 109)) (.leaf 66)))) (.node (.node (.node (.node (.leaf 6) (.leaf 82)) (.node (.leaf 41) (.leaf 126))) (.node (.node (.leaf 23) (.leaf 104)) (.node (.leaf 61) (.leaf 150)))) (.node (.node (.node (.leaf 14) (.leaf 93)) (.node (.leaf 51) (.leaf 138))) (.node (.node (.leaf 31) (.leaf 115)) (.leaf 71)))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 75)) (.node (.leaf 35) (.leaf 119))) (.node (.node (.leaf 17) (.leaf 97)) (.node (.leaf 55) (.leaf 142)))) (.node (.node (.node (.leaf 9) (.leaf 86)) (.node (.leaf 45) (.leaf 131))) (.node (.node (.leaf 26) (.leaf 108)) (.leaf 65)))) (.node (.node (.node (.node (.leaf 5) (.leaf 81)) (.node (.leaf 40) (.leaf 125))) (.node (.node (.leaf 21) (.leaf 102)) (.node (.leaf 60) (.leaf 148)))) (.node (.node (.node (.leaf 13) (.leaf 91)) (.node (.leaf 50) (.leaf 136))) (.node (.node (.leaf 30) (.leaf 114)) (.leaf 70))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 78)) (.node (.leaf 37) (.leaf 122))) (.node (.node (.leaf 19) (.leaf 100)) (.node (.leaf 57) (.leaf 145)))) (.node (.node (.node (.leaf 11) (.leaf 89)) (.node (.leaf 47) (.leaf 133))) (.node (.node (.leaf 28) (.leaf 111)) (.leaf 67)))) (.node (.node (.node (.node (.leaf 7) (.leaf 83)) (.node (.leaf 42) (.leaf 128))) (.node (.node (.leaf 24) (.leaf 105)) (.node (.leaf 62) (.leaf 151)))) (.node (.node (.node (.leaf 15) (.leaf 94)) (.node (.leaf 52) (.leaf 139))) (.node (.node (.leaf 32) (.leaf 116)) (.leaf 73)))))))
private def tblTree_23 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 104)) (.leaf 57)) (.node (.leaf 31) (.leaf 81))) (.node (.node (.node (.leaf 16) (.leaf 116)) (.leaf 69)) (.node (.leaf 44) (.leaf 93)))) (.node (.node (.node (.node (.leaf 8) (.leaf 110)) (.leaf 63)) (.node (.leaf 38) (.leaf 87))) (.node (.node (.node (.leaf 23) (.leaf 121)) (.leaf 75)) (.node (.leaf 51) (.leaf 99))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 107)) (.leaf 60)) (.node (.leaf 34) (.leaf 84))) (.node (.node (.node (.leaf 20) (.leaf 119)) (.leaf 72)) (.node (.leaf 47) (.leaf 96)))) (.node (.node (.node (.node (.leaf 12) (.leaf 113)) (.leaf 66)) (.node (.leaf 41) (.leaf 90))) (.node (.node (.node (.leaf 27) (.leaf 124)) (.leaf 78)) (.node (.leaf 54) (.leaf 102)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 106)) (.leaf 59)) (.node (.leaf 33) (.leaf 83))) (.node (.node (.node (.leaf 18) (.leaf 117)) (.leaf 71)) (.node (.leaf 46) (.leaf 94)))) (.node (.node (.node (.node (.leaf 10) (.leaf 112)) (.leaf 65)) (.node (.leaf 39) (.leaf 89))) (.node (.node (.node (.leaf 25) (.leaf 123)) (.leaf 77)) (.node (.leaf 52) (.leaf 100))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 109)) (.leaf 62)) (.node (.leaf 36) (.leaf 86))) (.node (.node (.node (.leaf 22) (.leaf 120)) (.leaf 74)) (.node (.leaf 49) (.leaf 97)))) (.node (.node (.node (.node (.leaf 14) (.leaf 114)) (.leaf 68)) (.node (.leaf 42) (.leaf 92))) (.node (.node (.node (.leaf 29) (.leaf 126)) (.leaf 80)) (.node (.leaf 55) (.leaf 103))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 105)) (.leaf 58)) (.node (.leaf 32) (.leaf 82))) (.node (.node (.node (.leaf 17) (.leaf 116)) (.leaf 70)) (.node (.leaf 45) (.leaf 94)))) (.node (.node (.node (.node (.leaf 9) (.leaf 111)) (.leaf 64)) (.node (.leaf 38) (.leaf 88))) (.node (.node (.node (.leaf 24) (.leaf 122)) (.leaf 76)) (.node (.leaf 51) (.leaf 99))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 108)) (.leaf 61)) (.node (.leaf 35) (.leaf 85))) (.node (.node (.node (.leaf 21) (.leaf 119)) (.leaf 73)) (.node (.leaf 48) (.leaf 97)))) (.node (.node (.node (.node (.leaf 13) (.leaf 114)) (.leaf 67)) (.node (.leaf 42) (.leaf 91))) (.node (.node (.node (.leaf 28) (.leaf 125)) (.leaf 79)) (.node (.leaf 55) (.leaf 102)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 107)) (.leaf 59)) (.node (.leaf 33) (.leaf 84))) (.node (.node (.node (.leaf 19) (.leaf 118)) (.leaf 72)) (.node (.leaf 47) (.leaf 95)))) (.node (.node (.node (.node (.leaf 11) (.leaf 112)) (.leaf 66)) (.node (.leaf 40) (.leaf 89))) (.node (.node (.node (.leaf 26) (.leaf 123)) (.leaf 78)) (.node (.leaf 53) (.leaf 101))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 109)) (.leaf 62)) (.node (.leaf 37) (.leaf 87))) (.node (.node (.node (.leaf 22) (.leaf 121)) (.leaf 75)) (.node (.leaf 50) (.leaf 98)))) (.node (.node (.node (.node (.leaf 15) (.leaf 115)) (.leaf 69)) (.node (.leaf 43) (.leaf 92))) (.node (.node (.leaf 30) (.leaf 81)) (.node (.leaf 56) (.leaf 104))))))))
private def invTree_23 : NTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 73)) (.node (.leaf 33) (.leaf 116))) (.node (.node (.leaf 16) (.leaf 94)) (.node (.leaf 53) (.leaf 138)))) (.node (.node (.node (.leaf 8) (.leaf 83)) (.node (.leaf 43) (.leaf 127))) (.node (.node (.leaf 25) (.leaf 105)) (.node (.leaf 63) (.leaf 150))))) (.node (.node (.node (.node (.leaf 4) (.leaf 78)) (.node (.leaf 38) (.leaf 122))) (.node (.node (.leaf 20) (.leaf 99)) (.node (.leaf 58) (.leaf 144)))) (.node (.node (.node (.leaf 12) (.leaf 89)) (.node (.leaf 48) (.leaf 133))) (.node (.node (.leaf 29) (.leaf 110)) (.node (.leaf 68) (.leaf 156)))))) (.node (.node (.node (.node (.node (.leaf 2) (.leaf 75)) (.node (.leaf 36) (.leaf 119))) (.node (.node (.leaf 18) (.leaf 97)) (.node (.leaf 55) (.leaf 141)))) (.node (.node (.node (.leaf 10) (.leaf 86)) (.node (.leaf 45) (.leaf 130))) (.node (.node (.leaf 27) (.leaf 108)) (.node (.leaf 65) (.leaf 153))))) (.node (.node (.node (.node (.leaf 6) (.leaf 81)) (.node (.leaf 40) (.leaf 124))) (.node (.node (.leaf 22) (.leaf 102)) (.node (.leaf 60) (.leaf 147)))) (.node (.node (.node (.leaf 14) (.leaf 91)) (.node (.leaf 50) (.leaf 136))) (.node (.node (.leaf 31) (.leaf 113)) (.node (.leaf 70) (.leaf 158))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 74)) (.node (.leaf 34) (.leaf 117))) (.node (.node (.leaf 17) (.leaf 95)) (.node (.leaf 54) (.leaf 140)))) (.node (.node (.node (.leaf 9) (.leaf 85)) (.node (.leaf 44) (.leaf 129))) (.node (.node (.leaf 26) (.leaf 106)) (.node (.leaf 64) (.leaf 151))))) (.node (.node (.node (.node (.leaf 5) (.leaf 79)) (.node (.leaf 39) (.leaf 123))) (.node (.node (.leaf 21) (.leaf 101)) (.node (.leaf 59) (.leaf 146)))) (.node (.node (.node (.leaf 13) (.leaf 90)) (.node (.leaf 49) (.leaf 134))) (.node (.node (.leaf 30) (.leaf 112)) (.node (.leaf 69) (.leaf 157)))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 77)) (.node (.leaf 37) (.leaf 120))) (.node (.node (.leaf 19) (.leaf 98)) (.node (.leaf 56) (.leaf 143)))) (.node (.node (.node (.leaf 11) (.leaf 87)) (.node (.leaf 47) (.leaf 131))) (.node (.node (.leaf 28) (.leaf 109)) (.node (.leaf 66) (.leaf 154))))) (.node (.node (.node (.node (.leaf 7) (.leaf 82)) (.node (.leaf 42) (.leaf 126))) (.node (.node (.leaf 24) (.leaf 103)) (.node (.leaf 61) (.leaf 148)))) (.node (.node (.node (.leaf 15) (.leaf 93)) (.node (.leaf 51) (.leaf 137))) (.node (.node (.leaf 32) (.leaf 115)) (.leaf 72)))))))
private def tblTree_24 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 106)) (.leaf 57)) (.node (.node (.leaf 31) (.leaf 129)) (.leaf 82))) (.node (.node (.node (.leaf 16) (.leaf 117)) (.leaf 70)) (.node (.leaf 44) (.leaf 94)))) (.node (.node (.node (.node (.leaf 8) (.leaf 112)) (.leaf 64)) (.node (.leaf 38) (.leaf 88))) (.node (.node (.node (.leaf 23) (.leaf 123)) (.leaf 76)) (.node (.leaf 51) (.leaf 100))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 109)) (.leaf 61)) (.node (.node (.leaf 34) (.leaf 131)) (.leaf 85))) (.node (.node (.node (.leaf 20) (.leaf 120)) (.leaf 73)) (.node (.leaf 48) (.leaf 97)))) (.node (.node (.node (.node (.leaf 12) (.leaf 114)) (.leaf 67)) (.node (.leaf 41) (.leaf 91))) (.node (.node (.node (.leaf 27) (.leaf 126)) (.leaf 79)) (.node (.leaf 54) (.leaf 103)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 107)) (.leaf 59)) (.node (.node (.leaf 33) (.leaf 130)) (.leaf 84))) (.node (.node (.node (.leaf 18) (.leaf 119)) (.leaf 72)) (.node (.leaf 46) (.leaf 96)))) (.node (.node (.node (.node (.leaf 10) (.leaf 113)) (.leaf 65)) (.node (.leaf 39) (.leaf 90))) (.node (.node (.node (.leaf 25) (.leaf 124)) (.leaf 78)) (.node (.leaf 53) (.leaf 101))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 110)) (.leaf 62)) (.node (.leaf 36) (.leaf 87))) (.node (.node (.node (.leaf 22) (.leaf 122)) (.leaf 75)) (.node (.leaf 49) (.leaf 98)))) (.node (.node (.node (.node (.leaf 14) (.leaf 116)) (.leaf 68)) (.node (.leaf 43) (.leaf 93))) (.node (.node (.node (.leaf 29) (.leaf 127)) (.leaf 81)) (.node (.leaf 56) (.leaf 104))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 107)) (.leaf 58)) (.node (.node (.leaf 32) (.leaf 129)) (.leaf 83))) (.node (.node (.node (.leaf 17) (.leaf 118)) (.leaf 71)) (.node (.leaf 45) (.leaf 95)))) (.node (.node (.node (.node (.leaf 9) (.leaf 112)) (.leaf 65)) (.node (.leaf 39) (.leaf 89))) (.node (.node (.node (.leaf 24) (.leaf 124)) (.leaf 77)) (.node (.leaf 52) (.leaf 101))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 109)) (.leaf 61)) (.node (.node (.leaf 35) (.leaf 132)) (.leaf 86))) (.node (.node (.node (.leaf 21) (.leaf 121)) (.leaf 74)) (.node (.leaf 48) (.leaf 98)))) (.node (.node (.node (.node (.leaf 13) (.leaf 115)) (.leaf 68)) (.node (.leaf 42) (.leaf 92))) (.node (.node (.node (.leaf 28) (.leaf 127)) (.leaf 80)) (.node (.leaf 55) (.leaf 104)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 108)) (.leaf 60)) (.node (.node (.leaf 34) (.leaf 131)) (.leaf 84))) (.node (.node (.node (.leaf 19) (.leaf 119)) (.leaf 72)) (.node (.leaf 47) (.leaf 96)))) (.node (.node (.node (.node (.leaf 11) (.leaf 114)) (.leaf 66)) (.node (.leaf 40) (.leaf 90))) (.node (.node (.node (.leaf 26) (.leaf 125)) (.leaf 78)) (.node (.leaf 53) (.leaf 102))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 111)) (.leaf 63)) (.node (.leaf 37) (.leaf 87))) (.node (.node (.node (.leaf 23) (.leaf 122)) (.leaf 75)) (.node (.leaf 50) (.leaf 99)))) (.node (.node (.node (.node (.leaf 15) (.leaf 117)) (.leaf 69)) (.node (.leaf 44) (.leaf 93))) (.node (.node (.node (.leaf 30) (.leaf 128)) (.leaf 81)) (.node (.leaf 57) (.leaf 105))))))))
private def invTree_24 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 159)) (.leaf 72)) (.node (.leaf 33) (.leaf 114))) (.node (.node (.leaf 16) (.leaf 93)) (.node (.leaf 52) (.leaf 136)))) (.node (.node (.node (.leaf 8) (.leaf 82)) (.node (.leaf 43) (.leaf 125))) (.node (.node (.leaf 25) (.leaf 104)) (.node (.leaf 62) (.leaf 148))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 165)) (.leaf 77)) (.node (.leaf 38) (.leaf 120))) (.node (.node (.leaf 20) (.leaf 98)) (.node (.leaf 57) (.leaf 142)))) (.node (.node (.node (.leaf 12) (.leaf 88)) (.node (.leaf 47) (.leaf 131))) (.node (.node (.leaf 29) (.leaf 109)) (.node (.leaf 67) (.leaf 153)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 162)) (.leaf 75)) (.node (.leaf 35) (.leaf 117))) (.node (.node (.leaf 18) (.leaf 96)) (.node (.leaf 55) (.leaf 139)))) (.node (.node (.node (.leaf 10) (.leaf 85)) (.node (.leaf 45) (.leaf 128))) (.node (.node (.leaf 27) (.leaf 106)) (.node (.leaf 65) (.leaf 150))))) (.node (.node (.node (.node (.leaf 6) (.leaf 80)) (.node (.leaf 40) (.leaf 123))) (.node (.node (.leaf 22) (.leaf 101)) (.node (.leaf 60) (.leaf 145)))) (.node (.node (.node (.leaf 14) (.leaf 90)) (.node (.leaf 50) (.leaf 134))) (.node (.node (.leaf 31) (.leaf 112)) (.node (.leaf 70) (.leaf 156))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 160)) (.leaf 73)) (.node (.leaf 34) (.leaf 116))) (.node (.node (.leaf 17) (.leaf 94)) (.node (.leaf 54) (.leaf 138)))) (.node (.node (.node (.leaf 9) (.leaf 84)) (.node (.leaf 44) (.leaf 127))) (.node (.node (.leaf 26) (.leaf 105)) (.node (.leaf 63) (.leaf 149))))) (.node (.node (.node (.node (.leaf 5) (.leaf 79)) (.node (.leaf 39) (.leaf 121))) (.node (.node (.leaf 21) (.leaf 100)) (.node (.leaf 58) (.leaf 143)))) (.node (.node (.node (.leaf 13) (.leaf 89)) (.node (.leaf 49) (.leaf 132))) (.node (.node (.leaf 30) (.leaf 110)) (.node (.leaf 68) (.leaf 155)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 163)) (.leaf 76)) (.node (.leaf 37) (.leaf 119))) (.node (.node (.leaf 19) (.leaf 97)) (.node (.leaf 56) (.leaf 141)))) (.node (.node (.node (.leaf 11) (.leaf 86)) (.node (.leaf 46) (.leaf 129))) (.node (.node (.leaf 28) (.leaf 108)) (.node (.leaf 66) (.leaf 152))))) (.node (.node (.node (.node (.leaf 7) (.leaf 81)) (.node (.leaf 41) (.leaf 124))) (.node (.node (.leaf 23) (.leaf 102)) (.node (.leaf 61) (.leaf 146)))) (.node (.node (.node (.leaf 15) (.leaf 92)) (.node (.leaf 51) (.leaf 135))) (.node (.node (.leaf 32) (.leaf 113)) (.node (.leaf 71) (.leaf 157))))))))
private def tblTree_25 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 107)) (.leaf 58)) (.node (.node (.leaf 31) (.leaf 130)) (.leaf 83))) (.node (.node (.node (.leaf 16) (.leaf 119)) (.leaf 71)) (.node (.leaf 45) (.leaf 95)))) (.node (.node (.node (.node (.leaf 8) (.leaf 113)) (.leaf 64)) (.node (.node (.leaf 38) (.leaf 136)) (.leaf 89))) (.node (.node (.node (.leaf 24) (.leaf 125)) (.leaf 77)) (.node (.leaf 52) (.leaf 101))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 110)) (.leaf 61)) (.node (.node (.leaf 35) (.leaf 133)) (.leaf 86))) (.node (.node (.node (.leaf 20) (.leaf 122)) (.leaf 74)) (.node (.leaf 48) (.leaf 98)))) (.node (.node (.node (.node (.leaf 12) (.leaf 116)) (.leaf 68)) (.node (.leaf 42) (.leaf 92))) (.node (.node (.node (.leaf 27) (.leaf 128)) (.leaf 80)) (.node (.leaf 55) (.leaf 104)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 109)) (.leaf 60)) (.node (.node (.leaf 33) (.leaf 132)) (.leaf 85))) (.node (.node (.node (.leaf 18) (.leaf 120)) (.leaf 72)) (.node (.leaf 47) (.leaf 97)))) (.node (.node (.node (.node (.leaf 10) (.leaf 115)) (.leaf 66)) (.node (.node (.leaf 40) (.leaf 138)) (.leaf 91))) (.node (.node (.node (.leaf 25) (.leaf 126)) (.leaf 79)) (.node (.leaf 53) (.leaf 103))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 112)) (.leaf 63)) (.node (.node (.leaf 36) (.leaf 135)) (.leaf 88))) (.node (.node (.node (.leaf 22) (.leaf 123)) (.leaf 75)) (.node (.leaf 50) (.leaf 100)))) (.node (.node (.node (.node (.leaf 14) (.leaf 117)) (.leaf 69)) (.node (.leaf 43) (.leaf 94))) (.node (.node (.node (.leaf 29) (.leaf 129)) (.leaf 82)) (.node (.leaf 56) (.leaf 106))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 108)) (.leaf 59)) (.node (.node (.leaf 32) (.leaf 131)) (.leaf 84))) (.node (.node (.node (.leaf 17) (.leaf 120)) (.leaf 72)) (.node (.leaf 46) (.leaf 96)))) (.node (.node (.node (.node (.leaf 9) (.leaf 114)) (.leaf 65)) (.node (.node (.leaf 39) (.leaf 137)) (.leaf 90))) (.node (.node (.node (.leaf 24) (.leaf 125)) (.leaf 78)) (.node (.leaf 52) (.leaf 102))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 111)) (.leaf 62)) (.node (.node (.leaf 36) (.leaf 134)) (.leaf 87))) (.node (.node (.node (.leaf 21) (.leaf 123)) (.leaf 75)) (.node (.leaf 49) (.leaf 99)))) (.node (.node (.node (.node (.leaf 13) (.leaf 117)) (.leaf 68)) (.node (.leaf 42) (.leaf 93))) (.node (.node (.node (.leaf 28) (.leaf 128)) (.leaf 81)) (.node (.leaf 56) (.leaf 105)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 109)) (.leaf 60)) (.node (.node (.leaf 34) (.leaf 133)) (.leaf 85))) (.node (.node (.node (.leaf 19) (.leaf 121)) (.leaf 73)) (.node (.leaf 47) (.leaf 97)))) (.node (.node (.node (.node (.leaf 11) (.leaf 115)) (.leaf 67)) (.node (.leaf 41) (.leaf 91))) (.node (.node (.node (.leaf 26) (.leaf 127)) (.leaf 79)) (.node (.leaf 54) (.leaf 103))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 112)) (.leaf 64)) (.node (.node (.leaf 37) (.leaf 135)) (.leaf 88))) (.node (.node (.node (.leaf 23) (.leaf 124)) (.leaf 76)) (.node (.leaf 51) (.leaf 100)))) (.node (.node (.node (.node (.leaf 15) (.leaf 118)) (.leaf 70)) (.node (.leaf 44) (.leaf 94))) (.node (.node (.node (.leaf 30) (.leaf 130)) (.leaf 82)) (.node (.leaf 57) (.leaf 106))))))))
private def invTree_25 : NTree := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 156)) (.leaf 71)) (.node (.leaf 33) (.leaf 113))) (.node (.node (.leaf 16) (.leaf 92)) (.node (.leaf 52) (.leaf 134)))) (.node (.node (.node (.node (.leaf 8) (.leaf 168)) (.leaf 81)) (.node (.leaf 42) (.leaf 124))) (.node (.node (.leaf 24) (.leaf 102)) (.node (.leaf 61) (.leaf 145))))) (.node (.node (.node (.node (.node (.leaf 4) (.leaf 162)) (.leaf 76)) (.node (.leaf 37) (.leaf 118))) (.node (.node (.leaf 20) (.leaf 97)) (.node (.leaf 56) (.leaf 140)))) (.node (.node (.node (.leaf 12) (.leaf 87)) (.node (.leaf 47) (.leaf 129))) (.node (.node (.leaf 29) (.leaf 108)) (.node (.leaf 66) (.leaf 151)))))) (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 159)) (.leaf 74)) (.node (.leaf 35) (.leaf 116))) (.node (.node (.leaf 18) (.leaf 94)) (.node (.leaf 54) (.leaf 137)))) (.node (.node (.node (.node (.leaf 10) (.leaf 170)) (.leaf 84)) (.node (.leaf 44) (.leaf 126))) (.node (.node (.leaf 27) (.leaf 105)) (.node (.leaf 64) (.leaf 148))))) (.node (.node (.node (.node (.node (.leaf 6) (.leaf 165)) (.leaf 79)) (.node (.leaf 40) (.leaf 121))) (.node (.node (.leaf 22) (.leaf 100)) (.node (.leaf 59) (.leaf 143)))) (.node (.node (.node (.leaf 14) (.leaf 89)) (.node (.leaf 49) (.leaf 132))) (.node (.node (.leaf 31) (.leaf 110)) (.node (.leaf 69) (.leaf 154))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 158)) (.leaf 73)) (.node (.leaf 34) (.leaf 114))) (.node (.node (.leaf 17) (.leaf 93)) (.node (.leaf 53) (.leaf 136)))) (.node (.node (.node (.node (.leaf 9) (.leaf 169)) (.leaf 83)) (.node (.leaf 43) (.leaf 125))) (.node (.node (.leaf 26) (.leaf 104)) (.node (.leaf 63) (.leaf 147))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 163)) (.leaf 78)) (.node (.leaf 39) (.leaf 120))) (.node (.node (.leaf 21) (.leaf 98)) (.node (.leaf 58) (.leaf 141)))) (.node (.node (.node (.leaf 13) (.leaf 88)) (.node (.leaf 48) (.leaf 130))) (.node (.node (.leaf 30) (.leaf 109)) (.node (.leaf 68) (.leaf 152)))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 161)) (.leaf 75)) (.node (.leaf 36) (.leaf 117))) (.node (.node (.leaf 19) (.leaf 96)) (.node (.leaf 55) (.leaf 138)))) (.node (.node (.node (.leaf 11) (.leaf 85)) (.node (.leaf 46) (.leaf 128))) (.node (.node (.leaf 28) (.leaf 106)) (.node (.leaf 65) (.leaf 149))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 166)) (.leaf 80)) (.node (.leaf 41) (.leaf 122))) (.node (.node (.leaf 23) (.leaf 101)) (.node (.leaf 60) (.leaf 144)))) (.node (.node (.node (.leaf 15) (.leaf 90)) (.node (.leaf 50) (.leaf 133))) (.node (.node (.leaf 32) (.leaf 112)) (.node (.leaf 70) (.leaf 155))))))))

private def tblSizeOf (g : ℕ) : ℕ :=
  match g with
  | 4 => 102
  | 5 => 93
  | 6 => 99
  | 7 => 103
  | 8 => 110
  | 9 => 77
  | 10 => 82
  | 11 => 88
  | 12 => 95
  | 13 => 101
  | 14 => 107
  | 15 => 112
  | 16 => 119
  | 17 => 123
  | 18 => 129
  | 19 => 135
  | 20 => 142
  | 21 => 147
  | 22 => 154
  | 23 => 159
  | 24 => 166
  | 25 => 171
  | _ => 0

private def tblTreeOf (g : ℕ) : NTree :=
  match g with
  | 4 => tblTree_4
  | 5 => tblTree_5
  | 6 => tblTree_6
  | 7 => tblTree_7
  | 8 => tblTree_8
  | 9 => tblTree_9
  | 10 => tblTree_10
  | 11 => tblTree_11
  | 12 => tblTree_12
  | 13 => tblTree_13
  | 14 => tblTree_14
  | 15 => tblTree_15
  | 16 => tblTree_16
  | 17 => tblTree_17
  | 18 => tblTree_18
  | 19 => tblTree_19
  | 20 => tblTree_20
  | 21 => tblTree_21
  | 22 => tblTree_22
  | 23 => tblTree_23
  | 24 => tblTree_24
  | 25 => tblTree_25
  | _ => .leaf 0

private def invTreeOf (g : ℕ) : NTree :=
  match g with
  | 4 => invTree_4
  | 5 => invTree_5
  | 6 => invTree_6
  | 7 => invTree_7
  | 8 => invTree_8
  | 9 => invTree_9
  | 10 => invTree_10
  | 11 => invTree_11
  | 12 => invTree_12
  | 13 => invTree_13
  | 14 => invTree_14
  | 15 => invTree_15
  | 16 => invTree_16
  | 17 => invTree_17
  | 18 => invTree_18
  | 19 => invTree_19
  | 20 => invTree_20
  | 21 => invTree_21
  | 22 => invTree_22
  | 23 => invTree_23
  | 24 => invTree_24
  | 25 => invTree_25
  | _ => .leaf 0


/-! ### Part 4: Regime B (4 <= g <= 8) -/

private def checkAlphaBG (g : ℕ) : Bool :=
  (1 ≤ tblSizeOf g) &&
  checkAlphaFast g (tblSizeOf g) (tblTreeOf g) (invTreeOf g) &&
  (8 * (g - 2) ≤ (tblTreeOf g).get (tblSizeOf g - 1))

private def checkCodBG (g : ℕ) : Bool :=
  allRange (fun m => codingCheck g m (m - (tblTreeOf g).get m)) 9 0 (tblSizeOf g)

private lemma checkAlphaB_4 : checkAlphaBG 4 = true := by decide
private lemma checkAlphaB_5 : checkAlphaBG 5 = true := by decide
private lemma checkAlphaB_6 : checkAlphaBG 6 = true := by decide
private lemma checkAlphaB_7 : checkAlphaBG 7 = true := by decide
private lemma checkAlphaB_8 : checkAlphaBG 8 = true := by decide

private lemma checkCodB_4 : checkCodBG 4 = true := by decide
private lemma checkCodB_5 : checkCodBG 5 = true := by decide
private lemma checkCodB_6 : checkCodBG 6 = true := by decide
private lemma checkCodB_7 : checkCodBG 7 = true := by decide
private lemma checkCodB_8 : checkCodBG 8 = true := by decide

private lemma checkRegimeB_of_range {g : ℕ} (hg4 : 4 ≤ g) (hg8 : g ≤ 8) :
    checkAlphaBG g = true ∧ checkCodBG g = true := by
  interval_cases g
  · exact ⟨checkAlphaB_4, checkCodB_4⟩
  · exact ⟨checkAlphaB_5, checkCodB_5⟩
  · exact ⟨checkAlphaB_6, checkCodB_6⟩
  · exact ⟨checkAlphaB_7, checkCodB_7⟩
  · exact ⟨checkAlphaB_8, checkCodB_8⟩

private lemma regime_B {g n : ℕ} (G : Digraph (Fin n)) (hg4 : 4 ≤ g) (hg8 : g ≤ 8)
    (hgn : g ≤ n) (hg : HasGirthAtLeast G g) : 2 ^ tau G ≤ A n g := by
  obtain ⟨hchkA, hchkC⟩ := checkRegimeB_of_range hg4 hg8
  unfold checkAlphaBG at hchkA
  unfold checkCodBG at hchkC
  set N := tblSizeOf g
  set tbl := tblTreeOf g
  set inv := invTreeOf g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
  rcases hchkA with ⟨⟨hN1, htbl_ok⟩, htbl_end⟩
  by_cases hlt : n < N
  · have ha : tbl.get n ≤ alpha G := alpha_fast_sound hg4 tbl inv htbl_ok n hlt G hg
    have hcod := allRange_sound 9 0 N hchkC n (by omega) hlt
    have hpow := coding_of_check (by omega : 1 ≤ g) hcod
    have hta := tau_add_alpha G
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : tau G ≤ n - tbl.get n)) hpow
  · obtain ⟨H, hHg, hHa⟩ := induced_prefix_alpha G (by omega : N - 1 ≤ n) hg
    have hH_lb := alpha_fast_sound hg4 tbl inv htbl_ok (N - 1) (by omega) H hHg
    have halpha_ge : 8 * (g - 2) ≤ alpha G := by omega
    have hW := n_le_Wrec_alpha hg4
      (alphaFn := fun _ M => alpha M)
      (HasGirth := fun _ M g' => HasGirthAtLeast M g')
      (bfsAlphaProp_of_girth g (by omega))
      (fun _ M hMg hm1 => by have := min_n_pred_girth_le_alpha M hMg; omega)
      n G hg
    have hWexp := Wrec_le_exp_small_r (r := g - 2) (by omega) (by omega) (alpha G) halpha_ge
    have hnR : (n : ℝ) ≤ (Wrec (g - 2) (alpha G) : ℝ) := by exact_mod_cast hW
    exact varshamov_of_real_bound G (by omega) hgn (le_trans hnR hWexp)

/-! ### Part 5: Regime C (9 <= g <= 25) -/

private def checkAlphaCG (g : ℕ) : Bool :=
  (1 ≤ tblSizeOf g) &&
  checkAlphaFast g (tblSizeOf g) (tblTreeOf g) (invTreeOf g) &&
  (6 * (g - 2) ≤ (tblTreeOf g).get (tblSizeOf g - 1))

private def checkCodCG (g : ℕ) : Bool :=
  allRange (fun m =>
    let a := (tblTreeOf g).get m
    (m ≤ a + 1 || m + (g - 2) ≤ 2 * a + 1) && codingCheck g m (m - a)) 9 0 (tblSizeOf g)

private lemma checkAlphaC_9 : checkAlphaCG 9 = true := by decide
private lemma checkAlphaC_10 : checkAlphaCG 10 = true := by decide
private lemma checkAlphaC_11 : checkAlphaCG 11 = true := by decide
private lemma checkAlphaC_12 : checkAlphaCG 12 = true := by decide
private lemma checkAlphaC_13 : checkAlphaCG 13 = true := by decide
private lemma checkAlphaC_14 : checkAlphaCG 14 = true := by decide
private lemma checkAlphaC_15 : checkAlphaCG 15 = true := by decide
private lemma checkAlphaC_16 : checkAlphaCG 16 = true := by decide
private lemma checkAlphaC_17 : checkAlphaCG 17 = true := by decide
private lemma checkAlphaC_18 : checkAlphaCG 18 = true := by decide
private lemma checkAlphaC_19 : checkAlphaCG 19 = true := by decide
private lemma checkAlphaC_20 : checkAlphaCG 20 = true := by decide
private lemma checkAlphaC_21 : checkAlphaCG 21 = true := by decide
private lemma checkAlphaC_22 : checkAlphaCG 22 = true := by decide
private lemma checkAlphaC_23 : checkAlphaCG 23 = true := by decide
private lemma checkAlphaC_24 : checkAlphaCG 24 = true := by decide
private lemma checkAlphaC_25 : checkAlphaCG 25 = true := by decide

private lemma checkCodC_9 : checkCodCG 9 = true := by decide
private lemma checkCodC_10 : checkCodCG 10 = true := by decide
private lemma checkCodC_11 : checkCodCG 11 = true := by decide
private lemma checkCodC_12 : checkCodCG 12 = true := by decide
private lemma checkCodC_13 : checkCodCG 13 = true := by decide
private lemma checkCodC_14 : checkCodCG 14 = true := by decide
private lemma checkCodC_15 : checkCodCG 15 = true := by decide
private lemma checkCodC_16 : checkCodCG 16 = true := by decide
private lemma checkCodC_17 : checkCodCG 17 = true := by decide
private lemma checkCodC_18 : checkCodCG 18 = true := by decide
private lemma checkCodC_19 : checkCodCG 19 = true := by decide
private lemma checkCodC_20 : checkCodCG 20 = true := by decide
private lemma checkCodC_21 : checkCodCG 21 = true := by decide
private lemma checkCodC_22 : checkCodCG 22 = true := by decide
private lemma checkCodC_23 : checkCodCG 23 = true := by decide
private lemma checkCodC_24 : checkCodCG 24 = true := by decide
private lemma checkCodC_25 : checkCodCG 25 = true := by decide

private lemma checkRegimeC_of_range {g : ℕ} (hg9 : 9 ≤ g) (hg25 : g ≤ 25) :
    checkAlphaCG g = true ∧ checkCodCG g = true := by
  interval_cases g
  · exact ⟨checkAlphaC_9, checkCodC_9⟩
  · exact ⟨checkAlphaC_10, checkCodC_10⟩
  · exact ⟨checkAlphaC_11, checkCodC_11⟩
  · exact ⟨checkAlphaC_12, checkCodC_12⟩
  · exact ⟨checkAlphaC_13, checkCodC_13⟩
  · exact ⟨checkAlphaC_14, checkCodC_14⟩
  · exact ⟨checkAlphaC_15, checkCodC_15⟩
  · exact ⟨checkAlphaC_16, checkCodC_16⟩
  · exact ⟨checkAlphaC_17, checkCodC_17⟩
  · exact ⟨checkAlphaC_18, checkCodC_18⟩
  · exact ⟨checkAlphaC_19, checkCodC_19⟩
  · exact ⟨checkAlphaC_20, checkCodC_20⟩
  · exact ⟨checkAlphaC_21, checkCodC_21⟩
  · exact ⟨checkAlphaC_22, checkCodC_22⟩
  · exact ⟨checkAlphaC_23, checkCodC_23⟩
  · exact ⟨checkAlphaC_24, checkCodC_24⟩
  · exact ⟨checkAlphaC_25, checkCodC_25⟩

private lemma regime_C {g n : ℕ} (G : Digraph (Fin n)) (hg9 : 9 ≤ g) (hg25 : g ≤ 25)
    (hgn : g ≤ n) (hg : HasGirthAtLeast G g) : 2 ^ tau G ≤ A n g := by
  obtain ⟨hchkA, hchkC⟩ := checkRegimeC_of_range hg9 hg25
  unfold checkAlphaCG at hchkA
  unfold checkCodCG at hchkC
  set N := tblSizeOf g
  set tbl := tblTreeOf g
  set inv := invTreeOf g
  set r := g - 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
  rcases hchkA with ⟨⟨hN1, htbl_ok⟩, htbl_end⟩
  by_cases hlt : n < N
  · have ha : tbl.get n ≤ alpha G := alpha_fast_sound (by omega) tbl inv htbl_ok n hlt G hg
    have hrow := allRange_sound 9 0 N hchkC n (by omega) hlt
    simp only [Bool.and_eq_true] at hrow
    have hpow := coding_of_check (by omega : 1 ≤ g) hrow.2
    have hta := tau_add_alpha G
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : tau G ≤ n - tbl.get n)) hpow
  · obtain ⟨H0, hH0g, hH0a⟩ := induced_prefix_alpha G (by omega : N - 1 ≤ n) hg
    have hH0_lb := alpha_fast_sound (by omega) tbl inv htbl_ok (N - 1) (by omega) H0 hH0g
    have halpha_ge : 6 * r ≤ alpha G := by omega
    have hUnuc : (n : ℝ) ≤ Unuc 2 r (alpha G) :=
      nuclear_weapon_induction (g := g) (K0 := 6 * r) (by omega) (by omega)
        (Unuc_mono (by norm_num) (by omega)) (Unuc_convex (by omega))
        (alphaFn := fun _ M => alpha M)
        (HasGirth := fun _ M g' => HasGirthAtLeast M g')
        (bfsAlphaProp_of_girth g (by omega))
        (fun _ M => by have := tau_add_alpha M; omega)
        (fun m M hMg hma => by
          have hmlt : m < N := by
            by_contra hge
            obtain ⟨H', hH'g, hH'a⟩ := induced_prefix_alpha M (by omega : N - 1 ≤ m) hMg
            have hlb := alpha_fast_sound (by omega) tbl inv htbl_ok (N - 1) (by omega) H' hH'g
            omega
          have haM := alpha_fast_sound (by omega) tbl inv htbl_ok m hmlt M hMg
          have hrow := allRange_sound 9 0 N hchkC m (by omega) hmlt
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
          have haMR : (tbl.get m : ℝ) ≤ (alpha M : ℝ) := by exact_mod_cast haM
          unfold Unuc
          rcases hrow.1 with hlin1 | hlin2
          · have h1R : (m : ℝ) ≤ (tbl.get m : ℝ) + 1 := by exact_mod_cast hlin1
            exact le_trans (by linarith) (le_max_left _ _)
          · have h2R : (m : ℝ) + (r : ℝ) ≤ 2 * (tbl.get m : ℝ) + 1 := by exact_mod_cast hlin2
            exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _)))
        (fun K hK => (Unuc_steps_of_exp (s := 2) (by norm_num) (by norm_num) (r := r) (K0 := 6 * r)
          (by omega) (by omega) hK (fun M hM => Unuc_eq_exp_med (by omega) (by omega))).1)
        (fun K hK => (Unuc_steps_of_exp (s := 2) (by norm_num) (by norm_num) (r := r) (K0 := 6 * r)
          (by omega) (by omega) hK (fun M hM => Unuc_eq_exp_med (by omega) (by omega))).2)
        n G hg
    rw [Unuc_eq_exp_med (by omega) (by omega : 5 * r - 1 ≤ alpha G)] at hUnuc
    have hrnonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 * (r : ℝ) := by positivity
    exact varshamov_of_real_bound G (by omega) hgn (by linarith)

/-! ### Part 6: Shared bucket finder and Large-n theorem for ALL g >= 26 -/

private lemma exists_min_bucket {g n : ℕ} (h35 : 200 * n < cVal 35 * g) :
    ∃ k ≤ 35, 200 * n < cVal k * g ∧ (1 ≤ k → cVal (k - 1) * g ≤ 200 * n) := by
  have hex : ∃ k, k ≤ 35 ∧ 200 * n < cVal k * g := ⟨35, le_rfl, h35⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro hk1
  have hlt : k - 1 < k := by omega
  have hnot := Nat.find_min hex hlt
  push Not at hnot
  exact hnot (by omega)

private lemma checkBase26_true :
    ((List.range 35).all fun i =>
      let k := i + 1
      (200 ≤ cVal (k - 1)) &&
      (200 * k ≤ cVal (k - 1) * 26) &&
      (800 * k ≤ (cVal (k - 1) - 200) * 26 + 1000)) = true := by
  decide

private lemma regime_ge_26_large {g n : ℕ} (G : Digraph (Fin n)) (hg26 : 26 ≤ g)
    (hbig : cVal 35 * g ≤ 200 * n) (hg : HasGirthAtLeast G g) : 2 ^ tau G ≤ A n g := by
  have hc35 : cVal 35 = 1289 := by decide
  have hgn : g ≤ n := by rw [hc35] at hbig; omega
  set r := g - 2
  set n0 := (1289 * g - 1) / 200
  have hn0_lt : 200 * n0 < cVal 35 * g := by rw [hc35]; omega
  have hn0_le : n0 ≤ n := by rw [hc35] at hbig; omega
  have hn0_ge : 5 * r + 35 ≤ n0 := by omega
  obtain ⟨H0, hH0g, hH0a⟩ := induced_prefix_alpha G hn0_le hg
  have htau0 : tau H0 ≤ 35 := tau_step_integral (by omega) (by omega) H0 hH0g hn0_lt
  have hta0 := tau_add_alpha H0
  have halpha_ge : 5 * r ≤ alpha G := by omega
  have hUnuc : (n : ℝ) ≤ Unuc ((4 : ℝ) / 3) r (alpha G) :=
    nuclear_weapon_induction (g := g) (K0 := 5 * r) (by omega) (by omega)
      (Unuc_mono (by norm_num) (by omega)) (Unuc_convex (by omega))
      (alphaFn := fun _ M => alpha M)
      (HasGirth := fun _ M g' => HasGirthAtLeast M g')
      (bfsAlphaProp_of_girth g (by omega))
      (fun _ M => by have := tau_add_alpha M; omega)
      (fun m M hMg hma => by
        have hmlt : 200 * m < cVal 35 * g := by
          by_contra hge
          push Not at hge
          have hn0_lem : n0 ≤ m := by rw [hc35] at hge; omega
          obtain ⟨H', hH'g, hH'a⟩ := induced_prefix_alpha M hn0_lem hMg
          have htau' : tau H' ≤ 35 := tau_step_integral (by omega) (by omega) H' hH'g hn0_lt
          have hta' := tau_add_alpha H'
          omega
        obtain ⟨k, hk35, hklt, hkmin⟩ := exists_min_bucket hmlt
        have htauM : tau M ≤ k := tau_step_integral hk35 (by omega) M hMg hklt
        have htaM := tau_add_alpha M
        by_cases hk0 : k = 0
        · subst hk0
          have hmR : (m : ℝ) ≤ (alpha M : ℝ) + 1 := by
            have : m = alpha M := by omega
            exact_mod_cast (by omega : m ≤ alpha M + 1)
          exact le_trans hmR (le_max_left _ _)
        · have hk1 : 1 ≤ k := by omega
          have hcm := hkmin hk1
          have hb := List.all_eq_true.mp checkBase26_true (k - 1) (List.mem_range.mpr (by omega))
          have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          rcases hb with ⟨⟨hc200, hkm26⟩, hlin26⟩
          have hlin_g : 800 * k ≤ (cVal (k - 1) - 200) * g + 1000 := by
            have hmul : (cVal (k - 1) - 200) * 26 ≤ (cVal (k - 1) - 200) * g :=
              Nat.mul_le_mul_left _ hg26
            omega
          have hkm : k ≤ m := by
            have hmul : cVal (k - 1) * 26 ≤ cVal (k - 1) * g := Nat.mul_le_mul_left _ hg26
            omega
          have h600 : 800 * k + 200 * g ≤ 200 * m + 1000 := by
            have hmul : (cVal (k - 1) - 200) * g + 200 * g = cVal (k - 1) * g := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hc200]
            omega
          have h600R : (600 : ℝ) * (m : ℝ) ≤
              800 * (alpha M : ℝ) - 200 * (r : ℝ) + 600 := by
            have ha_ge : (m : ℝ) - (k : ℝ) ≤ (alpha M : ℝ) := by
              have : m ≤ alpha M + k := by omega
              have hR : (m : ℝ) ≤ (alpha M : ℝ) + (k : ℝ) := by exact_mod_cast this
              linarith
            have h600_cast : (800 : ℝ) * (k : ℝ) + 200 * (g : ℝ) ≤ 200 * (m : ℝ) + 1000 := by
              exact_mod_cast h600
            have hr_cast : (r : ℝ) = (g : ℝ) - 2 := by
              have : r + 2 = g := by omega
              have hR : (r : ℝ) + 2 = (g : ℝ) := by exact_mod_cast this
              linarith
            linarith
          unfold Unuc
          exact le_trans (by linarith : (m : ℝ) ≤ (4 : ℝ) / 3 * (alpha M : ℝ) - ((4 : ℝ) / 3 - 1) * (r : ℝ) + 1)
            (le_trans (le_max_left _ _) (le_max_right _ _)))
      (fun K hK => (Unuc_steps_of_exp (s := (4 : ℝ) / 3) (by norm_num) (by norm_num)
        (r := r) (K0 := 5 * r) (by omega) (by omega) hK
        (fun M hM => Unuc_eq_exp_g21 (by omega) (by omega))).1)
      (fun K hK => (Unuc_steps_of_exp (s := (4 : ℝ) / 3) (by norm_num) (by norm_num)
        (r := r) (K0 := 5 * r) (by omega) (by omega) hK
        (fun M hM => Unuc_eq_exp_g21 (by omega) (by omega))).2)
      n G hg
  rw [Unuc_eq_exp_g21 (by omega) (by omega : 4 * r - 1 ≤ alpha G)] at hUnuc
  have hrnonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 * (r : ℝ) := by positivity
  exact varshamov_of_real_bound G (by omega) hgn (by linarith)

/-! ### Part 7: Regime D (26 <= g <= 72, 200*n < 1289*g) -/

private def checkRegimeDG (g : ℕ) : Bool :=
  (List.range 33).all fun i =>
    let k := i + 3
    let n_hi := (cVal k * g - 1) / 200
    let n_lo := if k == 3 then g + (3 * ((g + 1) / 2) + 1) / 2
                else (cVal (k - 1) * g + 199) / 200
    if n_lo ≤ n_hi then codingCheck g n_lo k else true

private lemma checkRegimeD_true :
    ((List.range 47).all fun i => checkRegimeDG (i + 26)) = true := by
  decide

private lemma regime_D_small {g n : ℕ} (G : Digraph (Fin n)) (hg26 : 26 ≤ g) (hg72 : g ≤ 72)
    (hsmall : 200 * n < cVal 35 * g) (hg : HasGirthAtLeast G g) : 2 ^ tau G ≤ A n g := by
  obtain ⟨k, hk35, hklt, hkmin⟩ := exists_min_bucket hsmall
  have htau : tau G ≤ k := tau_step_integral hk35 (by omega) G hg hklt
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : tau G = 0 := by omega
    rw [h0]
    simpa using one_le_A n g
  · by_cases hk1 : k = 1
    · subst hk1
      have hge := hkmin (by omega)
      have hc0 : cVal 0 = 200 := by decide
      rw [hc0] at hge
      exact le_trans (Nat.pow_le_pow_right (by omega) htau) (by simpa using two_le_A (by omega) (by omega))
    · by_cases hk2 : k = 2
      · subst hk2
        have hge := hkmin (by omega)
        have hc1 : cVal 1 = 300 := by decide
        rw [hc1] at hge
        exact le_trans (Nat.pow_le_pow_right (by omega) htau)
          (by simpa using four_le_A_of_three_block (by omega) (by omega))
      · have hk3 : 3 ≤ k := by omega
        have hchkG := List.all_eq_true.mp checkRegimeD_true (g - 26) (List.mem_range.mpr (by omega))
        have hg_eq : g - 26 + 26 = g := by omega
        rw [hg_eq] at hchkG
        have hchkK := List.all_eq_true.mp hchkG (k - 3) (List.mem_range.mpr (by omega))
        have hk_eq : k - 3 + 3 = k := by omega
        simp only [hk_eq] at hchkK
        by_cases hk3eq : k = 3
        · subst hk3eq
          by_cases hL2 : 2 * (n - g) < 3 * ((g + 1) / 2)
          · have htau2 := tau_le_two_of_lemma2 G (by omega) hg hL2
            have hge := hkmin (by omega)
            have hc2 : cVal 2 = 350 := by decide
            rw [hc2] at hge
            exact le_trans (Nat.pow_le_pow_right (by omega) htau2)
              (by simpa using four_le_A_of_three_block (by omega) (by omega))
          · have hge := hkmin (by omega)
            have hc2 : cVal 2 = 350 := by decide
            rw [hc2] at hge
            set n_lo := g + (3 * ((g + 1) / 2) + 1) / 2
            set n_hi := (cVal 3 * g - 1) / 200
            have hn_lo_le : n_lo ≤ n := by omega
            have hn_le_hi : n ≤ n_hi := by omega
            have hle_lohi : n_lo ≤ n_hi := by omega
            simp only [beq_self_eq_true, ↓reduceIte, hle_lohi] at hchkK
            have hcod := coding_of_check (by omega : 1 ≤ g) hchkK
            exact le_trans (Nat.pow_le_pow_right (by omega) htau)
              (le_trans hcod (A_mono_len hn_lo_le))
        · have hk4 : 4 ≤ k := by omega
          have hge := hkmin (by omega)
          set n_lo := (cVal (k - 1) * g + 199) / 200
          set n_hi := (cVal k * g - 1) / 200
          have hn_lo_le : n_lo ≤ n := by omega
          have hn_le_hi : n ≤ n_hi := by omega
          have hle_lohi : n_lo ≤ n_hi := by omega
          have hne3 : (k == 3) = false := by
            simp only [beq_eq_false_iff_ne]
            omega
          simp only [hne3, Bool.false_eq_true, ↓reduceIte, hle_lohi] at hchkK
          have hcod := coding_of_check (by omega : 1 ≤ g) hchkK
          exact le_trans (Nat.pow_le_pow_right (by omega) htau)
            (le_trans hcod (A_mono_len hn_lo_le))

/-! ### Part 8: Regime E (73 <= g, 200*n < 1289*g) - 100% Analytic to Infinity! -/

private lemma fano7_beats_lemma2 {g n : ℕ} (hg3 : 3 ≤ g)
    (h : ¬ (2 * (n - g) < 3 * ((g + 1) / 2))) : g ≤ fano7Dist n := by
  unfold fano7Dist
  have hmod : n % 7 < 7 := Nat.mod_lt n (by omega)
  have hdiv : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  have h7g : 7 * g ≤ 4 * n ∧ (g % 2 = 1 → 7 * g + 3 ≤ 4 * n) := by omega
  interval_cases hr : n % 7 <;> simp <;> omega

private lemma simplex15_rem_lb :
    ((List.range 15).all fun r =>
      8 * r ≤ 15 * max ([0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7].getD r 0)
                       ([0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7].getD r 0) + 24) = true := by
  decide

private lemma simplex15_linear_lb (n : ℕ) : 8 * n ≤ 15 * simplex15Dist n + 24 := by
  unfold simplex15Dist
  have hr := List.all_eq_true.mp simplex15_rem_lb (n % 15) (List.mem_range.mpr (Nat.mod_lt n (by omega)))
  have hr' := of_decide_eq_true hr
  have hdiv : n = 15 * (n / 15) + n % 15 := (Nat.div_add_mod n 15).symm
  have hmax : max (8 * (n / 15) + [0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7].getD (n % 15) 0)
                  (8 * (n / 15) + [0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7].getD (n % 15) 0) =
      8 * (n / 15) + max ([0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 5, 6, 6, 7].getD (n % 15) 0)
                         ([0, 0, 0, 0, 1, 1, 2, 3, 4, 4, 4, 4, 5, 6, 7].getD (n % 15) 0) := by
    omega
  rw [hmax]
  omega

private lemma simplex31_rem_lb :
    ((List.range 31).all fun r =>
      16 * r ≤ 31 * [0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 5, 6, 7, 7, 7, 8, 9, 10, 10, 10, 11, 12, 12, 13, 14, 14, 15].getD r 0 + 71) = true := by
  decide

private lemma simplex31_linear_lb (n : ℕ) : 16 * n ≤ 31 * simplex31Dist n + 71 := by
  unfold simplex31Dist
  have hr := List.all_eq_true.mp simplex31_rem_lb (n % 31) (List.mem_range.mpr (Nat.mod_lt n (by omega)))
  have hr' := of_decide_eq_true hr
  have hdiv : n = 31 * (n / 31) + n % 31 := (Nat.div_add_mod n 31).symm
  omega

private lemma simplex63_rem_lb :
    ((List.range 63).all fun r =>
      32 * r ≤ 63 * [0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 14, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 23, 24, 24, 25, 26, 26, 26, 27, 28, 28, 29, 30, 30, 31].getD r 0 + 181) = true := by
  decide

private lemma simplex63_linear_lb (n : ℕ) : 32 * n ≤ 63 * simplex63Dist n + 181 := by
  unfold simplex63Dist
  have hr := List.all_eq_true.mp simplex63_rem_lb (n % 63) (List.mem_range.mpr (Nat.mod_lt n (by omega)))
  have hr' := of_decide_eq_true hr
  have hdiv : n = 63 * (n / 63) + n % 63 := (Nat.div_add_mod n 63).symm
  omega

private lemma rm1_6_linear_lb (n : ℕ) : n ≤ 2 * rm1Dist 6 n + 32 := by
  unfold rm1Dist
  have hdiv : n = 64 * (n / 64) + n % 64 := (Nat.div_add_mod n 64).symm
  have hmod : n % 64 < 64 := Nat.mod_lt n (by omega)
  norm_num
  omega

private def checkRuleE (k P2 C1 C2 : ℕ) : Bool :=
  (200 * P2 ≤ C1 * cVal (k - 1)) &&
  (200 * (100 * k) ≤ (C1 * cVal (k - 1) - 200 * P2) * 73 + 200 * C2)

private lemma checkRegimeE_true :
    ((List.range 28).all fun i =>
      let k := i + 8
      (200 ≤ cVal (k - 1)) &&
      (checkRuleE k 59 26 192 ||
       checkRuleE k 100 41 259 ||
       checkRuleE k 159 58 360 ||
       checkRuleE k 233 73 493)) = true := by
  decide

private lemma linear_rule_of_checkRuleE {g n k P2 C1 C2 : ℕ}
    (hg73 : 73 ≤ g) (hge : cVal (k - 1) * g ≤ 200 * n)
    (hchk : checkRuleE k P2 C1 C2 = true) :
    100 * k + P2 * g ≤ C1 * n + C2 := by
  unfold checkRuleE at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hslope, h73⟩
  have hmul_g : (C1 * cVal (k - 1) - 200 * P2) * 73 ≤ (C1 * cVal (k - 1) - 200 * P2) * g :=
    Nat.mul_le_mul_left _ hg73
  have hsub_add : (C1 * cVal (k - 1) - 200 * P2) * g + 200 * P2 * g = C1 * cVal (k - 1) * g := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hslope]
  have hC1 : C1 * (cVal (k - 1) * g) ≤ C1 * (200 * n) := Nat.mul_le_mul_left C1 hge
  have hassoc1 : C1 * cVal (k - 1) * g = C1 * (cVal (k - 1) * g) := Nat.mul_assoc _ _ _
  have hassoc2 : C1 * (200 * n) = 200 * (C1 * n) := by ring
  have hP2g : 200 * P2 * g = 200 * (P2 * g) := by ring
  omega

private lemma regime_E_small {g n : ℕ} (G : Digraph (Fin n)) (hg73 : 73 ≤ g)
    (hsmall : 200 * n < cVal 35 * g) (hg : HasGirthAtLeast G g) : 2 ^ tau G ≤ A n g := by
  obtain ⟨k, hk35, hklt, hkmin⟩ := exists_min_bucket hsmall
  have htau : tau G ≤ k := tau_step_integral hk35 (by omega) G hg hklt
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : tau G = 0 := by omega
    rw [h0]
    simpa using one_le_A n g
  · by_cases hk1 : k = 1
    · subst hk1
      have hge := hkmin (by omega)
      have hc0 : cVal 0 = 200 := by decide
      rw [hc0] at hge
      exact le_trans (Nat.pow_le_pow_right (by omega) htau)
        (by simpa using two_le_A (by omega) (by omega))
    · by_cases hk2 : k = 2
      · subst hk2
        have hge := hkmin (by omega)
        have hc1 : cVal 1 = 300 := by decide
        rw [hc1] at hge
        exact le_trans (Nat.pow_le_pow_right (by omega) htau)
          (by simpa using four_le_A_of_three_block (by omega) (by omega))
      · by_cases hk3 : k = 3
        · subst hk3
          have hge := hkmin (by omega)
          have hc2 : cVal 2 = 350 := by decide
          rw [hc2] at hge
          by_cases hL2 : 2 * (n - g) < 3 * ((g + 1) / 2)
          · have htau2 := tau_le_two_of_lemma2 G (by omega) hg hL2
            exact le_trans (Nat.pow_le_pow_right (by omega) htau2)
              (by simpa using four_le_A_of_three_block (by omega) (by omega))
          · have hfano := fano7_beats_lemma2 (by omega) hL2
            exact le_trans (Nat.pow_le_pow_right (by omega) htau)
              (by simpa using eight_le_A_of_fano7 (by omega) hfano)
        · by_cases hk4 : k = 4
          · subst hk4
            have hge := hkmin (by omega)
            have hc3 : cVal 3 = 390 := by decide
            rw [hc3] at hge
            have hlb := simplex15_linear_lb n
            exact le_trans (Nat.pow_le_pow_right (by omega) htau)
              (by simpa using sixteen_le_A_of_simplex15 (by omega) (by omega))
          · by_cases hk5 : k = 5
            · subst hk5
              have hge := hkmin (by omega)
              have hc4 : cVal 4 = 430 := by decide
              rw [hc4] at hge
              have hlb := simplex31_linear_lb n
              exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                (by simpa using thirtytwo_le_A_of_simplex31 (by omega) (by omega))
            · by_cases hk6 : k = 6
              · subst hk6
                have hge := hkmin (by omega)
                have hc5 : cVal 5 = 469 := by decide
                rw [hc5] at hge
                have hlb := simplex63_linear_lb n
                exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                  (by simpa using sixtyfour_le_A_of_simplex63 (by omega) (by omega))
              · by_cases hk7 : k = 7
                · subst hk7
                  have hge := hkmin (by omega)
                  have hc6 : cVal 6 = 506 := by decide
                  rw [hc6] at hge
                  have hlb := rm1_6_linear_lb n
                  have hrm := rm1_le_A (r := 6) (n := n) (d := g) (by omega) (by omega) (by omega)
                  exact le_trans (Nat.pow_le_pow_right (by omega) htau) (by simpa using hrm)
                · have hk8 : 8 ≤ k := by omega
                  have hge := hkmin (by omega)
                  have hchk := List.all_eq_true.mp checkRegimeE_true (k - 8)
                    (List.mem_range.mpr (by omega))
                  have hk_eq : k - 8 + 8 = k := by omega
                  rw [hk_eq] at hchk
                  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
                  rcases hchk with ⟨hc200, ((hr1 | hr2) | hr3) | hr4⟩
                  · have hn_ge_g : g ≤ n := by
                      have : 200 * g ≤ cVal (k - 1) * g := Nat.mul_le_mul_right g hc200
                      omega
                    have hlin := linear_rule_of_checkRuleE hg73 hge hr1
                    exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                      (varshamov_rule_3_2 (by omega) (by omega) (by omega) (by omega) hlin)
                  · have hn_ge_g : g ≤ n := by
                      have : 200 * g ≤ cVal (k - 1) * g := Nat.mul_le_mul_right g hc200
                      omega
                    have hlin := linear_rule_of_checkRuleE hg73 hge hr2
                    exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                      (varshamov_rule_2_1 (by omega) (by omega) (by omega) (by omega) hlin)
                  · have hn_ge_g : g ≤ n := by
                      have : 200 * g ≤ cVal (k - 1) * g := Nat.mul_le_mul_right g hc200
                      omega
                    have hlin := linear_rule_of_checkRuleE hg73 hge hr3
                    exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                      (varshamov_rule_3_1 (by omega) (by omega) (by omega) (by omega) hlin)
                  · have hn_ge_g : g ≤ n := by
                      have : 200 * g ≤ cVal (k - 1) * g := Nat.mul_le_mul_right g hc200
                      omega
                    have hlin := linear_rule_of_checkRuleE hg73 hge hr4
                    exact le_trans (Nat.pow_le_pow_right (by omega) htau)
                      (varshamov_rule_5_1 (by omega) (by omega) (by omega) (by omega) hlin)

/-! ### Part 9: Master Theorem for ALL n and ALL digraphs G -/

theorem main_proof (n : ℕ) (G : Digraph (Fin n)) : 2 ^ tau G ≤ A n (girth G) := by
  set g := girth G
  have hg : HasGirthAtLeast G g := hasGirthAtLeast_girth G
  have hg1 : 1 ≤ g := girth_pos G
  by_cases hng : n < g
  · have htau0 : tau G = 0 := tau_eq_zero_of_lt_girth G hg hng
    rw [htau0]
    simpa using one_le_A n g
  · have hgn : g ≤ n := by omega
    by_cases hg1eq : g = 1
    · rw [hg1eq]
      exact le_trans (Nat.pow_le_pow_right (by omega) (tau_le_n G)) (pow_two_le_A_one n)
    · by_cases hg2eq : g = 2
      · rw [hg2eq]
        have htau := tau_le_pred_of_girth_ge_two G (by omega) (hg2eq ▸ hg) (by omega)
        exact le_trans (Nat.pow_le_pow_right (by omega) htau) (pow_two_le_A_two (by omega))
      · by_cases hg3eq : g = 3
        · rw [hg3eq]
          have h3 := girth_three_alpha_bound n G (hg3eq ▸ hg)
          have hvol : hammingVol (n - 1) 1 = n := by
            unfold hammingVol
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.choose_zero_right, Nat.choose_one_right]
            omega
          have hV : hammingVol (n - 1) (3 - 2) < 2 ^ alpha G := by
            change hammingVol (n - 1) 1 < 2 ^ alpha G
            omega
          have hta := tau_add_alpha G
          have hvar := varshamov_bound (n := n) (d := 3) (r := alpha G) (by omega) (by omega) hV
          have hnr : n - alpha G = tau G := by omega
          rwa [hnr] at hvar
        · by_cases hg8 : g ≤ 8
          · exact regime_B G (by omega) hg8 hgn hg
          · by_cases hg25 : g ≤ 25
            · exact regime_C G (by omega) hg25 hgn hg
            · by_cases hbig : cVal 35 * g ≤ 200 * n
              · exact regime_ge_26_large G (by omega) hbig hg
              · have hsmall : 200 * n < cVal 35 * g := by omega
                by_cases hg72 : g ≤ 72
                · exact regime_D_small G (by omega) hg72 hsmall hg
                · exact regime_E_small G (by omega) hsmall hg

end MO293884.Main

theorem OMA.solution : type_of% @OMA.S_mo_293884.main := by
  intro n G
  exact MO293884.Main.main_proof n G
