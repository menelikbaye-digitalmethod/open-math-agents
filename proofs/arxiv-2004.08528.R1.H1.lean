import OMAReductions.R_arxiv_2004_08528_R1

/-!
# Proof of Dirac's 1952 theorem (`arxiv-2004.08528.R1.H1`)

Every finite nonempty graph `G` with minimum degree at least `3` contains a subdivision of `K_4`.

We prove the stronger inductive statement `dirac_edge`: if `G` is a finite graph on `n ≥ 4`
vertices containing an edge `u ~ v` such that every vertex `w ∉ {u, v}` has degree at least `3`,
then `G` contains a `K_4`-subdivision.

* Base case `n = 4`: the two vertices outside `{u, v}` each have degree `3`, so `G = K_4`.
* Disconnected `G`: pass to a connected component avoiding `{u, v}` and apply the induction
  hypothesis.
* Cut-vertex `c`: pick a component `C` of `G - c` avoiding `{u, v}` and apply the induction
  hypothesis to `G[C ∪ {c}]` with an edge from `c` into `C`.
* 2-vertex cut `{x, y}`: pick a component `C` of `G - {x, y}` avoiding `{u, v}` and another
  component `D`; apply the induction hypothesis to `G[C ∪ {x, y}] + xy`, then replace the edge
  `xy` (used by at most one subdivision path) by a path from `x` to `y` through `D`.
* 3-connected `G`: pick `w ∉ {u, v}` and two neighbors `a, b` of `w`. By Whitney's 2-connected
  cycle lemma on `G - w`, `a` and `b` lie on a cycle `C = p₁ ∪ p₂` in `G - w`. Taking a path in
  `G - {a, b}` from `w` to a third vertex of `C` and stopping at its first hit `x ∈ C \ {a, b}`
  produces a `K_4`-subdivision on branch vertices `{w, a, b, x}`.
-/

namespace DiracK4

open SimpleGraph OMA.S_arxiv_2004_08528

private lemma mem_support_append_iff {V : Type} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) {z : V} :
    z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil =>
    simp only [Walk.nil_append, Walk.support_nil, List.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ Walk.start_mem_support q) id⟩
  | cons hadj tl ih =>
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons, ih, or_assoc]

private lemma mem_support_map_induce {V : Type} {G : SimpleGraph V} {S : Set V}
    {a b : S} (p : (G.induce S).Walk a b) {z : V} :
    z ∈ (p.map (Embedding.induce S).toHom).support ↔ ∃ w ∈ p.support, w.1 = z := by
  rw [Walk.support_map, List.mem_map]
  rfl

private lemma isPath_not_mem_tail {V : Type} {G : SimpleGraph V} {u v w : V}
    {h : G.Adj u v} {p : G.Walk v w} (hp : (Walk.cons h p).IsPath) : u ∉ p.support := by
  have hnd := hp.support_nodup
  rw [Walk.support_cons, List.nodup_cons] at hnd
  exact hnd.1

private lemma isPath_tail {V : Type} {G : SimpleGraph V} {u v w : V}
    {h : G.Adj u v} {p : G.Walk v w} (hp : (Walk.cons h p).IsPath) : p.IsPath := by
  have hnd := hp.support_nodup
  rw [Walk.support_cons, List.nodup_cons] at hnd
  exact Walk.IsPath.mk' hnd.2

private lemma append_isPath {V : Type} {G : SimpleGraph V} {a x b : V}
    (p₁ : G.Walk a x) (p₂ : G.Walk x b)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = x) :
    (p₁.append p₂).IsPath := by
  induction p₁ with
  | nil => simpa using hp₂
  | cons hadj tl ih =>
    rename_i u v w
    have htl := isPath_tail hp₁
    have hu_tl := isPath_not_mem_tail hp₁
    have hih := ih p₂ htl hp₂ (fun z hz1 hz2 => hdisj z (by simp [hz1]) hz2)
    have hu_p2 : u ∉ p₂.support := by
      intro hmem
      have hux : u = w := hdisj u (by simp) hmem
      subst hux
      exact hu_tl tl.end_mem_support
    have hu_app : u ∉ (tl.append p₂).support := by
      intro hmem
      rcases (mem_support_append_iff tl p₂).mp hmem with h1 | h2
      · exact hu_tl h1
      · exact hu_p2 h2
    exact Walk.IsPath.cons hih hu_app

private lemma split_path_at {V : Type} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (p₁ : G.Walk a x) (p₂ : G.Walk x b),
      p₁.IsPath ∧ p₂.IsPath ∧
      (∀ z ∈ p₁.support, z ∈ p.support) ∧
      (∀ z ∈ p₂.support, z ∈ p.support) ∧
      (∀ z, z ∈ p₁.support → z ∈ p₂.support → z = x) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨Walk.nil, Walk.nil, Walk.IsPath.nil, Walk.IsPath.nil,
      fun _ h => h, fun _ h => h, fun z hz _ => by simpa using hz⟩
  | cons hadj tl ih =>
    rename_i u v w
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx_tl
    · refine ⟨Walk.nil, Walk.cons hadj tl, Walk.IsPath.nil, hp, ?_, fun _ h => h, ?_⟩
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz; simp
      · intro z hz _
        simpa using hz
    · have hu_tl := isPath_not_mem_tail hp
      obtain ⟨p₁, p₂, hp₁, hp₂, hsub1, hsub2, hdisj⟩ := ih (isPath_tail hp) hx_tl
      have hu_p1 : u ∉ p₁.support := fun h => hu_tl (hsub1 u h)
      have hu_p2 : u ∉ p₂.support := fun h => hu_tl (hsub2 u h)
      refine ⟨Walk.cons hadj p₁, p₂, Walk.IsPath.cons hp₁ hu_p1, hp₂, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (hsub1 z hz)
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons]
        exact Or.inr (hsub2 z hz)
      · intro z hz1 hz2
        simp only [Walk.support_cons, List.mem_cons] at hz1
        rcases hz1 with rfl | hz1
        · exact absurd hz2 hu_p2
        · exact hdisj z hz1 hz2

private lemma first_hit {V : Type} {G : SimpleGraph V} (S : Set V)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hb : b ∈ S) :
    ∃ (x : V) (q : G.Walk a x), x ∈ S ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ∈ S → z = x) := by
  induction p with
  | nil =>
    exact ⟨_, Walk.nil, hb, Walk.IsPath.nil, fun _ h => h, fun z hz _ => by simpa using hz⟩
  | cons hadj tl ih =>
    rename_i u v w
    by_cases hu : u ∈ S
    · exact ⟨u, Walk.nil, hu, Walk.IsPath.nil,
        fun z hz => by
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz; simp,
        fun z hz _ => by simpa using hz⟩
    · obtain ⟨x, q, hx, hq, hsub, hfirst⟩ := ih (isPath_tail hp) hb
      have hu_q : u ∉ q.support := fun h => isPath_not_mem_tail hp (hsub u h)
      refine ⟨x, Walk.cons hadj q, hx, Walk.IsPath.cons hq hu_q, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (hsub z hz)
      · intro z hz hzS
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact absurd hzS hu
        · exact hfirst z hz hzS

private lemma exists_cross_edge {V : Type} {G : SimpleGraph V} (S : Set V)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact absurd ha hb
  | cons hadj tl ih =>
    rename_i u v w
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma lift_subdivision_induce {V : Type} {G : SimpleGraph V} (S : Set V)
    {d : ℕ} {H : SimpleGraph (Fin (d + 1))}
    (hsub : ContainsSubdivision (G.induce S) H) :
    ContainsSubdivision G H := by
  obtain ⟨branch, path, hpath, hbranch, hdisj⟩ := hsub
  let emb : (G.induce S) ↪g G := Embedding.induce S
  let br : Fin (d + 1) ↪ V := branch.trans (Function.Embedding.subtype _)
  refine ⟨br, fun a b hlt hadj => (path a b hlt hadj).map emb.toHom, ?_, ?_, ?_⟩
  · intro a b hlt hadj
    exact (hpath a b hlt hadj).map emb.injective
  · intro a b hlt hadj i hi
    obtain ⟨w, hw, hweq⟩ := (mem_support_map_induce (path a b hlt hadj)).mp hi
    have hbi : branch i = w := Subtype.ext hweq.symm
    exact hbranch a b hlt hadj i (hbi ▸ hw)
  · intro a b c e hab hce hadj hcedge hne v hv hva hvb hv2
    obtain ⟨w1, hw1, hweq1⟩ := (mem_support_map_induce (path a b hab hadj)).mp hv
    obtain ⟨w2, hw2, hweq2⟩ := (mem_support_map_induce (path c e hce hcedge)).mp hv2
    have hw_eq : w1 = w2 := Subtype.ext (hweq1.trans hweq2.symm)
    subst hw_eq
    have hwa : w1 ≠ branch a := fun h => hva (hweq1.symm.trans (congrArg Subtype.val h))
    have hwb : w1 ≠ branch b := fun h => hvb (hweq1.symm.trans (congrArg Subtype.val h))
    exact hdisj a b c e hab hce hadj hcedge hne w1 hw1 hwa hwb hw2

private lemma lift_walk_no_edge {V : Type} {G : SimpleGraph V} {S : Set V}
    {x y : S} {a b : S}
    (p : ((G.induce S) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b)
    (hp : p.IsPath) (hno : s(x, y) ∉ p.edges) :
    ∃ q : G.Walk a.1 b.1, q.IsPath ∧ q.support = p.support.map Subtype.val := by
  induction p with
  | nil =>
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl⟩
  | cons hadj tl ih =>
    rename_i u v w
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hno
    have hadjG : G.Adj u.1 v.1 := by
      rcases hadj with h1 | h2
      · exact h1
      · exfalso
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h2
        exact hno.1 h2.1.symm
    obtain ⟨q, hq, hsupp⟩ := ih (isPath_tail hp) hno.2
    have hu_q : u.1 ∉ q.support := by
      rw [hsupp, List.mem_map]
      rintro ⟨z, hz, hzeq⟩
      exact isPath_not_mem_tail hp (Subtype.ext hzeq ▸ hz)
    exact ⟨Walk.cons hadjG q, Walk.IsPath.cons hq hu_q, by simp [hsupp]⟩

private lemma lift_path_replace_edge {V : Type} {G : SimpleGraph V} {S : Set V}
    {x y : S}
    (Pxy : G.Walk x.1 y.1) (hPxy : Pxy.IsPath)
    (hPxy_S : ∀ z ∈ Pxy.support, z ∈ S → z = x.1 ∨ z = y.1)
    {a b : S}
    (p : ((G.induce S) ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Walk a b)
    (hp : p.IsPath) :
    ∃ q : G.Walk a.1 b.1, q.IsPath ∧
      (∀ z ∈ q.support, z ∈ S → ∃ w ∈ p.support, w.1 = z) ∧
      (∀ z ∈ q.support, z ∉ S → z ∈ Pxy.support ∧ s(x, y) ∈ p.edges) := by
  induction p with
  | nil =>
    rename_i u
    refine ⟨Walk.nil, Walk.IsPath.nil, ?_, ?_⟩
    · intro z hz _
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact ⟨u, Walk.start_mem_support _, hz.symm⟩
    · intro z hz hzS
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact absurd (hz ▸ u.2) hzS
  | cons hadj tl ih =>
    rename_i u v w
    by_cases hG : G.Adj u.1 v.1
    · obtain ⟨q, hq, hS_mem, hout⟩ := ih (isPath_tail hp)
      have hu_q : u.1 ∉ q.support := by
        intro hmem
        obtain ⟨z, hz, hzeq⟩ := hS_mem u.1 hmem u.2
        exact isPath_not_mem_tail hp (Subtype.ext hzeq ▸ hz)
      refine ⟨Walk.cons hG q, Walk.IsPath.cons hq hu_q, ?_, ?_⟩
      · intro z hz hzS
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨u, by simp, rfl⟩
        · obtain ⟨z', hz', heq⟩ := hS_mem z hz hzS
          exact ⟨z', by simp [hz'], heq⟩
      · intro z hz hzS
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact absurd u.2 hzS
        · obtain ⟨h1, h2⟩ := hout z hz hzS
          exact ⟨h1, by simp [h2]⟩
    · have heq_e : s(u, v) = s(x, y) := by
        rcases hadj with h1 | h2
        · exact absurd h1 hG
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h2
          exact h2.1
      have hno_tl : s(x, y) ∉ tl.edges := by
        intro hmem
        have hmem' : s(u, v) ∈ tl.edges := heq_e.symm ▸ hmem
        exact isPath_not_mem_tail hp (Walk.fst_mem_support_of_mem_edges tl hmem')
      obtain ⟨q_tl, hq_tl, hsupp_tl⟩ := lift_walk_no_edge tl (isPath_tail hp) hno_tl
      have huv_cases : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := Sym2.eq_iff.mp heq_e
      rcases huv_cases with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · subst u; subst v
        have hdisj : ∀ z, z ∈ Pxy.support → z ∈ q_tl.support → z = y.1 := by
          intro z hz1 hz2
          rw [hsupp_tl, List.mem_map] at hz2
          obtain ⟨z', hz', rfl⟩ := hz2
          rcases hPxy_S z'.1 hz1 z'.2 with hx' | hy'
          · exact absurd (Subtype.ext hx' ▸ hz') (isPath_not_mem_tail hp)
          · exact hy'
        refine ⟨Pxy.append q_tl, append_isPath Pxy q_tl hPxy hq_tl hdisj, ?_, ?_⟩
        · intro z hz hzS
          rcases (mem_support_append_iff Pxy q_tl).mp hz with h1 | h2
          · rcases hPxy_S z h1 hzS with rfl | rfl
            · exact ⟨x, by simp, rfl⟩
            · exact ⟨y, by simp, rfl⟩
          · rw [hsupp_tl, List.mem_map] at h2
            obtain ⟨z', hz', rfl⟩ := h2
            exact ⟨z', by simp [hz'], rfl⟩
        · intro z hz hzS
          rcases (mem_support_append_iff Pxy q_tl).mp hz with h1 | h2
          · exact ⟨h1, by simp⟩
          · rw [hsupp_tl, List.mem_map] at h2
            obtain ⟨z', _, rfl⟩ := h2
            exact absurd z'.2 hzS
      · subst u; subst v
        have hdisj : ∀ z, z ∈ Pxy.reverse.support → z ∈ q_tl.support → z = x.1 := by
          intro z hz1 hz2
          rw [Walk.support_reverse, List.mem_reverse] at hz1
          rw [hsupp_tl, List.mem_map] at hz2
          obtain ⟨z', hz', rfl⟩ := hz2
          rcases hPxy_S z'.1 hz1 z'.2 with hx' | hy'
          · exact hx'
          · exact absurd (Subtype.ext hy' ▸ hz') (isPath_not_mem_tail hp)
        refine ⟨Pxy.reverse.append q_tl, append_isPath Pxy.reverse q_tl hPxy.reverse hq_tl hdisj,
          ?_, ?_⟩
        · intro z hz hzS
          rcases (mem_support_append_iff Pxy.reverse q_tl).mp hz with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1
            rcases hPxy_S z h1 hzS with rfl | rfl
            · exact ⟨x, by simp, rfl⟩
            · exact ⟨y, by simp, rfl⟩
          · rw [hsupp_tl, List.mem_map] at h2
            obtain ⟨z', hz', rfl⟩ := h2
            exact ⟨z', by simp [hz'], rfl⟩
        · intro z hz hzS
          rcases (mem_support_append_iff Pxy.reverse q_tl).mp hz with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse] at h1
            exact ⟨h1, by simp [Sym2.eq_swap]⟩
          · rw [hsupp_tl, List.mem_map] at h2
            obtain ⟨z', _, rfl⟩ := h2
            exact absurd z'.2 hzS

private lemma lift_subdivision_add_edge {V : Type} {G : SimpleGraph V} (S : Set V)
    {x y : S} (hxy : x ≠ y)
    (Pxy : G.Walk x.1 y.1) (hPxy : Pxy.IsPath)
    (hPxy_S : ∀ z ∈ Pxy.support, z ∈ S → z = x.1 ∨ z = y.1)
    (hsub : ContainsSubdivision ((G.induce S) ⊔ SimpleGraph.fromEdgeSet {s(x, y)})
      (⊤ : SimpleGraph (Fin 4))) :
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 4)) := by
  classical
  obtain ⟨branch, path, hpath, hbranch, hdisj⟩ := hsub
  have hex : ∀ a b : Fin 4, (hab : a < b) → (hadj : (⊤ : SimpleGraph (Fin 4)).Adj a b) →
      ∃ q : G.Walk (branch a).1 (branch b).1, q.IsPath ∧
        (∀ z ∈ q.support, z ∈ S → ∃ w ∈ (path a b hab hadj).support, w.1 = z) ∧
        (∀ z ∈ q.support, z ∉ S → z ∈ Pxy.support ∧ s(x, y) ∈ (path a b hab hadj).edges) :=
    fun a b hab hadj =>
      lift_path_replace_edge Pxy hPxy hPxy_S (path a b hab hadj) (hpath a b hab hadj)
  let br : Fin 4 ↪ V := branch.trans (Function.Embedding.subtype _)
  let qpath : ∀ a b : Fin 4, a < b → (⊤ : SimpleGraph (Fin 4)).Adj a b →
      G.Walk (br a) (br b) :=
    fun a b hab hadj => Classical.choose (hex a b hab hadj)
  have hqspec : ∀ a b hab hadj,
      (qpath a b hab hadj).IsPath ∧
      (∀ z ∈ (qpath a b hab hadj).support, z ∈ S → ∃ w ∈ (path a b hab hadj).support, w.1 = z) ∧
      (∀ z ∈ (qpath a b hab hadj).support, z ∉ S →
        z ∈ Pxy.support ∧ s(x, y) ∈ (path a b hab hadj).edges) :=
    fun a b hab hadj => Classical.choose_spec (hex a b hab hadj)
  have hedge_uniq : ∀ a b c e hab hce hadj hcedge,
      s(x, y) ∈ (path a b hab hadj).edges → s(x, y) ∈ (path c e hce hcedge).edges →
      a = c ∧ b = e := by
    intro a b c e hab hce hadj hcedge h1 h2
    by_contra hne
    have hne' : a ≠ c ∨ b ≠ e := by tauto
    have hx1 : x ∈ (path a b hab hadj).support := Walk.fst_mem_support_of_mem_edges _ h1
    have hy1 : y ∈ (path a b hab hadj).support := Walk.snd_mem_support_of_mem_edges _ h1
    have hx2 : x ∈ (path c e hce hcedge).support := Walk.fst_mem_support_of_mem_edges _ h2
    have hy2 : y ∈ (path c e hce hcedge).support := Walk.snd_mem_support_of_mem_edges _ h2
    by_cases hxa : x = branch a ∨ x = branch b
    · by_cases hya : y = branch a ∨ y = branch b
      · rcases hxa with rfl | rfl <;> rcases hya with hyeq | hyeq
        · exact hxy hyeq.symm
        · subst hyeq
          have ha2 := hbranch c e hce hcedge a hx2
          have hb2 := hbranch c e hce hcedge b hy2
          rcases ha2 with rfl | rfl <;> rcases hb2 with h1' | h1' <;> omega
        · subst hyeq
          have hb2 := hbranch c e hce hcedge b hx2
          have ha2 := hbranch c e hce hcedge a hy2
          rcases ha2 with rfl | rfl <;> rcases hb2 with h1' | h1' <;> omega
        · exact hxy hyeq.symm
      · push Not at hya
        exact hdisj a b c e hab hce hadj hcedge hne' y hy1 hya.1 hya.2 hy2
    · push Not at hxa
      exact hdisj a b c e hab hce hadj hcedge hne' x hx1 hxa.1 hxa.2 hx2
  refine ⟨br, qpath, ?_, ?_, ?_⟩
  · intro a b hab hadj
    exact (hqspec a b hab hadj).1
  · intro a b hab hadj i hi
    obtain ⟨w, hw, hweq⟩ := (hqspec a b hab hadj).2.1 (br i) hi (branch i).2
    have hbi : branch i = w := Subtype.ext hweq.symm
    exact hbranch a b hab hadj i (hbi ▸ hw)
  · intro a b c e hab hce hadj hcedge hne v hv hva hvb hv2
    by_cases hvS : v ∈ S
    · obtain ⟨w1, hw1, hweq1⟩ := (hqspec a b hab hadj).2.1 v hv hvS
      obtain ⟨w2, hw2, hweq2⟩ := (hqspec c e hce hcedge).2.1 v hv2 hvS
      have hweq : w1 = w2 := Subtype.ext (hweq1.trans hweq2.symm)
      subst hweq
      have hwa : w1 ≠ branch a := fun h => hva (hweq1.symm.trans (congrArg Subtype.val h))
      have hwb : w1 ≠ branch b := fun h => hvb (hweq1.symm.trans (congrArg Subtype.val h))
      exact hdisj a b c e hab hce hadj hcedge hne w1 hw1 hwa hwb hw2
    · have he1 := ((hqspec a b hab hadj).2.2 v hv hvS).2
      have he2 := ((hqspec c e hce hcedge).2.2 v hv2 hvS).2
      have hpair := hedge_uniq a b c e hab hce hadj hcedge he1 he2
      rcases hne with h | h
      · exact h hpair.1
      · exact h hpair.2

private lemma reachable_deleteEdge_of_twoConnected {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : 3 ≤ Fintype.card W)
    (h2conn : ∀ c : W, (H.induce {w : W | w ≠ c}).Connected)
    {a b : W} (hab : H.Adj a b) :
    (H.deleteEdges {s(a, b)}).Reachable a b := by
  classical
  by_contra hnot
  let H' := H.deleteEdges {s(a, b)}
  let A : Set W := {w : W | H'.Reachable a w}
  have haA : a ∈ A := Reachable.refl a
  have hbA : b ∉ A := hnot
  have hno_cross : ∀ x ∈ A, ∀ y ∉ A, H.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x hx y hy hxy
    by_contra hne
    have hse : s(x, y) ∉ ({s(a, b)} : Set (Sym2 W)) := by
      rw [Set.mem_singleton_iff]
      exact fun h => hne (Sym2.eq_iff.mp h)
    have hxy' : H'.Adj x y := ⟨hxy, fun h => hse h.1⟩
    exact hy (hx.trans hxy'.reachable)
  have hne_ab : a ≠ b := hab.ne
  obtain ⟨z, hza, hzb⟩ : ∃ z : W, z ≠ a ∧ z ≠ b := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {a, b} := by
      intro w _
      by_cases h : w = a
      · simp [h]
      · simp [hall w h]
    have hle := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset W).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hle
    omega
  by_cases hzA : z ∈ A
  · obtain ⟨p⟩ := h2conn a ⟨z, hza⟩ ⟨b, hne_ab.symm⟩
    have hwalk : ∀ {u v : {w : W // w ≠ a}} (q : (H.induce {w : W | w ≠ a}).Walk u v),
        u.1 ∈ A → v.1 ∈ A := by
      intro u v q
      induction q with
      | nil => exact id
      | cons hadj tl ih =>
        rename_i u1 u2 u3
        intro hu1
        apply ih
        by_contra hu2
        rcases hno_cross u1.1 hu1 u2.1 hu2 hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact u1.2 h1
        · exact u2.2 h2
    exact hbA (hwalk p hzA)
  · obtain ⟨p⟩ := h2conn b ⟨a, hne_ab⟩ ⟨z, hzb⟩
    have hwalk : ∀ {u v : {w : W // w ≠ b}} (q : (H.induce {w : W | w ≠ b}).Walk u v),
        u.1 ∈ A → v.1 ∈ A := by
      intro u v q
      induction q with
      | nil => exact id
      | cons hadj tl ih =>
        rename_i u1 u2 u3
        intro hu1
        apply ih
        by_contra hu2
        rcases hno_cross u1.1 hu1 u2.1 hu2 hadj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact u2.2 h2
        · exact u1.2 h1
    exact hzA (hwalk p haA)

private lemma twoConnected_two_paths_aux {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : 3 ≤ Fintype.card W)
    (h2conn : ∀ c : W, (H.induce {w : W | w ≠ c}).Connected) :
    ∀ (k : ℕ) (a b : W), a ≠ b →
      (∃ w : H.Walk a b, w.length ≤ k) →
      ∃ (p₁ p₂ : H.Walk a b), p₁.IsPath ∧ p₂.IsPath ∧
        (∀ z, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b) ∧
        (∃ z, (z ∈ p₁.support ∨ z ∈ p₂.support) ∧ z ≠ a ∧ z ≠ b) := by
  classical
  intro k
  induction k with
  | zero =>
    intro a b hne ⟨w, hw⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hw
  | succ k ih =>
    intro a b hne ⟨w, hw⟩
    by_cases hadj : H.Adj a b
    · obtain ⟨q0⟩ := reachable_deleteEdge_of_twoConnected H hcard h2conn hadj
      let q1 := q0.toPath
      let q : H.Walk a b := q1.1.map (Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hq_path : q.IsPath := q1.2.map (fun _ _ h => h)
      have hq_len : 2 ≤ q.length := by
        have hlen_eq : q.length = q1.1.length := Walk.length_map _ _
        rw [hlen_eq]
        cases hq1 : q1.1 with
        | nil => exact absurd rfl hne
        | cons he tl =>
          rename_i v
          cases tl with
          | nil => exfalso; exact he.2 ⟨Set.mem_singleton _, hne⟩
          | cons _ _ => simp
      have hmid : ∃ z ∈ q.support, z ≠ a ∧ z ≠ b := by
        cases hq_eq : q with
        | nil => exact absurd rfl hne
        | cons he1 tl =>
          rename_i v
          cases htl : tl with
          | nil => simp [hq_eq, htl] at hq_len
          | cons he2 tl2 =>
            refine ⟨v, by simp, he1.ne.symm, ?_⟩
            intro hvb
            subst hvb
            have hnd := hq_path.support_nodup
            rw [hq_eq, htl] at hnd
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 tl2.end_mem_support
      let p₁ : H.Walk a b := Walk.cons hadj Walk.nil
      have hp₁ : p₁.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
        simp only [Walk.support_nil, List.mem_singleton]
        exact hne)
      obtain ⟨z, hz, hza, hzb⟩ := hmid
      refine ⟨p₁, q, hp₁, hq_path, ?_, ⟨z, Or.inr hz, hza, hzb⟩⟩
      intro x hx _
      simp only [p₁, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      exact hx
    · cases hwr : w.reverse with
      | nil => exact absurd rfl hne
      | cons hbc tl_rev =>
        rename_i c
        have hlen_tl : tl_rev.reverse.length ≤ k := by
          have h1 : w.reverse.length = w.length := Walk.length_reverse w
          rw [hwr, Walk.length_cons] at h1
          rw [Walk.length_reverse]
          omega
        have hcb : H.Adj c b := hbc.symm
        have hac : a ≠ c := by
          intro h; subst h; exact hadj hcb
        have hcb_ne : c ≠ b := hcb.ne
        obtain ⟨p₁, p₂, hp₁, hp₂, hdisj, _⟩ := ih a c hac ⟨tl_rev.reverse, hlen_tl⟩
        have h_on_path : ∀ (r₁ r₂ : H.Walk a c), r₁.IsPath → r₂.IsPath →
            (∀ z, z ∈ r₁.support → z ∈ r₂.support → z = a ∨ z = c) →
            b ∈ r₁.support →
            ∃ (q₁ q₂ : H.Walk a b), q₁.IsPath ∧ q₂.IsPath ∧
              (∀ z, z ∈ q₁.support → z ∈ q₂.support → z = a ∨ z = b) ∧
              (∃ z, (z ∈ q₁.support ∨ z ∈ q₂.support) ∧ z ≠ a ∧ z ≠ b) := by
          intro r₁ r₂ hr₁ hr₂ hdr hbr1
          obtain ⟨r₁_ab, r₁_bc, hr1ab, _, hsub1, _, hdisj_bc⟩ := split_path_at r₁ hr₁ hbr1
          have hc_not_r1ab : c ∉ r₁_ab.support := fun h =>
            hcb_ne (hdisj_bc c h r₁_bc.end_mem_support)
          have hb_not_r2 : b ∉ r₂.support := by
            intro hmem
            rcases hdr b hbr1 hmem with rfl | rfl
            · exact hne rfl
            · exact hcb_ne rfl
          let q₂ : H.Walk a b := r₂.append (Walk.cons hcb Walk.nil)
          have hq₂ : q₂.IsPath :=
            append_isPath r₂ (Walk.cons hcb Walk.nil) hr₂
              (Walk.IsPath.cons Walk.IsPath.nil (by
                simp only [Walk.support_nil, List.mem_singleton]
                exact hcb_ne))
              (fun z hz1 hz2 => by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz2
                rcases hz2 with rfl | rfl
                · rfl
                · exact absurd hz1 hb_not_r2)
          refine ⟨r₁_ab, q₂, hr1ab, hq₂, ?_,
            ⟨c, Or.inr ((mem_support_append_iff r₂ _).mpr (Or.inl r₂.end_mem_support)),
              hac.symm, hcb_ne⟩⟩
          intro z hz1 hz2
          rcases (mem_support_append_iff r₂ _).mp hz2 with h2 | h2
          · rcases hdr z (hsub1 z hz1) h2 with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hz1 hc_not_r1ab
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact absurd hz1 hc_not_r1ab
            · exact Or.inr rfl
        by_cases hb1 : b ∈ p₁.support
        · exact h_on_path p₁ p₂ hp₁ hp₂ hdisj hb1
        · by_cases hb2 : b ∈ p₂.support
          · exact h_on_path p₂ p₁ hp₂ hp₁ (fun z h1 h2 => hdisj z h2 h1) hb2
          · obtain ⟨q_ind0⟩ := h2conn c ⟨b, hcb_ne.symm⟩ ⟨a, hac⟩
            let q_ind := q_ind0.toPath
            let emb : (H.induce {w : W | w ≠ c}) ↪g H := Embedding.induce _
            let q : H.Walk b a := q_ind.1.map emb.toHom
            have hq_path : q.IsPath := q_ind.2.map emb.injective
            have hc_notin_q : c ∉ q.support := by
              intro hmem
              obtain ⟨z, _, hzc⟩ := (mem_support_map_induce q_ind.1).mp hmem
              exact z.2 hzc
            let U : Set W := {z | z ∈ p₁.support ∨ z ∈ p₂.support}
            obtain ⟨y, q_by, hyU, hq_by, hq_sub, hfirst⟩ :=
              first_hit U q hq_path (Or.inl p₁.start_mem_support)
            have hc_notin_qby : c ∉ q_by.support := fun h => hc_notin_q (hq_sub c h)
            have hyc : y ≠ c := fun h => hc_notin_qby (h ▸ q_by.end_mem_support)
            have h_hit : ∀ (r₁ r₂ : H.Walk a c), r₁.IsPath → r₂.IsPath →
                (∀ z, z ∈ r₁.support → z ∈ r₂.support → z = a ∨ z = c) →
                b ∉ r₁.support → b ∉ r₂.support →
                y ∈ r₁.support →
                (∀ z ∈ q_by.support, z ∈ r₁.support ∨ z ∈ r₂.support → z = y) →
                ∃ (s₁ s₂ : H.Walk a b), s₁.IsPath ∧ s₂.IsPath ∧
                  (∀ z, z ∈ s₁.support → z ∈ s₂.support → z = a ∨ z = b) ∧
                  (∃ z, (z ∈ s₁.support ∨ z ∈ s₂.support) ∧ z ≠ a ∧ z ≠ b) := by
              intro r₁ r₂ hr₁ hr₂ hdr hbn1 hbn2 hy1 hfirst'
              obtain ⟨r₁_ay, r₁_yc, hr1ay, _, hsub1, _, hdisj_yc⟩ := split_path_at r₁ hr₁ hy1
              have hc_not_r1ay : c ∉ r₁_ay.support := fun h =>
                hyc.symm (hdisj_yc c h r₁_yc.end_mem_support)
              let s₁ : H.Walk a b := r₁_ay.append q_by.reverse
              have hs₁ : s₁.IsPath :=
                append_isPath r₁_ay q_by.reverse hr1ay hq_by.reverse (fun z hz1 hz2 => by
                  rw [Walk.support_reverse, List.mem_reverse] at hz2
                  exact hfirst' z hz2 (Or.inl (hsub1 z hz1)))
              let s₂ : H.Walk a b := r₂.append (Walk.cons hcb Walk.nil)
              have hs₂ : s₂.IsPath :=
                append_isPath r₂ (Walk.cons hcb Walk.nil) hr₂
                  (Walk.IsPath.cons Walk.IsPath.nil (by
                    simp only [Walk.support_nil, List.mem_singleton]
                    exact hcb_ne))
                  (fun z hz1 hz2 => by
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hz2
                    rcases hz2 with rfl | rfl
                    · rfl
                    · exact absurd hz1 hbn2)
              refine ⟨s₁, s₂, hs₁, hs₂, ?_,
                ⟨c, Or.inr ((mem_support_append_iff r₂ _).mpr (Or.inl r₂.end_mem_support)),
                  hac.symm, hcb_ne⟩⟩
              intro z hz1 hz2
              rcases (mem_support_append_iff r₁_ay q_by.reverse).mp hz1 with h1a | h1b <;>
                rcases (mem_support_append_iff r₂ _).mp hz2 with h2a | h2b
              · rcases hdr z (hsub1 z h1a) h2a with rfl | rfl
                · exact Or.inl rfl
                · exact absurd h1a hc_not_r1ay
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at h2b
                rcases h2b with rfl | hzb
                · exact absurd h1a hc_not_r1ay
                · exact absurd (hsub1 z h1a) (hzb ▸ hbn1)
              · rw [Walk.support_reverse, List.mem_reverse] at h1b
                have hzy : z = y := hfirst' z h1b (Or.inr h2a)
                subst hzy
                rcases hdr z hy1 h2a with rfl | rfl
                · exact Or.inl rfl
                · exact absurd rfl hyc
              · rw [Walk.support_reverse, List.mem_reverse] at h1b
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at h2b
                rcases h2b with rfl | rfl
                · exact absurd h1b hc_notin_qby
                · exact Or.inr rfl
            rcases hyU with hy1 | hy2
            · exact h_hit p₁ p₂ hp₁ hp₂ hdisj hb1 hb2 hy1 hfirst
            · exact h_hit p₂ p₁ hp₂ hp₁ (fun z h1 h2 => hdisj z h2 h1) hb2 hb1 hy2
                (fun z hz h => hfirst z hz h.symm)

private def k4Vert {V : Type} (w a b x : V) : Fin 4 → V
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => x

private def k4Walk {V : Type} {G : SimpleGraph V} {w a b x : V}
    (e01 : G.Walk w a) (e02 : G.Walk w b) (e03 : G.Walk w x)
    (e12 : G.Walk a b) (e13 : G.Walk a x) (e23 : G.Walk b x) :
    ∀ i j : Fin 4, i < j → G.Walk (k4Vert w a b x i) (k4Vert w a b x j)
  | ⟨0, _⟩, ⟨1, _⟩, _ => e01
  | ⟨0, _⟩, ⟨2, _⟩, _ => e02
  | ⟨0, _⟩, ⟨3, _⟩, _ => e03
  | ⟨1, _⟩, ⟨2, _⟩, _ => e12
  | ⟨1, _⟩, ⟨3, _⟩, _ => e13
  | ⟨2, _⟩, ⟨3, _⟩, _ => e23
  | ⟨0, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨1, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨2, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨2, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨3, _⟩, h => absurd h (by simp)

private lemma fin4_lt_cases {P : ∀ i j : Fin 4, i < j → Prop}
    (h01 : P 0 1 (by decide)) (h02 : P 0 2 (by decide)) (h03 : P 0 3 (by decide))
    (h12 : P 1 2 (by decide)) (h13 : P 1 3 (by decide)) (h23 : P 2 3 (by decide)) :
    ∀ (i j : Fin 4) (h : i < j), P i j h
  | ⟨0, _⟩, ⟨1, _⟩, _ => h01
  | ⟨0, _⟩, ⟨2, _⟩, _ => h02
  | ⟨0, _⟩, ⟨3, _⟩, _ => h03
  | ⟨1, _⟩, ⟨2, _⟩, _ => h12
  | ⟨1, _⟩, ⟨3, _⟩, _ => h13
  | ⟨2, _⟩, ⟨3, _⟩, _ => h23
  | ⟨0, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨1, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨2, _⟩, ⟨2, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨0, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨1, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨2, _⟩, h => absurd h (by simp)
  | ⟨3, _⟩, ⟨3, _⟩, h => absurd h (by simp)

private lemma k4_from_cycle_and_spoke {V : Type} {G : SimpleGraph V}
    {w a b x : V}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hab_ne : a ≠ b)
    (p₁ p₂ : G.Walk a b) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj12 : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b)
    (hw1 : w ∉ p₁.support) (hw2 : w ∉ p₂.support)
    (hx1 : x ∈ p₁.support) (hxa : x ≠ a) (hxb : x ≠ b)
    (q_wx : G.Walk w x) (hq_wx : q_wx.IsPath)
    (hq_hit : ∀ z ∈ q_wx.support, z ∈ p₁.support ∨ z ∈ p₂.support → z = x) :
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 4)) := by
  have hwx : w ≠ x := fun h => hw1 (h ▸ hx1)
  have hwa_ne : w ≠ a := hwa.ne
  have hwb_ne : w ≠ b := hwb.ne
  have hx2 : x ∉ p₂.support := by
    intro hmem
    rcases hdisj12 x hx1 hmem with rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
  have ha_notin_q : a ∉ q_wx.support := fun h => hxa.symm (hq_hit a h (Or.inl p₁.start_mem_support))
  have hb_notin_q : b ∉ q_wx.support := fun h => hxb.symm (hq_hit b h (Or.inl p₁.end_mem_support))
  obtain ⟨p1_ax, p1_xb, hp1ax, hp1xb, hsub_ax, hsub_xb, hdisj_x⟩ := split_path_at p₁ hp₁ hx1
  have hb_notin_ax : b ∉ p1_ax.support := fun h => hxb.symm (hdisj_x b h p1_xb.end_mem_support)
  have ha_notin_xb : a ∉ p1_xb.support := fun h => hxa.symm (hdisj_x a p1_ax.start_mem_support h)
  have hw_notin_ax : w ∉ p1_ax.support := fun h => hw1 (hsub_ax w h)
  have hw_notin_xb : w ∉ p1_xb.support := fun h => hw1 (hsub_xb w h)
  let branch : Fin 4 ↪ V :=
    ⟨k4Vert w a b x, by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hwa_ne
      · exact absurd hij hwb_ne
      · exact absurd hij hwx
      · exact absurd hij hwa_ne.symm
      · rfl
      · exact absurd hij hab_ne
      · exact absurd hij hxa.symm
      · exact absurd hij hwb_ne.symm
      · exact absurd hij hab_ne.symm
      · rfl
      · exact absurd hij hxb.symm
      · exact absurd hij hwx.symm
      · exact absurd hij hxa
      · exact absurd hij hxb
      · rfl⟩
  let e01 : G.Walk w a := Walk.cons hwa Walk.nil
  let e02 : G.Walk w b := Walk.cons hwb Walk.nil
  let e23 : G.Walk b x := p1_xb.reverse
  have he01_p : e01.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
    simp only [Walk.support_nil, List.mem_singleton]; exact hwa_ne)
  have he02_p : e02.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
    simp only [Walk.support_nil, List.mem_singleton]; exact hwb_ne)
  have he23_p : e23.IsPath := hp1xb.reverse
  refine ⟨branch, fun i j hlt _ => k4Walk e01 e02 q_wx p₂ p1_ax e23 i j hlt, ?_, ?_, ?_⟩
  · refine fin4_lt_cases (fun _ => he01_p) (fun _ => he02_p) (fun _ => hq_wx)
      (fun _ => hp₂) (fun _ => hp1ax) (fun _ => he23_p)
  · refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ k hk
      change branch k ∈ e01.support at hk
      simp only [e01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hk
      rcases hk with h | h
      · exact Or.inl (branch.injective h)
      · exact Or.inr (branch.injective h)
    · intro _ k hk
      change branch k ∈ e02.support at hk
      simp only [e02, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hk
      rcases hk with h | h
      · exact Or.inl (branch.injective h)
      · exact Or.inr (branch.injective h)
    · intro _ k hk
      change k4Vert w a b x k ∈ q_wx.support at hk
      fin_cases k
      · exact Or.inl rfl
      · exact absurd hk ha_notin_q
      · exact absurd hk hb_notin_q
      · exact Or.inr rfl
    · intro _ k hk
      change k4Vert w a b x k ∈ p₂.support at hk
      fin_cases k
      · exact absurd hk hw2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hk hx2
    · intro _ k hk
      change k4Vert w a b x k ∈ p1_ax.support at hk
      fin_cases k
      · exact absurd hk hw_notin_ax
      · exact Or.inl rfl
      · exact absurd hk hb_notin_ax
      · exact Or.inr rfl
    · intro _ k hk
      change k4Vert w a b x k ∈ e23.support at hk
      rw [Walk.support_reverse, List.mem_reverse] at hk
      fin_cases k
      · exact absurd hk hw_notin_xb
      · exact absurd hk ha_notin_xb
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro i j c e hij hce hadj hcedge
    dsimp only
    clear hadj hcedge
    revert hce; revert c e; revert hij; revert i j
    refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
    · intro c e _ _ v hv hvi hvj
      change v ∈ e01.support at hv
      simp only [e01, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    · intro c e _ _ v hv hvi hvj
      change v ∈ e02.support at hv
      simp only [e02, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> contradiction
    · refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro hne v hv hvi hvj
      all_goals
        change v ∈ q_wx.support at hv
        have hvw : v ≠ w := hvi
        have hvx : v ≠ x := hvj
        have hv_not1 : v ∉ p₁.support := fun h => hvx (hq_hit v hv (Or.inl h))
        have hv_not2 : v ∉ p₂.support := fun h => hvx (hq_hit v hv (Or.inr h))
        have hva' : v ≠ a := fun h => ha_notin_q (h ▸ hv)
        have hvb' : v ≠ b := fun h => hb_notin_q (h ▸ hv)
      · change v ∉ e01.support; simp [e01, hvw, hva']
      · change v ∉ e02.support; simp [e02, hvw, hvb']
      · exfalso; simp at hne
      · exact hv_not2
      · exact fun h => hv_not1 (hsub_ax v h)
      · change v ∉ e23.support
        rw [Walk.support_reverse, List.mem_reverse]
        exact fun h => hv_not1 (hsub_xb v h)
    · refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro hne v hv hvi hvj
      all_goals
        change v ∈ p₂.support at hv
        have hva' : v ≠ a := hvi
        have hvb' : v ≠ b := hvj
        have hvw : v ≠ w := fun h => hw2 (h ▸ hv)
        have hvx : v ≠ x := fun h => hx2 (h ▸ hv)
        have hv_not1 : v ∉ p₁.support := fun h => by
          rcases hdisj12 v h hv with rfl | rfl
          · exact hva' rfl
          · exact hvb' rfl
        have hv_notq : v ∉ q_wx.support := fun h => hvx (hq_hit v h (Or.inr hv))
      · change v ∉ e01.support; simp [e01, hvw, hva']
      · change v ∉ e02.support; simp [e02, hvw, hvb']
      · exact hv_notq
      · exfalso; simp at hne
      · exact fun h => hv_not1 (hsub_ax v h)
      · change v ∉ e23.support
        rw [Walk.support_reverse, List.mem_reverse]
        exact fun h => hv_not1 (hsub_xb v h)
    · refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro hne v hv hvi hvj
      all_goals
        change v ∈ p1_ax.support at hv
        have hva' : v ≠ a := hvi
        have hvx : v ≠ x := hvj
        have hv1 : v ∈ p₁.support := hsub_ax v hv
        have hvw : v ≠ w := fun h => hw1 (h ▸ hv1)
        have hvb' : v ≠ b := fun h => hb_notin_ax (h ▸ hv)
        have hv_not2 : v ∉ p₂.support := fun h => by
          rcases hdisj12 v hv1 h with rfl | rfl
          · exact hva' rfl
          · exact hvb' rfl
        have hv_notq : v ∉ q_wx.support := fun h => hvx (hq_hit v h (Or.inl hv1))
        have hv_notxb : v ∉ p1_xb.support := fun h => hvx (hdisj_x v hv h)
      · change v ∉ e01.support; simp [e01, hvw, hva']
      · change v ∉ e02.support; simp [e02, hvw, hvb']
      · exact hv_notq
      · exact hv_not2
      · exfalso; simp at hne
      · change v ∉ e23.support
        rw [Walk.support_reverse, List.mem_reverse]
        exact hv_notxb
    · refine fin4_lt_cases ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro hne v hv hvi hvj
      all_goals
        change v ∈ e23.support at hv
        rw [Walk.support_reverse, List.mem_reverse] at hv
        have hvb' : v ≠ b := hvi
        have hvx : v ≠ x := hvj
        have hv1 : v ∈ p₁.support := hsub_xb v hv
        have hvw : v ≠ w := fun h => hw1 (h ▸ hv1)
        have hva' : v ≠ a := fun h => ha_notin_xb (h ▸ hv)
        have hv_not2 : v ∉ p₂.support := fun h => by
          rcases hdisj12 v hv1 h with rfl | rfl
          · exact hva' rfl
          · exact hvb' rfl
        have hv_notq : v ∉ q_wx.support := fun h => hvx (hq_hit v h (Or.inl hv1))
        have hv_notax : v ∉ p1_ax.support := fun h => hvx (hdisj_x v h hv)
      · change v ∉ e01.support; simp [e01, hvw, hva']
      · change v ∉ e02.support; simp [e02, hvw, hvb']
      · exact hv_notq
      · exact hv_not2
      · exact hv_notax
      · exfalso; simp at hne

private lemma dirac_base_4 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ w : V, w ≠ u → w ≠ v → 3 ≤ (G.neighborSet w).ncard) :
    ContainsSubdivision G (⊤ : SimpleGraph (Fin 4)) := by
  classical
  have hcomplete : ∀ x y : V, x ≠ y → G.Adj x y := by
    have hfull : ∀ w : V, w ≠ u → w ≠ v → ∀ z : V, w ≠ z → G.Adj w z := by
      intro w hwu hwv z hwz
      have hsub : G.neighborSet w ⊆ {t : V | t ≠ w} := fun t ht => (G.ne_of_adj ht).symm
      have hcard_ne : ({t : V | t ≠ w} : Set V).ncard = 3 := by
        have h1 : ({t : V | t ≠ w} : Set V) = ((Finset.univ.erase w : Finset V) : Set V) := by
          ext t; simp
        rw [h1, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ w),
          Finset.card_univ, hcard]
      have heq : G.neighborSet w = {t : V | t ≠ w} :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_ne]; exact hdeg w hwu hwv) (Set.toFinite _)
      have hz_mem : z ∈ G.neighborSet w := by rw [heq]; exact hwz.symm
      exact hz_mem
    intro x y hxy
    by_cases hx : x ≠ u ∧ x ≠ v
    · exact hfull x hx.1 hx.2 y hxy
    · by_cases hy : y ≠ u ∧ y ≠ v
      · exact (hfull y hy.1 hy.2 x hxy.symm).symm
      · push Not at hx hy
        by_cases hxu : x = u
        · have hyv : y = v := hy (by intro h; exact hxy (hxu.trans h.symm))
          rw [hxu, hyv]; exact huv
        · have hxv : x = v := hx hxu
          have hyu : y = u := by
            by_contra hyu
            exact hxy (hxv.trans (hy hyu).symm)
          rw [hxv, hyu]; exact huv.symm
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let branch : Fin 4 ↪ V := e.toEmbedding
  refine ⟨branch, fun a b _ hadj =>
      Walk.cons (hcomplete (branch a) (branch b) (fun h => hadj (branch.injective h))) Walk.nil,
    ?_, ?_, ?_⟩
  · intro a b _ hadj
    exact Walk.IsPath.cons Walk.IsPath.nil (by
      simp only [Walk.support_nil, List.mem_singleton]
      exact fun h => hadj (branch.injective h))
  · intro a b _ hadj i hi
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with h | h
    · exact Or.inl (branch.injective h)
    · exact Or.inr (branch.injective h)
  · intro a b c f hab hcf hadj hcf_edge hne x hx hxa hxb
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> contradiction

private lemma neighborSet_induce_ncard {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    {w : V} (hw : w ∈ S) (hclosed : ∀ z, G.Adj w z → z ∈ S) :
    ((G.induce S).neighborSet ⟨w, hw⟩).ncard = (G.neighborSet w).ncard := by
  classical
  have himg : Subtype.val '' ((G.induce S).neighborSet ⟨w, hw⟩) = G.neighborSet w := by
    ext z
    constructor
    · rintro ⟨⟨t, ht⟩, hmem, rfl⟩
      exact hmem
    · intro hz
      exact ⟨⟨z, hclosed z hz⟩, hz, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma card_ge_four_of_deg3 {V : Type} [Fintype V] (G : SimpleGraph V)
    {w : V} (hdeg : 3 ≤ (G.neighborSet w).ncard) : 4 ≤ Fintype.card V := by
  classical
  have hsub : G.neighborSet w ⊆ ((Finset.univ.erase w : Finset V) : Set V) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact (G.ne_of_adj hz).symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hle
  omega

private lemma dirac_edge :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) (u v : V),
      Fintype.card V = n → 4 ≤ n → G.Adj u v →
      (∀ w : V, w ≠ u → w ≠ v → 3 ≤ (G.neighborSet w).ncard) →
      ContainsSubdivision G (⊤ : SimpleGraph (Fin 4)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G u v hcard hn4 huv hdeg
    classical
    by_cases h4 : n = 4
    · exact dirac_base_4 G (hcard.trans h4) huv hdeg
    have hn5 : 5 ≤ n := by omega
    by_cases hconn : G.Connected
    · by_cases h2conn : ∀ c : V, (G.induce {z : V | z ≠ c}).Connected
      · by_cases h3conn : ∀ x y : V, x ≠ y → (G.induce {z : V | z ≠ x ∧ z ≠ y}).Connected
        · -- Case 4: G is 3-connected
          obtain ⟨w, hwu, hwv⟩ : ∃ w : V, w ≠ u ∧ w ≠ v := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
              intro z _
              by_cases h : z = u
              · simp [h]
              · simp [hall z h]
            have hle := Finset.card_le_card hsub
            have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
            rw [Finset.card_univ, hcard] at hle
            omega
          have hw_deg : 3 ≤ (G.neighborSet w).ncard := hdeg w hwu hwv
          obtain ⟨a, ha, b, hb, hab_ne⟩ :
              ∃ a ∈ G.neighborSet w, ∃ b ∈ G.neighborSet w, a ≠ b := by
            have hne1 : (G.neighborSet w).Nonempty := by
              rw [← Set.ncard_pos (Set.toFinite _)]; omega
            obtain ⟨a, ha⟩ := hne1
            have hne2 : (G.neighborSet w \ {a}).Nonempty := by
              rw [← Set.ncard_pos (Set.toFinite _)]
              have := Set.ncard_insert_of_notMem (a := a) (s := G.neighborSet w \ {a})
                (by simp) (Set.toFinite _)
              rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha] at this
              omega
            obtain ⟨b, hb⟩ := hne2
            exact ⟨a, ha, b, hb.1, Ne.symm hb.2⟩
          have haw : a ≠ w := (G.ne_of_adj ha).symm
          have hbw : b ≠ w := (G.ne_of_adj hb).symm
          let H := G.induce {z : V | z ≠ w}
          have hH_card : 3 ≤ Fintype.card {z : V // z ≠ w} := by
            have h1 : Fintype.card {z : V // z ≠ w} = (Finset.univ.erase w).card := by
              rw [Fintype.card_subtype]
              congr 1; ext z; simp
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
            omega
          have hH_conn : H.Connected := h2conn w
          have hH_2conn : ∀ c : {z : V // z ≠ w}, (H.induce {z | z ≠ c}).Connected := by
            intro c
            have hc_conn := h3conn w c.1 c.2.symm
            let f : {z : V // z ≠ w ∧ z ≠ c.1} → ↑({z : {t : V // t ≠ w} | z ≠ c} : Set _) :=
              fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
            have hf_surj : Function.Surjective f := by
              rintro ⟨⟨z, hzw⟩, hzc⟩
              exact ⟨⟨z, hzw, fun h => hzc (Subtype.ext h)⟩, rfl⟩
            let hf_hom : (G.induce {z : V | z ≠ w ∧ z ≠ c.1}) →g (H.induce {z | z ≠ c}) :=
              ⟨f, fun h => h⟩
            have hne_sub : Nonempty ↑({z : {t : V // t ≠ w} | z ≠ c} : Set _) :=
              ⟨f (Classical.choice hc_conn.nonempty)⟩
            exact @SimpleGraph.Connected.mk _ (H.induce {z | z ≠ c}) (fun p q => by
              obtain ⟨p', rfl⟩ := hf_surj p
              obtain ⟨q', rfl⟩ := hf_surj q
              exact (hc_conn p' q').map hf_hom) hne_sub
          obtain ⟨w_ab⟩ := hH_conn ⟨a, haw⟩ ⟨b, hbw⟩
          obtain ⟨p₁_H, p₂_H, hp₁_H, hp₂_H, hdisj_H, ⟨z0_H, hz0_mem, hz0_a, hz0_b⟩⟩ :=
            twoConnected_two_paths_aux H hH_card hH_2conn w_ab.length ⟨a, haw⟩ ⟨b, hbw⟩
              (fun h => hab_ne (congrArg Subtype.val h)) ⟨w_ab, le_rfl⟩
          let embW : H ↪g G := Embedding.induce _
          let p₁ : G.Walk a b := p₁_H.map embW.toHom
          let p₂ : G.Walk a b := p₂_H.map embW.toHom
          have hp₁ : p₁.IsPath := hp₁_H.map embW.injective
          have hp₂ : p₂.IsPath := hp₂_H.map embW.injective
          have hw1 : w ∉ p₁.support := by
            intro hmem
            obtain ⟨z, _, hzw⟩ := (mem_support_map_induce p₁_H).mp hmem
            exact z.2 hzw
          have hw2 : w ∉ p₂.support := by
            intro hmem
            obtain ⟨z, _, hzw⟩ := (mem_support_map_induce p₂_H).mp hmem
            exact z.2 hzw
          have hdisj12 : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b := by
            intro z hz1 hz2
            obtain ⟨t1, ht1, rfl⟩ := (mem_support_map_induce p₁_H).mp hz1
            obtain ⟨t2, ht2, hteq⟩ := (mem_support_map_induce p₂_H).mp hz2
            have heq : t1 = t2 := Subtype.ext hteq.symm
            subst heq
            rcases hdisj_H t1 ht1 ht2 with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h)
          have hz0_a' : z0_H.1 ≠ a := fun h => hz0_a (Subtype.ext h)
          have hz0_b' : z0_H.1 ≠ b := fun h => hz0_b (Subtype.ext h)
          have hz0_in_C : z0_H.1 ∈ p₁.support ∨ z0_H.1 ∈ p₂.support := by
            rcases hz0_mem with h | h
            · exact Or.inl ((mem_support_map_induce p₁_H).mpr ⟨z0_H, h, rfl⟩)
            · exact Or.inr ((mem_support_map_induce p₂_H).mpr ⟨z0_H, h, rfl⟩)
          obtain ⟨q_ab0⟩ := h3conn a b hab_ne ⟨w, haw.symm, hbw.symm⟩ ⟨z0_H.1, hz0_a', hz0_b'⟩
          let q_ab := q_ab0.toPath
          let embAB : (G.induce {z : V | z ≠ a ∧ z ≠ b}) ↪g G := Embedding.induce _
          let Q : G.Walk w z0_H.1 := q_ab.1.map embAB.toHom
          have hQ : Q.IsPath := q_ab.2.map embAB.injective
          have hQ_avoid : ∀ z ∈ Q.support, z ≠ a ∧ z ≠ b := by
            intro z hz
            obtain ⟨t, _, rfl⟩ := (mem_support_map_induce q_ab.1).mp hz
            exact t.2
          obtain ⟨x, q_wx, hxC, hq_wx, hq_sub, hfirst⟩ :=
            first_hit {z | z ∈ p₁.support ∨ z ∈ p₂.support} Q hQ hz0_in_C
          have hx_avoid := hQ_avoid x (hq_sub x q_wx.end_mem_support)
          rcases hxC with hx1 | hx2
          · exact k4_from_cycle_and_spoke ha hb hab_ne p₁ p₂ hp₁ hp₂ hdisj12 hw1 hw2
              hx1 hx_avoid.1 hx_avoid.2 q_wx hq_wx hfirst
          · exact k4_from_cycle_and_spoke ha hb hab_ne p₂ p₁ hp₂ hp₁
              (fun z h1 h2 => hdisj12 z h2 h1) hw2 hw1
              hx2 hx_avoid.1 hx_avoid.2 q_wx hq_wx (fun z hz h => hfirst z hz h.symm)
        · -- Case 3: G has a 2-vertex cut {x, y}
          push Not at h3conn
          obtain ⟨x, y, hxy, hnotconn⟩ := h3conn
          let K := G.induce {z : V | z ≠ x ∧ z ≠ y}
          have hK_nonempty : Nonempty ↑({z : V | z ≠ x ∧ z ≠ y} : Set V) := by
            by_contra hne
            have hsub : (Finset.univ : Finset V) ⊆ {x, y} := by
              intro z _
              by_contra h
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
              exact hne ⟨⟨z, h.1, h.2⟩⟩
            have hle := Finset.card_le_card hsub
            have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
            rw [Finset.card_univ, hcard] at hle
            omega
          have hnot_pre : ¬ K.Preconnected := fun h => hnotconn (@SimpleGraph.Connected.mk _ K h hK_nonempty)
          rw [SimpleGraph.Preconnected] at hnot_pre
          push Not at hnot_pre
          obtain ⟨r1, r2, hr12⟩ := hnot_pre
          have hpick : ∃ r : {z : V // z ≠ x ∧ z ≠ y},
              (∀ t : {z : V // z ≠ x ∧ z ≠ y}, K.Reachable r t → t.1 ≠ u ∧ t.1 ≠ v) ∧
              ∃ s : {z : V // z ≠ x ∧ z ≠ y}, ¬ K.Reachable r s := by
            by_cases h1 : ∀ t, K.Reachable r1 t → t.1 ≠ u ∧ t.1 ≠ v
            · exact ⟨r1, h1, r2, hr12⟩
            · refine ⟨r2, ?_, r1, fun h => hr12 h.symm⟩
              push Not at h1
              obtain ⟨t1, ht1, ht1uv⟩ := h1
              intro t2 ht2
              by_contra ht2uv
              have h_t1_t2 : K.Reachable t1 t2 := by
                rcases (show t1.1 = u ∨ t1.1 = v by tauto) with h1' | h1' <;>
                  rcases (show t2.1 = u ∨ t2.1 = v by tauto) with h2' | h2'
                · rw [Subtype.ext (h1'.trans h2'.symm)]
                · exact SimpleGraph.Adj.reachable (show K.Adj t1 t2 by change G.Adj t1.1 t2.1; rw [h1', h2']; exact huv)
                · exact SimpleGraph.Adj.reachable (show K.Adj t1 t2 by change G.Adj t1.1 t2.1; rw [h1', h2']; exact huv.symm)
                · rw [Subtype.ext (h1'.trans h2'.symm)]
              exact hr12 (ht1.trans (h_t1_t2.trans ht2.symm))
          obtain ⟨r, hr_avoid, s, hrs⟩ := hpick
          let C : Set V := {z : V | ∃ hz : z ≠ x ∧ z ≠ y, K.Reachable r ⟨z, hz⟩}
          let D : Set V := {z : V | ∃ hz : z ≠ x ∧ z ≠ y, K.Reachable s ⟨z, hz⟩}
          have hC_closed : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C ∨ b = x ∨ b = y := by
            intro a ⟨ha_ne, ha_reach⟩ b hab
            by_cases hbx : b = x
            · exact Or.inr (Or.inl hbx)
            · by_cases hby : b = y
              · exact Or.inr (Or.inr hby)
              · exact Or.inl ⟨⟨hbx, hby⟩, ha_reach.trans (SimpleGraph.Adj.reachable (show K.Adj ⟨a, ha_ne⟩ ⟨b, hbx, hby⟩ from hab))⟩
          have hD_closed : ∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = x ∨ b = y := by
            intro a ⟨ha_ne, ha_reach⟩ b hab
            by_cases hbx : b = x
            · exact Or.inr (Or.inl hbx)
            · by_cases hby : b = y
              · exact Or.inr (Or.inr hby)
              · exact Or.inl ⟨⟨hbx, hby⟩, ha_reach.trans (SimpleGraph.Adj.reachable (show K.Adj ⟨a, ha_ne⟩ ⟨b, hbx, hby⟩ from hab))⟩
          have hCD_disj : ∀ z, z ∈ C → z ∉ D := by
            intro z ⟨hz1, hrc⟩ ⟨hz2, hrd⟩
            exact hrs (hrc.trans hrd.symm)
          let S : Set V := C ∪ {x, y}
          have hxS : x ∈ S := Or.inr (Or.inl rfl)
          have hyS : y ∈ S := Or.inr (Or.inr rfl)
          have hs_notS : s.1 ∉ S := by
            rintro (hC | hxy')
            · exact hCD_disj s.1 hC ⟨s.2, Reachable.refl s⟩
            · rcases hxy' with h1 | h2
              · exact s.2.1 h1
              · exact s.2.2 h2
          have hDx : ∃ d₁ ∈ D, G.Adj x d₁ := by
            obtain ⟨p⟩ := h2conn y ⟨s.1, s.2.2⟩ ⟨x, hxy⟩
            let Ds : Set {z : V // z ≠ y} := {z | z.1 ∈ D}
            have hsDs : (⟨s.1, s.2.2⟩ : {z : V // z ≠ y}) ∈ Ds := ⟨s.2, Reachable.refl s⟩
            have hxDs : (⟨x, hxy⟩ : {z : V // z ≠ y}) ∉ Ds := fun ⟨h, _⟩ => h.1 rfl
            obtain ⟨a, haD, b, hbD, hab⟩ := exists_cross_edge Ds p hsDs hxDs
            rcases hD_closed a.1 haD b.1 hab with h1 | h2 | h3
            · exact absurd h1 hbD
            · exact ⟨a.1, haD, h2 ▸ hab.symm⟩
            · exact absurd h3 b.2
          have hDy : ∃ d₂ ∈ D, G.Adj y d₂ := by
            obtain ⟨p⟩ := h2conn x ⟨s.1, s.2.1⟩ ⟨y, hxy.symm⟩
            let Ds : Set {z : V // z ≠ x} := {z | z.1 ∈ D}
            have hsDs : (⟨s.1, s.2.1⟩ : {z : V // z ≠ x}) ∈ Ds := ⟨s.2, Reachable.refl s⟩
            have hyDs : (⟨y, hxy.symm⟩ : {z : V // z ≠ x}) ∉ Ds := fun ⟨h, _⟩ => h.2 rfl
            obtain ⟨a, haD, b, hbD, hab⟩ := exists_cross_edge Ds p hsDs hyDs
            rcases hD_closed a.1 haD b.1 hab with h1 | h2 | h3
            · exact absurd h1 hbD
            · exact absurd h2 b.2
            · exact ⟨a.1, haD, h3 ▸ hab.symm⟩
          obtain ⟨d₁, ⟨hd1_ne, hd1_reach⟩, hxd1⟩ := hDx
          obtain ⟨d₂, ⟨hd2_ne, hd2_reach⟩, hyd2⟩ := hDy
          obtain ⟨qD0⟩ := hd1_reach.symm.trans hd2_reach
          let qD_path := qD0.toPath
          let embK : K ↪g G := Embedding.induce _
          let qD : G.Walk d₁ d₂ := qD_path.1.map embK.toHom
          have hqD_in_D : ∀ z ∈ qD.support, z ∈ D := by
            intro z hz
            obtain ⟨t, ht, rfl⟩ := (mem_support_map_induce qD_path.1).mp hz
            have hreach : K.Reachable ⟨d₁, hd1_ne⟩ t :=
              (qD_path.1.takeUntil t ht).reachable
            exact ⟨t.2, hd1_reach.trans hreach⟩
          let hPxy_raw : G.Walk x y := Walk.cons hxd1 (qD.append (Walk.cons hyd2.symm Walk.nil))
          let Pxy_p := hPxy_raw.toPath
          have hPxy_S : ∀ z ∈ Pxy_p.1.support, z ∈ S → z = x ∨ z = y := by
            intro z hz hzS
            have hzraw := Walk.support_toPath_subset_support hPxy_raw hz
            simp only [hPxy_raw, Walk.support_cons, List.mem_cons] at hzraw
            rcases hzraw with rfl | hrest
            · exact Or.inl rfl
            · rcases (mem_support_append_iff qD _).mp hrest with h1 | h2
              · have hzD := hqD_in_D z h1
                rcases hzS with hzC | hxy'
                · exact absurd hzD (hCD_disj z hzC)
                · exact hxy'
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at h2
                rcases h2 with hzd2 | hzy
                · have hzD : z ∈ D := hzd2 ▸ ⟨hd2_ne, hd2_reach⟩
                  rcases hzS with hzC | hxy'
                  · exact absurd hzD (hCD_disj z hzC)
                  · exact hxy'
                · exact Or.inr hzy
          let xS : S := ⟨x, hxS⟩
          let yS : S := ⟨y, hyS⟩
          have hxyS : xS ≠ yS := fun h => hxy (congrArg Subtype.val h)
          let G' : SimpleGraph S := (G.induce S) ⊔ SimpleGraph.fromEdgeSet {s(xS, yS)}
          have hG'_adj : G'.Adj xS yS := Or.inr ⟨Set.mem_singleton _, hxyS⟩
          have hG'_deg : ∀ w : S, w ≠ xS → w ≠ yS → 3 ≤ (G'.neighborSet w).ncard := by
            intro w hwx hwy
            have hwC : w.1 ∈ C := by
              rcases w.2 with hC | hxy'
              · exact hC
              · rcases hxy' with h1 | h2
                · exact absurd (Subtype.ext h1) hwx
                · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp h2)) hwy
            obtain ⟨hw_ne, hw_reach⟩ := hwC
            have huv_w := hr_avoid ⟨w.1, hw_ne⟩ hw_reach
            have hclosed : ∀ z, G.Adj w.1 z → z ∈ S := by
              intro z hz
              rcases hC_closed w.1 ⟨hw_ne, hw_reach⟩ z hz with h1 | rfl | rfl
              · exact Or.inl h1
              · exact hxS
              · exact hyS
            have hind_deg : ((G.induce S).neighborSet w).ncard = (G.neighborSet w.1).ncard :=
              neighborSet_induce_ncard G S w.2 hclosed
            have hsub : (G.induce S).neighborSet w ⊆ G'.neighborSet w := fun z hz => Or.inl hz
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            have hd3 := hdeg w.1 huv_w.1 huv_w.2
            omega
          have hr_in_S : r.1 ∈ S := Or.inl ⟨r.2, Reachable.refl r⟩
          have hS_ge4 : 4 ≤ Fintype.card S :=
            card_ge_four_of_deg3 G' (hG'_deg ⟨r.1, hr_in_S⟩
              (fun h => r.2.1 (congrArg Subtype.val h))
              (fun h => r.2.2 (congrArg Subtype.val h)))
          have hS_lt : Fintype.card S < n := by
            rw [← hcard]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val)
              Subtype.val_injective (b := s.1) (by rintro ⟨z, hz⟩; exact hs_notS (hz ▸ z.2))
          have hsub_G' := ih (Fintype.card S) hS_lt S G' xS yS rfl hS_ge4 hG'_adj hG'_deg
          exact lift_subdivision_add_edge S hxyS Pxy_p.1 Pxy_p.2 hPxy_S hsub_G'
      · -- Case 2: G has a cut-vertex c
        push Not at h2conn
        obtain ⟨c, hnotconn⟩ := h2conn
        let K := G.induce {z : V | z ≠ c}
        have hK_nonempty : Nonempty ↑({z : V | z ≠ c} : Set V) := by
          by_cases huc : u = c
          · exact ⟨⟨v, fun h => huv.ne (huc.trans h.symm)⟩⟩
          · exact ⟨⟨u, huc⟩⟩
        have hnot_pre : ¬ K.Preconnected := fun h => hnotconn (@SimpleGraph.Connected.mk _ K h hK_nonempty)
        rw [SimpleGraph.Preconnected] at hnot_pre
        push Not at hnot_pre
        obtain ⟨r1, r2, hr12⟩ := hnot_pre
        have hpick : ∃ r : {z : V // z ≠ c},
            (∀ t : {z : V // z ≠ c}, K.Reachable r t → t.1 ≠ u ∧ t.1 ≠ v) ∧
            ∃ s : {z : V // z ≠ c}, ¬ K.Reachable r s := by
          by_cases h1 : ∀ t, K.Reachable r1 t → t.1 ≠ u ∧ t.1 ≠ v
          · exact ⟨r1, h1, r2, hr12⟩
          · refine ⟨r2, ?_, r1, fun h => hr12 h.symm⟩
            push Not at h1
            obtain ⟨t1, ht1, ht1uv⟩ := h1
            intro t2 ht2
            by_contra ht2uv
            have h_t1_t2 : K.Reachable t1 t2 := by
              rcases (show t1.1 = u ∨ t1.1 = v by tauto) with h1' | h1' <;>
                rcases (show t2.1 = u ∨ t2.1 = v by tauto) with h2' | h2'
              · rw [Subtype.ext (h1'.trans h2'.symm)]
              · exact SimpleGraph.Adj.reachable (show K.Adj t1 t2 by change G.Adj t1.1 t2.1; rw [h1', h2']; exact huv)
              · exact SimpleGraph.Adj.reachable (show K.Adj t1 t2 by change G.Adj t1.1 t2.1; rw [h1', h2']; exact huv.symm)
              · rw [Subtype.ext (h1'.trans h2'.symm)]
            exact hr12 (ht1.trans (h_t1_t2.trans ht2.symm))
        obtain ⟨r, hr_avoid, s, hrs⟩ := hpick
        let C : Set V := {z : V | ∃ hz : z ≠ c, K.Reachable r ⟨z, hz⟩}
        have hC_closed : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C ∨ b = c := by
          intro a ⟨ha_ne, ha_reach⟩ b hab
          by_cases hbc : b = c
          · exact Or.inr hbc
          · exact Or.inl ⟨hbc, ha_reach.trans (SimpleGraph.Adj.reachable (show K.Adj ⟨a, ha_ne⟩ ⟨b, hbc⟩ from hab))⟩
        let S : Set V := C ∪ {c}
        have hcS : c ∈ S := Or.inr rfl
        have hrC : r.1 ∈ C := ⟨r.2, Reachable.refl r⟩
        have hs_notS : s.1 ∉ S := by
          rintro (⟨_, hrs'⟩ | hsc)
          · exact hrs hrs'
          · exact s.2 hsc
        obtain ⟨p_rc⟩ := hconn r.1 s.1
        obtain ⟨c', hc'C, b', hb'C, hc'b'⟩ := exists_cross_edge C p_rc hrC (fun h => hs_notS (Or.inl h))
        have hb'_eq_c : b' = c := (hC_closed c' hc'C b' hc'b').resolve_left hb'C
        have hcc'_G : G.Adj c c' := hb'_eq_c ▸ hc'b'.symm
        have hcc' : (G.induce S).Adj ⟨c, hcS⟩ ⟨c', Or.inl hc'C⟩ := hcc'_G
        have hS_deg : ∀ w : S, w ≠ ⟨c, hcS⟩ → w ≠ ⟨c', Or.inl hc'C⟩ →
            3 ≤ ((G.induce S).neighborSet w).ncard := by
          intro w hwc _
          have hwC : w.1 ∈ C := by
            rcases w.2 with hC | hwc'
            · exact hC
            · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hwc')) hwc
          obtain ⟨hw_ne, hw_reach⟩ := hwC
          have huv_w := hr_avoid ⟨w.1, hw_ne⟩ hw_reach
          have hclosed : ∀ z, G.Adj w.1 z → z ∈ S := by
            intro z hz
            rcases hC_closed w.1 ⟨hw_ne, hw_reach⟩ z hz with h1 | rfl
            · exact Or.inl h1
            · exact hcS
          rw [neighborSet_induce_ncard G S w.2 hclosed]
          exact hdeg w.1 huv_w.1 huv_w.2
        have hS_ge4 : 4 ≤ Fintype.card S := by
          have hclosed_c' : ∀ z, G.Adj c' z → z ∈ S := by
            intro z hz
            rcases hC_closed c' hc'C z hz with h1 | rfl
            · exact Or.inl h1
            · exact hcS
          have ⟨hc'_ne, hc'_reach⟩ := hc'C
          have huv_c' := hr_avoid ⟨c', hc'_ne⟩ hc'_reach
          have hd3 : 3 ≤ ((G.induce S).neighborSet ⟨c', Or.inl hc'C⟩).ncard := by
            rw [neighborSet_induce_ncard G S (Or.inl hc'C) hclosed_c']
            exact hdeg c' huv_c'.1 huv_c'.2
          exact card_ge_four_of_deg3 (G.induce S) hd3
        have hS_lt : Fintype.card S < n := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val)
            Subtype.val_injective (b := s.1) (by rintro ⟨z, hz⟩; exact hs_notS (hz ▸ z.2))
        have hsub_S := ih (Fintype.card S) hS_lt S (G.induce S) ⟨c, hcS⟩ ⟨c', Or.inl hc'C⟩
          rfl hS_ge4 hcc' hS_deg
        exact lift_subdivision_induce S hsub_S
    · -- Case 1: G is not connected
      have hneV : Nonempty V := ⟨u⟩
      have hnot_pre : ¬ G.Preconnected := fun h => hconn (@SimpleGraph.Connected.mk _ G h hneV)
      rw [SimpleGraph.Preconnected] at hnot_pre
      push Not at hnot_pre
      obtain ⟨r1, r2, hr12⟩ := hnot_pre
      obtain ⟨r, hru, hrv⟩ : ∃ r : V, ¬ G.Reachable r u ∧ ¬ G.Reachable r v := by
        by_cases h1 : G.Reachable r1 u
        · exact ⟨r2, fun h => hr12 (h1.trans h.symm),
            fun h => hr12 (h1.trans (huv.reachable.trans h.symm))⟩
        · exact ⟨r1, h1, fun h => h1 (h.trans huv.symm.reachable)⟩
      let C : Set V := {z : V | G.Reachable r z}
      have hrC : r ∈ C := Reachable.refl r
      have hu_notC : u ∉ C := hru
      have hC_closed : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C :=
        fun a ha b hab => ha.trans hab.reachable
      have hC_deg_all : ∀ w : C, 3 ≤ ((G.induce C).neighborSet w).ncard := by
        intro w
        have hwu : w.1 ≠ u := fun h => hru (h ▸ w.2)
        have hwv : w.1 ≠ v := fun h => hrv (h ▸ w.2)
        rw [neighborSet_induce_ncard G C w.2 (hC_closed w.1 w.2)]
        exact hdeg w.1 hwu hwv
      have hC_ge4 : 4 ≤ Fintype.card C := card_ge_four_of_deg3 (G.induce C) (hC_deg_all ⟨r, hrC⟩)
      have hC_lt : Fintype.card C < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val)
          Subtype.val_injective (b := u) (by rintro ⟨z, hz⟩; exact hu_notC (hz ▸ z.2))
      have hne_r : ((G.induce C).neighborSet ⟨r, hrC⟩).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have := hC_deg_all ⟨r, hrC⟩
        omega
      obtain ⟨r', hrr'⟩ := hne_r
      have hsub_C := ih (Fintype.card C) hC_lt C (G.induce C) ⟨r, hrC⟩ r'
        rfl hC_ge4 hrr' (fun w _ _ => hC_deg_all w)
      exact lift_subdivision_induce C hsub_C

end DiracK4

theorem OMA.solution : OMA.R_arxiv_2004_08528_R1.H1 := by
  intro V _ _ G hdeg
  let u : V := Classical.arbitrary V
  have h4 : 4 ≤ Fintype.card V := DiracK4.card_ge_four_of_deg3 G (hdeg u)
  have hne : (G.neighborSet u).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have := hdeg u
    omega
  obtain ⟨v, huv⟩ := hne
  exact DiracK4.dirac_edge (Fintype.card V) V G u v rfl h4 huv (fun w _ _ => hdeg w)
