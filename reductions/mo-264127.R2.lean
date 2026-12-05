import OMAStatements.S_mo_264127
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

-- Credit: @Rexarrior
-- Reduction mo-264127.R2 of Among regular graphs, do cliques have the highest infection rate?
namespace OMA.R_mo_264127_R2

open OMA.S_mo_264127

/-- Injectivity on edges crossing contraction fibers suffices for probability domination. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (R T : V → V → Prop) (q : V → V),
    (∀ a b, R a b → q a ≠ q b → T (q a) (q b)) →
    (∀ a b a' b', R a b → R a' b' → q a ≠ q b →
      q a = q a' → q b = q b' → a = a' ∧ b = b') →
    ∀ (x y : V) (t : ℝ), 0 ≤ t →
    prob R x y t ≤ prob T (q x) (q y) t

/-- The outstanding cases have a path leaving the closed neighborhood and lack a d-clique at the source. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
    G.IsRegularOfDegree d → ∀ (S : Finset V) (i j : S), G.Adj i.val j.val →
    (∀ v, G.Adj i.val v → v ∈ S) →
    (¬ ∃ C : Finset V, C.card = d ∧ i.val ∈ C ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) →
    (∃ p : (G.induce (↑S : Set V)).Walk i j, p.IsPath ∧
      ∃ z ∈ p.support, z ≠ i ∧ ¬ G.Adj i.val z.val) →
    ∀ t : ℝ, 0 ≤ t → comparison G S i j t

variable {V : Type}

private theorem read_word_iff (R : V → V → Prop) (x y : V) (k) (w : Fin k → V × V) :
    ((List.ofFn w).foldr (fun (e : V × V) (good : V → Prop) a =>
      good a ∨ (a = e.1 ∧ R e.1 e.2 ∧ good e.2)) (fun a => a = y) x) ↔ hit R x y k w := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [List.ofFn_succ, List.foldr, hit, ih]
                 rfl

private theorem read_sublist (R : V → V → Prop) {l m : List (V × V)} (h : l.Sublist m)
    (x y : V) (hx : (l.foldr (fun (e : V × V) (good : V → Prop) a =>
      good a ∨ (a = e.1 ∧ R e.1 e.2 ∧ good e.2)) (fun a => a = y) x)) : (m.foldr (fun (e : V × V) (good : V → Prop) a =>
      good a ∨ (a = e.1 ∧ R e.1 e.2 ∧ good e.2)) (fun a => a = y) x) := by
  induction h generalizing x with
  | slnil => exact hx
  | cons _ _ ih => exact Or.inl (ih x hx)
  | cons_cons e _ ih =>
    rcases hx with h | ⟨rfl, he, h⟩
    · exact Or.inl (ih x h)
    · exact Or.inr ⟨rfl, he, ih _ h⟩

private theorem witness (G : SimpleGraph V) (x y : V) (l : List (V × V))
    (h : (l.foldr (fun (e : V × V) (good : V → Prop) a =>
      good a ∨ (a = e.1 ∧ G.Adj e.1 e.2 ∧ good e.2)) (fun a => a = y) x)) : ∃ p : G.Walk x y, (p.darts.map (fun d => (d.fst, d.snd))).Sublist l := by
  induction l generalizing x with
  | nil =>
    change x = y at h
    subst y
    exact ⟨.nil, .slnil⟩
  | cons e l ih =>
    rcases h with h | ⟨rfl, he, h⟩
    · obtain ⟨p,hp⟩ := ih x h
      exact ⟨p, hp.cons _⟩
    · obtain ⟨p,hp⟩ := ih e.2 h
      exact ⟨.cons he p, hp.cons_cons e⟩

private theorem read_core {G : SimpleGraph V} (i : V) {x y : V} (p : G.Walk x y)
    (hc : ∀ z ∈ p.support, z = i ∨ G.Adj i z) :
    ((p.darts.map (fun d => (d.fst, d.snd))).foldr (fun (e : V × V) (good : V → Prop) a =>
      good a ∨ (a = e.1 ∧ (clique G.Adj i) e.1 e.2 ∧ good e.2)) (fun a => a = y) x) := by
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    have hs : ∀ v ∈ p.support, v = i ∨ G.Adj i v := fun v hv => hc v (by simp [hv])
    exact Or.inr ⟨rfl, ⟨h.ne, hc x (by simp), hs z p.start_mem_support⟩, ih hs⟩

/-- Every temporal infection in a graph whose simple source-target paths lie in
the closed source neighborhood succeeds on the same word in the comparison clique. -/
private theorem hit_le (G : SimpleGraph V) (i j : V)
    (hc : ∀ p : G.Walk i j, p.IsPath → ∀ z ∈ p.support, z = i ∨ G.Adj i z)
    (k) (w : Fin k → V × V) (h : hit G.Adj i j k w) : hit (clique G.Adj i) i j k w := by
  classical
  obtain ⟨p,hp⟩ := witness G i j _ ((read_word_iff ..).2 h)
  apply (read_word_iff ..).1
  apply read_sublist _ ((p.darts_bypass_sublist_darts.map (fun d : G.Dart => (d.fst, d.snd))).trans hp)
  exact read_core i p.bypass (hc _ p.bypass_isPath)

private theorem successes_of_hit_imp [Fintype V] {R Q : V → V → Prop} {i j : V} {k : ℕ}
    (h : ∀ w, hit R i j k w → hit Q i j k w) : successes R i j k ≤ successes Q i j k := by
  classical
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w (Finset.mem_filter.mp hw).2⟩

private theorem successes_le [Fintype V] (G : SimpleGraph V) (i j : V)
    (hc : ∀ p : G.Walk i j, p.IsPath → ∀ z ∈ p.support, z = i ∨ G.Adj i z) (k : ℕ) :
    successes G.Adj i j k ≤ successes (clique G.Adj i) i j k :=
  successes_of_hit_imp (hit_le G i j hc k)

private theorem successes_bound [Fintype V] (R : V → V → Prop) (i j : V) (k : ℕ) :
    successes R i j k ≤ ((Fintype.card V)^2)^k := by
  classical
  unfold successes
  simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R i j k w))

private theorem summable_coeff [Fintype V] (R : V → V → Prop) (i j : V) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R i j k : ℝ) * t^k / k.factorial) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (Real.summable_pow_div_factorial
    ((Fintype.card V : ℝ)^2 * t))
  intro k
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast successes_bound R i j k

private theorem prob_of_coeff_le [Fintype V] {R Q : V → V → Prop} {i j : V}
    (h : ∀ k, successes R i j k ≤ successes Q i j k) (t : ℝ) (ht : 0 ≤ t) :
    prob R i j t ≤ prob Q i j t := by
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (summable_coeff _ _ _ _ ht).tsum_le_tsum _ (summable_coeff _ _ _ _ ht)
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast h k

private theorem prob_le [Fintype V] (G : SimpleGraph V) (i j : V)
    (hc : ∀ p : G.Walk i j, p.IsPath → ∀ z ∈ p.support, z = i ∨ G.Adj i z)
    (t : ℝ) (ht : 0 ≤ t) : prob G.Adj i j t ≤ prob (clique G.Adj i) i j t :=
  prob_of_coeff_le (successes_le G i j hc) t ht

private theorem comparison_of_paths (G : SimpleGraph V) (S : Finset V) (i j : S)
    (hc : ∀ p : (G.induce (↑S : Set V)).Walk i j, p.IsPath →
      ∀ z ∈ p.support, z = i ∨ G.Adj i.val z.val)
    (t : ℝ) (ht : 0 ≤ t) : comparison G S i j t :=
  prob_le (G.induce (↑S : Set V)) i j hc t ht

private lemma unique_exterior {W : Type} (G : SimpleGraph W) [G.LocallyFinite] (d : ℕ)
    (hd : G.IsRegularOfDegree d) (C : Finset W) (hcard : C.card = d)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) {x : W} (hx : x ∈ C) :
    ∃! y, G.Adj x y ∧ y ∉ C := by
  classical
  have sub : C.erase x ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
    exact (G.mem_neighborFinset x y).mpr (hc x hx y hy' hne.symm)
  have he : (G.neighborFinset x \ C.erase x).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub, G.card_neighborFinset_eq_degree,
      hd.degree_eq x, Finset.card_erase_of_mem hx, hcard]
    have := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  convert Finset.card_eq_one_iff_existsUnique.mp he using 1
  funext y
  apply propext
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
  grind [G.ne_of_adj]

/-- Every neighbor of a source in a d-clique of a d-regular graph satisfies the comparison. -/
private theorem comparison_of_clique (hfold : H1) {W : Type} (G : SimpleGraph W) [G.LocallyFinite] (d : ℕ)
    (hd : G.IsRegularOfDegree d) (S : Finset W) (i j : S) (hij : G.Adj i.val j.val)
    (hs : ∀ v, G.Adj i.val v → v ∈ S)
    (C : Finset W) (hcard : C.card = d) (hi : i.val ∈ C)
    (hc : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)
    (t : ℝ) (ht : 0 ≤ t) : comparison G S i j t := by
  classical
  obtain ⟨b, ⟨hib, hb⟩, hub⟩ := unique_exterior G d hd C hcard hc hi
  let z : S := ⟨b, hs b hib⟩
  let q (x : S) : S := if x.val ∈ C then x else z
  let R (x y : S) := G.Adj x.val y.val
  have hqi : q i = i := by simp [q,hi]
  have hqj : q j = j := by
    by_cases hj : j.val ∈ C
    · simp [q,hj]
    · simpa [q,hj,z, Subtype.ext_iff] using (hub j.val ⟨hij,hj⟩).symm
  have hcore (x : S) : q x = i ∨ R i (q x) := by
    by_cases hx : x.val ∈ C
    · simp only [q, if_pos hx]
      by_cases he : x = i
      · exact Or.inl he
      · exact Or.inr (hc _ hi _ hx (fun h => he (Subtype.ext h.symm)))
    · exact Or.inr (by simpa [q,hx,R,z] using hib)
  have outside {x y u : S} (hx : x.val ∈ C) (hy : y.val ∉ C) (hu : u.val ∉ C)
      (hxy : R x y) (hxu : R x u) : y = u := by
    obtain ⟨v, _, huniq⟩ := unique_exterior G d hd C hcard hc hx
    exact Subtype.ext ((huniq _ ⟨hxy,hy⟩).trans (huniq _ ⟨hxu,hu⟩).symm)
  have hrecover {x x' : S} (he : q x = q x') (hx : x.val ∈ C) :
      x = x' := by
    by_cases hx' : x'.val ∈ C
    · simpa [q,hx,hx'] using he
    · have h : x = z := by simpa [q,hx,hx'] using he
      have hz : z.val ∈ C := h ▸ hx
      exact False.elim (hb hz)
  have hinj : ∀ a b a' b' : S, R a b → R a' b' → q a ≠ q b →
      q a = q a' → q b = q b' → a = a' ∧ b = b' := by
    intro a u a' u' hau ha'u' hn hea heu
    by_cases ha : a.val ∈ C
    · obtain rfl := hrecover hea ha
      refine ⟨rfl, ?_⟩
      by_cases hu : u.val ∈ C
      · exact hrecover heu hu
      · by_cases hu' : u'.val ∈ C
        · exact (hrecover heu.symm hu').symm
        · exact outside ha hu hu' hau ha'u'
    · have hu : u.val ∈ C := by
        by_contra h
        exact hn (by simp [q,ha,h])
      obtain rfl := hrecover heu hu
      refine ⟨?_,rfl⟩
      by_cases ha' : a'.val ∈ C
      · exact (hrecover hea.symm ha').symm
      · exact outside hu ha ha' (SimpleGraph.Adj.symm hau) (SimpleGraph.Adj.symm ha'u')
  change prob R i j t ≤ prob (clique R i) i j t
  simpa only [hqi,hqj] using hfold S R (clique R i) q
    (fun a b _ hn => ⟨hn, hcore a, hcore b⟩) hinj i j t ht

theorem main : H1 → H2 → type_of% @OMA.S_mo_264127.main := by
  intro hfold hrest V G _ d hd S i j hij hs t ht
  classical
  by_cases hc : ∃ C : Finset V, C.card = d ∧ i.val ∈ C ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b
  · obtain ⟨C,hcard,hmem,hcl⟩ := hc
    exact comparison_of_clique hfold G d hd S i j hij hs C hcard hmem hcl t ht
  by_cases hp : ∃ p : (G.induce (↑S : Set V)).Walk i j, p.IsPath ∧
        ∃ z ∈ p.support, z ≠ i ∧ ¬ G.Adj i.val z.val
  · exact hrest V G d hd S i j hij hs hc hp t ht
  apply comparison_of_paths G S i j _ t ht
  intro p hpath z hz
  by_contra! h
  exact hp ⟨p,hpath,z,hz,h⟩

end OMA.R_mo_264127_R2
