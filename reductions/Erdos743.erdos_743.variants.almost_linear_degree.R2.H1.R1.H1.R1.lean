import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1

/-! Separate near-balanced core preparation from prescribed-outdegree repair
by directed two-edge reversals (Allen, Böttcher, Clemens and Taraz, Lemma 19).
The preparation phase supplies an orientation with a reserve of directed
two-paths, the correct total number of edges, and sufficiently stable local
estimates. The repair phase is independent of the guest trees. -/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1
open Filter Finset SimpleGraph
open scoped Classical



variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]

/-- In a fixed test set, each gain or loss is an incident change. -/
theorem inter_changes {D E : V → Finset V} (v : V) (L : Finset V) :
    ((E v ∩ L).card : ℝ) ≤ (D v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ∧
    ((D v ∩ L).card : ℝ) ≤ (E v ∩ L).card + (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card := by
  have up : (E v ∩ L) \ (D v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ D v by tauto])
  have dn : (D v ∩ L) \ (E v ∩ L) ⊆ univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ E v by tauto])
  have hu := (card_le_card_sdiff_add_card : (E v ∩ L).card ≤ _ + (D v ∩ L).card)
  have hd := (card_le_card_sdiff_add_card : (D v ∩ L).card ≤ _ + (E v ∩ L).card)
  have hu' := card_le_card up
  have hd' := card_le_card dn
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

/-- A margin of B in the original estimate suffices for every B-touch perturbation. -/
theorem stable_near {D E : V → Finset V} (v : V) (L : Finset V) {B : ℕ}
    (edit : (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ≤ B) {y ε : ℝ}
    (margin : |((D v ∩ L).card : ℝ)-y| + B ≤ ε*y) :
    |((E v ∩ L).card : ℝ)-y| ≤ ε*y := by
  obtain ⟨up, dn⟩ := inter_changes (D:=D) (E:=E) v L
  have edit' : ((univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card : ℝ) ≤ B := by exact_mod_cast edit
  have plus := le_abs_self (((D v ∩ L).card : ℝ)-y)
  have minus := neg_le_abs (((D v ∩ L).card : ℝ)-y)
  apply abs_le.mpr
  constructor <;> linarith

theorem supported_codegree {D E : V → Finset V}
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (u v : V) :
    (E u ∩ E v).card ≤ ((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card := by
  apply card_le_card
  intro t ht
  simp only [mem_inter, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨sub _ _ ht.1, sub _ _ ht.2⟩

/-- Nonnegative leaf weights allow a direct estimate using (P6). No bound on
the maximum weight of a single vertex enters. -/
theorem incoming_le_shadow {D E : V → Finset V}
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (w : V → ℕ) (y : V) :
    (∑ u, if y∈E u then (w u:ℝ) else 0) ≤
    ∑ u, if u∈(univ.filter fun t => t∈D y ∨ y∈D t) then (w u:ℝ) else 0 := by
  apply sum_le_sum
  intro u _
  by_cases h : y∈E u
  · have hr : u∈(univ.filter fun t => t∈D y ∨ y∈D t) := mem_filter.mpr ⟨mem_univ _, (sub u y h).symm⟩
    simp [h,hr]
  · simp [h]
    split <;> positivity

/-- The orientation-dependent estimates in the near-balanced core condition follow
for every admissible perturbation from initial count margins, (P1), (P5), and (P6). -/
theorem stable_estimates (D E : V → Finset V) (w : V → K → ℕ) (A : K → Finset V)
    (B : ℕ) (μ p m N : ℝ)
    (sub : ∀ u v, v∈E u → v∈D u ∨ u∈D v)
    (edit : ∀ v, (univ.filter (fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t))).card ≤ B)
    (deg : ∀ u, |((D u).card:ℝ)-m| + B ≤ p*m)
    (one : ∀ u k, 0<w u k → |((D u ∩ A k).card:ℝ)-μ*m| + B ≤ p*(μ*m))
    (two : ∀ u k l, k≠l → 0<w u k → 0<w u l →
      |((D u ∩ A k ∩ A l).card:ℝ)-μ^2*m| + B ≤ p*(μ^2*m))
    (row : ∀ u y, y∈(univ.filter fun t => t∈D u ∨ u∈D t) → |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m))
    (codeg : ∀ u v, u≠v → (((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card:ℝ) ≤ 2*p^2*N)
    (incoming : ∀ k, ∀ y∈A k,
      (∑ u, if u∈(univ.filter fun t => t∈D y ∨ y∈D t) then (w u k:ℝ) else 0) ≤ 10*p^2*N/μ) :
    (∀ u, |((E u).card:ℝ)-m| ≤ p*m) ∧
    (∀ u k, 0<w u k → |((E u ∩ A k).card:ℝ)-μ*m| ≤ p*(μ*m)) ∧
    (∀ u, ∀ y∈E u, |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
    (∀ u k l, k≠l → 0<w u k → 0<w u l →
      |((E u ∩ A k ∩ A l).card:ℝ)-μ^2*m| ≤ p*(μ^2*m)) ∧
    (∀ u v, u≠v → ((E u ∩ E v).card:ℝ) ≤ 2*p^2*N) ∧
    (∀ k, ∀ y∈A k, (∑ u, if y∈E u then (w u k:ℝ) else 0) ≤ 10*p^2*N/μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simpa using stable_near u univ (edit u) (by simpa using deg u)
  · exact fun u k h => stable_near u (A k) (edit u) (one u k h)
  · exact fun u y hy => row u y (mem_filter.mpr ⟨mem_univ _, sub u y hy⟩)
  · intro u k l hkl hk hl
    simpa only [inter_assoc] using stable_near u (A k ∩ A l) (edit u)
      (by simpa only [inter_assoc] using two u k l hkl hk hl)
  · intro u v huv
    exact (by exact_mod_cast supported_codegree sub u v :
      ((E u ∩ E v).card:ℝ) ≤ ((univ.filter fun t => t∈D u ∨ u∈D t) ∩ (univ.filter fun t => t∈D v ∨ v∈D t)).card).trans (codeg u v huv)
  · exact fun k y hy => (incoming_le_shadow sub (fun u => w u k) y).trans (incoming k y hy)


/-- Prepare a near-balanced orientation with a two-path reserve and local
estimates on the original orientation and the undirected leftover graph. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/8000000 →
  (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (D : V → Finset V) (A : S → Finset V) (b M : ℕ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let B := b+2*M
  let m := p*n/2
  let near (x y:ℝ) := |x-y| ≤ p*y
  let U u := univ.filter fun t => t∈D u ∨ u∈D t
  (∀ k x y, (T (k:S)).Adj x.val y → y = (par k x).val) ∧
  (∀ k l:S, k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u v, v ∈ D u → u ∉ D v) ∧ (∀ k u v, v ∈ D u → ¬(G k).Adj u v) ∧
  (∀ k y, f k y ∉ A k) ∧ 0<M ∧ (∑ u, (D u).card) = ∑ u, a u ∧
  (∀ u, (D u).card ≤ a u+b ∧ a u ≤ (D u).card+b) ∧
  (∀ x y, x≠y → 2*B+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) ∧
  (∀ u, |((D u).card:ℝ)-m|+B ≤ p*m) ∧ (∀ u k, (w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k, 0<w u k → |((D u ∩ A k).card:ℝ)-μ*m|+B ≤ p*(μ*m)) ∧
  (∀ u, ∀ y ∈ U u, near (∑ k, if y∈A k then (w u k:ℝ) else 0) (μ*m)) ∧
  (∀ u k l, k≠l → 0<w u k → 0<w u l →
    |((D u ∩ A k ∩ A l).card:ℝ)-μ^2*m|+B ≤ p*(μ^2*m)) ∧
  (∀ u v, u≠v → ((U u ∩ U v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k, (∑ u, (w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k, ∀ y ∈ A k, (∑ u, if u∈U y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

/-- Repair the oriented degrees, using the two-path reserve to limit the
total number of neighbors whose orientation changes at each vertex. -/
def H2 : Prop :=
  ∀ n (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0<M →
  (∀ u v, v∈D u → u∉D v) → (∑ u, (D u).card) = ∑ u, w u →
  (∀ u, (D u).card ≤ w u+b ∧ w u ≤ (D u).card+b) →
  (∀ x y, x≠y → 2*(b+2*M)+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) →
  ∃ E : Fin n → Finset (Fin n),
    (∀ u v, v∈E u → u∉E v) ∧ (∀ u v, v∈E u → v∈D u ∨ u∈D v) ∧
    (∀ v, (E v).card = w v) ∧
    (∀ v, (univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)).card ≤ b+2*M)

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H1 := by
  intro prep repair
  obtain ⟨μ, hμ, μ1, prep⟩ := prep
  refine ⟨μ, hμ, μ1, ?_⟩
  intro q hq
  obtain ⟨p, hp, prep⟩ := prep q hq
  refine ⟨p, hp, ?_⟩
  intro d hd
  obtain ⟨c, hc, prep⟩ := prep d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [prep] with n hn
  intro T J hT hJ hcard hleaves
  obtain ⟨C, par, f, D, A, b, M, hpar, hcore, hasym, hfree, havoid, hM,
    htotal, hclose, hpaths, hd0, hmax, hone, hrow, htwo, hco, hguest, hin⟩ := hn T J hT hJ hcard hleaves
  obtain ⟨E, hE, hsub, hdeg, htouched⟩ := repair n D _ b M hM hasym htotal hclose hpaths
  obtain ⟨hdegree, hlist, hweight, hlist₂, hcodegree, hweightIn⟩ :=
    stable_estimates D E _ A (b+2*M) μ p (p*n/2) n hsub htouched hd0 hone htwo hrow hco hin
  refine ⟨C, par, f, E, A, hpar, hcore, hE, ?_, havoid, fun u => (hdeg u).symm,
    hdegree, hmax, hlist, hweight, hlist₂, hcodegree, hguest, hweightIn⟩
  intro k u v huv hused
  rcases hsub u v huv with h | h
  · exact hfree k u v h hused
  · exact hfree k v u h hused.symm

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1
