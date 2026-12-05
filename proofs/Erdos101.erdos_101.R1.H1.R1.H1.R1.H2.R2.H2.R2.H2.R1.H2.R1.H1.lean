import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1

-- Step H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H2.R2.H2.R1.H2.R1 (reductions/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H2.R2.H2.R1.H2.R1.lean)
-- Credit: @julianibarz

/-!
Select centers by avoiding lines and zeros of bounded-degree polynomials.
At each center, select a partial matching among the pairs on its lines.
-/

noncomputable section

namespace CenterSelection

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private abbrev Plane := ℝ²
private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev DegreeSpace (D : ℕ) := restrictTotalDegree (Fin 2) ℝ D

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

private lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (DegreeSpace t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Nat.mul_add, ih]
    ring

private def evaluateOn (D : ℕ) (T : Finset Plane) : DegreeSpace D →ₗ[ℝ] (T → ℝ) where
  toFun F z := eval (fun i => (z : Plane) i) F.val
  map_add' F G := by ext z; exact map_add (eval _) F.val G.val
  map_smul' r F := by
    ext z
    change eval (fun i => (z : Plane) i) (r • F.val) = r * eval _ F.val
    rw [smul_eq_C_mul, map_mul, eval_C]

private abbrev Vanish (D : ℕ) (T : Finset Plane) := (evaluateOn D T).ker

private lemma mem_vanish {D : ℕ} {T : Finset Plane} {F : DegreeSpace D} :
    F ∈ Vanish D T ↔ ∀ z ∈ T, eval (fun i => z i) F.val = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h z hz => congrFun h ⟨z, hz⟩, fun h => funext fun z => h z z.property⟩

private lemma find_test (D : ℕ) (T : Finset Plane)
    (ht : T.card < Module.finrank ℝ (DegreeSpace D)) :
    ∃ F : DegreeSpace D, F ≠ 0 ∧ F ∈ Vanish D T := by
  have hdim : Module.finrank ℝ (T → ℝ) < Module.finrank ℝ (DegreeSpace D) := by
    simpa using ht
  obtain ⟨F, hF, hn⟩ := (Vanish D T).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := evaluateOn D T) hdim)
  exact ⟨F, hn, hF⟩

private lemma rank_drop {D : ℕ} {T : Finset Plane} {z : Plane} {F : DegreeSpace D}
    (hF : F ∈ Vanish D T) (hz : eval (fun i => z i) F.val ≠ 0) :
    Module.finrank ℝ (Vanish D (insert z T)) < Module.finrank ℝ (Vanish D T) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (fun G hG => mem_vanish.mpr fun w hw =>
    mem_vanish.mp hG w (mem_insert_of_mem hw)) ?_
  intro h
  exact hz (mem_vanish.mp (h hF) z (mem_insert_self z T))


/-- Average the column sizes using lower bounds on all row sizes. -/
private lemma average_incidence {I J : Type} (P : Finset I) (G : Finset J)
    (hG : G.Nonempty) (R : I → J → Prop) [DecidableRel R] (r : ℝ)
    (hrow : ∀ e ∈ P, r * (G.card : ℝ) ≤ ((G.filter (R e)).card : ℝ)) :
    ∃ z ∈ G, r * (P.card : ℝ) ≤ ((P.filter fun e => R e z).card : ℝ) := by
  have hswap :
      ∑ z ∈ G, ((P.filter fun e => R e z).card : ℝ) =
      ∑ e ∈ P, ((G.filter (R e)).card : ℝ) := by
    simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    exact sum_comm
  apply exists_le_of_sum_le hG
  rw [hswap]
  calc
    ∑ _z ∈ G, r * (P.card : ℝ) = ∑ _e ∈ P, r * (G.card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum hrow

/-- Prescribing two distinct entries of a Boolean labeling retains a quarter on average. -/
private lemma sample_two {K I : Type} [Fintype K] (P : Finset I)
    (u v : I → K) (a b : I → Bool) (hne : ∀ e ∈ P, u e ≠ v e) :
    ∃ s : K → Bool, (1 / 4 : ℝ) * P.card ≤
      ((P.filter fun e => s (u e) = a e ∧ s (v e) = b e).card : ℝ) := by
  let G : Finset (K → Bool) := univ
  have hG : G.Nonempty := ⟨fun _ => false, mem_univ _⟩
  have rows : ∀ e ∈ P, (1 / 4 : ℝ) * G.card ≤
      ((G.filter fun s => s (u e) = a e ∧ s (v e) = b e).card : ℝ) := by
    intro e he
    let R := G.filter fun s => s (u e) = a e ∧ s (v e) = b e
    let f (s : K → Bool) : R × (Bool × Bool) :=
      (⟨fun k => if k = u e then a e else if k = v e then b e else s k,
        mem_filter.mpr ⟨mem_univ _, by simp [Ne.symm (hne e he)]⟩⟩, s (u e), s (v e))
    have hf : Function.Injective f := by
      intro s t h
      funext k
      by_cases hu : k = u e
      · subst k
        exact congrArg (fun p => p.2.1) h
      by_cases hv : k = v e
      · subst k
        exact congrArg (fun p => p.2.2) h
      simpa [f, hu, hv] using (congrArg (fun p => p.1.val k) h)
    have hc : G.card ≤ R.card * 4 := by
      simpa [G, Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf
    have hc' : (G.card : ℝ) ≤ (R.card : ℝ) * 4 := by exact_mod_cast hc
    change (1 / 4 : ℝ) * G.card ≤ R.card
    linarith
  obtain ⟨s, _, hs⟩ :=
    average_incidence P G hG (fun e s => s (u e) = a e ∧ s (v e) = b e) (1 / 4) rows
  exact ⟨s, hs⟩

private lemma select_edges {T K I : Type} (S : Finset T) (key : T → K)
    (cap : ∀ k, (S.filter fun t => key t = k).card ≤ 2)
    (P : Finset I) (left right : I → S)
    (hne : ∀ e ∈ P, key (left e).val ≠ key (right e).val) :
    ∃ M ⊆ S, Set.InjOn key (M : Set T) ∧ ∃ Q ⊆ P,
      (1 / 4 : ℝ) * P.card ≤ (Q.card : ℝ) ∧
      ∀ e ∈ Q, (left e).val ∈ M ∧ (right e).val ∈ M := by
  let keys := S.image key
  let idx (t : S) : keys := ⟨key t.val, mem_image_of_mem _ t.property⟩
  let fiber (k : keys) := S.filter fun t => key t = k.val
  have emb (k : keys) : Nonempty (fiber k ↪ Bool) :=
    Function.Embedding.nonempty_of_card_le (by simpa [fiber] using cap k.val)
  let code (k : keys) : fiber k ↪ Bool := (emb k).some
  let bit (t : S) := code (idx t) ⟨t.val, mem_filter.mpr ⟨t.property, rfl⟩⟩
  obtain ⟨s, hs⟩ := sample_two P (idx ∘ left) (idx ∘ right) (bit ∘ left) (bit ∘ right)
    (fun e he h => hne e he (congrArg Subtype.val h))
  let chosen := S.attach.filter fun t => s (idx t) = bit t
  let M := chosen.map ⟨Subtype.val, Subtype.val_injective⟩
  have picked (t : S) (h : s (idx t) = bit t) : t.val ∈ M :=
    mem_map_of_mem _ (mem_filter.mpr ⟨mem_attach _ _, h⟩)
  refine ⟨M, ?_, ?_, _, filter_subset _ _, hs, ?_⟩
  · intro t ht
    obtain ⟨u, _, rfl⟩ := mem_map.mp ht
    exact u.property
  · intro t ht w hw eq
    obtain ⟨t', ht', rfl⟩ := mem_map.mp ht
    obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
    have ei : idx t' = idx w' := Subtype.ext eq
    have ec : bit t' = bit w' :=
      ((mem_filter.mp ht').2).symm.trans (ei ▸ (mem_filter.mp hw').2)
    have same_code {i j : keys} (h : i = j) (u : fiber i) (v : fiber j)
        (hc : code i u = code j v) : u.val = v.val := by
      subst j
      exact congrArg Subtype.val ((code i).injective hc)
    exact same_code ei _ _ ec
  · intro e he
    exact ⟨picked _ (mem_filter.mp he).2.1, picked _ (mem_filter.mp he).2.2⟩
private lemma line_cap {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

private lemma product_le_two {a b c : ℕ} (h : a + b + c ≤ 4) : a * (b * c) ≤ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  have pairs : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by omega
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> omega



private lemma pencil_fiber {A B S : Finset Plane} {z : Plane}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hz : z ∈ S) (hAB : Disjoint A B)
    (hzA : z ∉ A) (hzB : z ∉ B) (cap : NonCollinearFor 5 (S : Set Plane))
    (L : AffineSubspace ℝ Plane) :
    (((univ : Finset (A × B)).filter (fun t => z ∈ line[ℝ, (t.1 : Plane), (t.2 : Plane)])).filter
      (fun t => line[ℝ, (t.1 : Plane), (t.2 : Plane)] = L)).card ≤ 2 := by
  let T := (univ : Finset (A × B)).filter (fun t => z ∈ line[ℝ, (t.1 : Plane), (t.2 : Plane)])
  let E := T.filter (fun t => line[ℝ, (t.1 : Plane), (t.2 : Plane)] = L)
  change E.card ≤ 2
  obtain h | ⟨t, ht⟩ := E.eq_empty_or_nonempty
  · simp [h]
  have htL := (mem_filter.mp ht).2
  have hzL : z ∈ L := htL ▸ (mem_filter.mp (mem_filter.mp ht).1).2
  let As := A.filter (fun p => p ∈ L)
  let Bs := B.filter (fun p => p ∈ L)
  have hab : Disjoint As Bs := hAB.mono (filter_subset _ _) (filter_subset _ _)
  have hza : z ∉ As := fun h => hzA (mem_filter.mp h).1
  have hzb : z ∉ Bs := fun h => hzB (mem_filter.mp h).1
  have incl : insert z (As ∪ Bs) ⊆ S.filter (fun p => p ∈ L) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_filter.mpr ⟨hz, hzL⟩
    rcases mem_union.mp hp with ha | hb
    · exact mem_filter.mpr ⟨hAS (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    · exact mem_filter.mpr ⟨hBS (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have bounded := (card_le_card incl).trans (htL ▸ line_cap cap (t.1 : Plane) (t.2 : Plane))
  rw [card_insert_of_notMem (by simp [hza, hzb]), card_union_of_disjoint hab] at bounded
  let vals (v : A × B) : Plane × Plane := (v.1.val, v.2.val)
  have pairs : Set.MapsTo vals (E : Set _) (↑(As ×ˢ Bs) : Set _) := by
    intro v hv
    have hvL := (mem_filter.mp hv).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨v.1.property, hvL ▸ left_mem_affineSpan_pair ..⟩,
      mem_filter.mpr ⟨v.2.property, hvL ▸ right_mem_affineSpan_pair ..⟩⟩
  have inj : Function.Injective vals := by
    intro v w h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have count := card_le_card_of_injOn vals pairs inj.injOn
  rw [card_product] at count
  have h := product_le_two (a := 1) (b := As.card) (c := Bs.card) (by omega)
  simp only [one_mul] at h
  exact count.trans h

private def PartialMatch (f : Plane → Plane → Prop) : Prop :=
  (∀ x y y', f x y → f x y' → y = y') ∧ (∀ x x' y, f x y → f x' y → x = x')

private lemma choose_matching {E : Type} (P : Finset E) {A B S : Finset Plane} {z : Plane}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hz : z ∈ S)
    (hAB : Disjoint A B) (hzA : z ∉ A) (hzB : z ∉ B) (cap : NonCollinearFor 5 (S : Set Plane))
    (a : E → A) (b : E → B) (X Y : E → Plane)
    (off : ∀ e ∈ P, z ∉ line[ℝ, (a e : Plane), (b e : Plane)])
    (hx : ∀ e ∈ P, X e ∈ A ∧ X e ∈ line[ℝ, z, (b e : Plane)])
    (hy : ∀ e ∈ P, Y e ∈ B ∧ Y e ∈ line[ℝ, z, (a e : Plane)]) :
    ∃ f : Plane → Plane → Prop, PartialMatch f ∧ ∃ Q ⊆ P,
      (1 / 4 : ℝ) * P.card ≤ (Q.card : ℝ) ∧
      ∀ e ∈ Q, f (a e) (Y e) ∧ f (X e) (b e) := by
  let key (t : A × B) := line[ℝ, (t.1 : Plane), (t.2 : Plane)]
  let T := univ.filter fun t : A × B => z ∈ key t
  let l (e : P) : A × B := (a e, ⟨Y e, (hy e e.property).1⟩)
  let r (e : P) : A × B := (⟨X e, (hx e e.property).1⟩, b e)
  have apart (p : A) (q : B) : (p : Plane) ≠ (q : Plane) :=
    fun h => disjoint_left.mp hAB p.property (h.symm ▸ q.property)
  have kl (e : P) : key (l e) = line[ℝ, z, (a e : Plane)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..)
      (hy e e.property).2 (apart _ _)
  have kr (e : P) : key (r e) = line[ℝ, z, (b e : Plane)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (hx e e.property).2
      (right_mem_affineSpan_pair ..) (apart _ _)
  have hlT (e : P) : l e ∈ T := mem_filter.mpr
    ⟨mem_univ _, (kl e).symm ▸ left_mem_affineSpan_pair ..⟩
  have hrT (e : P) : r e ∈ T := mem_filter.mpr
    ⟨mem_univ _, (kr e).symm ▸ left_mem_affineSpan_pair ..⟩
  have sep (e : P) : key (l e) ≠ key (r e) := by
    intro h
    have hab := (kl e).symm.trans (h.trans (kr e))
    have eq : line[ℝ, (a e : Plane), (b e : Plane)] = line[ℝ, z, (b e : Plane)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne
        (hab ▸ right_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) (apart _ _)
    exact off e e.property (eq.symm ▸ left_mem_affineSpan_pair ..)
  obtain ⟨M, hM, inj, Q, _, hQ, hits⟩ :=
    select_edges T key (pencil_fiber hAS hBS hz hAB hzA hzB cap) P.attach
      (fun e => ⟨l e, hlT e⟩) (fun e => ⟨r e, hrT e⟩) (fun e _ => sep e)
  let f (x y : Plane) : Prop := ∃ t ∈ M, (t.1 : Plane) = x ∧ (t.2 : Plane) = y
  let emb : P ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have through (t : A × B) (ht : t ∈ M) : z ∈ key t := (mem_filter.mp (hM ht)).2
  have byLeft (t : A × B) (ht : t ∈ M) : line[ℝ, z, (t.1 : Plane)] = key t :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (through t ht) (left_mem_affineSpan_pair ..)
      (fun eq => hzA (eq.symm ▸ t.1.property))
  have byRight (t : A × B) (ht : t ∈ M) : line[ℝ, z, (t.2 : Plane)] = key t :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (through t ht) (right_mem_affineSpan_pair ..)
      (fun eq => hzB (eq.symm ▸ t.2.property))
  refine ⟨f, ⟨?_, ?_⟩, Q.map emb, ?_, ?_, ?_⟩
  · rintro x y y' ⟨t, ht, rfl, rfl⟩ ⟨t', ht', hx, rfl⟩
    have eq := inj ht ht' ((byLeft t ht).symm.trans (hx ▸ byLeft t' ht'))
    rw [eq]
  · rintro x x' y ⟨t, ht, rfl, rfl⟩ ⟨t', ht', rfl, hy⟩
    have eq := inj ht ht' ((byRight t ht).symm.trans (hy ▸ byRight t' ht'))
    rw [eq]
  · intro e he
    obtain ⟨e', _, rfl⟩ := mem_map.mp he
    exact e'.property
  · simpa [card_map, card_attach] using hQ
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_map.mp he
    exact ⟨⟨l e', (hits e' he').1, rfl, rfl⟩, ⟨r e', (hits e' he').2, rfl, rfl⟩⟩


private def GeometricPosition (C : Finset Plane) : Prop :=
  ∀ p q : Plane, (C.filter fun z => z ∈ line[ℝ, p, q]).card ≤ 2

private def lineObstructions (U C : Finset Plane) : Finset Plane :=
  C ∪ (C ×ˢ C).biUnion (fun pq => U.filter fun z => z ∈ line[ℝ, pq.1, pq.2])

private lemma lineObstructions_bound {U S C : Finset Plane} (hUS : U ⊆ S)
    (cap : NonCollinearFor 5 (S : Set Plane)) :
    (lineObstructions U C).card ≤ C.card + 4 * C.card ^ 2 := by
  unfold lineObstructions
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  calc
    _ ≤ ∑ _pq ∈ C ×ˢ C, 4 := sum_le_sum fun pq _ =>
      (card_le_card (filter_subset_filter _ hUS)).trans (line_cap cap pq.1 pq.2)
    _ = 4 * C.card ^ 2 := by simp [pow_two, Nat.mul_comm]

private lemma extend_geometry {U C : Finset Plane} {z : Plane}
    (h : GeometricPosition C) (hzU : z ∈ U) (hz : z ∉ lineObstructions U C) :
    GeometricPosition (insert z C) := by
  have hn : z ∉ C := fun hzC => hz (mem_union_left _ hzC)
  intro p q
  by_cases hzL : z ∈ line[ℝ, p, q]
  · have old : (C.filter fun w => w ∈ line[ℝ, p, q]).card ≤ 1 := by
      by_contra! many
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp many
      obtain ⟨huC, huL⟩ := mem_filter.mp hu
      obtain ⟨hvC, hvL⟩ := mem_filter.mp hv
      have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL huv
      exact hz (mem_union_right _ (mem_biUnion.mpr
        ⟨(u, v), mem_product.mpr ⟨huC, hvC⟩, mem_filter.mpr ⟨hzU, eq.symm ▸ hzL⟩⟩))
    rw [filter_insert, if_pos hzL, card_insert_of_notMem (fun h' => hn (mem_filter.mp h').1)]
    omega
  · simpa [filter_insert, hzL] using h p q

/-- Each subset up to the dimension imposes one independent condition per point. -/
private def RankPosition (D : ℕ) (C : Finset Plane) : Prop :=
  ∀ T ⊆ C, T.card ≤ Module.finrank ℝ (DegreeSpace D) →
    Module.finrank ℝ (Vanish D T) + T.card ≤ Module.finrank ℝ (DegreeSpace D)

private lemma extend_rank {D : ℕ} {C : Finset Plane} {z : Plane}
    (h : RankPosition D C)
    (tests : ∀ T ⊆ C, T.card < Module.finrank ℝ (DegreeSpace D) →
      ∃ F : DegreeSpace D, F ∈ Vanish D T ∧ eval (fun i => z i) F.val ≠ 0) :
    RankPosition D (insert z C) := by
  intro T hT small
  by_cases hmem : z ∈ T
  · let T' := T.erase z
    have sub : T' ⊆ C := by
      intro w hw
      obtain ⟨hwz, hwT⟩ := mem_erase.mp hw
      exact (mem_insert.mp (hT hwT)).resolve_left hwz
    have eq : insert z T' = T := insert_erase hmem
    have cards : T'.card + 1 = T.card := card_erase_add_one hmem
    obtain ⟨F, hF, hval⟩ := tests T' sub (by omega)
    have drop := rank_drop hF hval
    rw [eq] at drop
    have prev := h T' sub (by omega)
    omega
  · exact h T (fun w hw => (mem_insert.mp (hT hw)).resolve_left (fun h' => hmem (h' ▸ hw))) small

private lemma finish_rank {D : ℕ} {C : Finset Plane} (h : RankPosition D C)
    (F : Poly) (hn : F ≠ 0) (hdeg : F.totalDegree ≤ D) :
    (C.filter fun z => eval (fun i => z i) F = 0).card < (D + 1) * (D + 2) / 2 := by
  have dim : (D + 1) * (D + 2) / 2 = Module.finrank ℝ (DegreeSpace D) := by
    have hd := twice_dimension D
    omega
  rw [dim]
  by_contra! hlarge
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hlarge
  have bound := h T (hT.trans (filter_subset _ _)) hcard.le
  have hzero : Module.finrank ℝ (Vanish D T) = 0 := by omega
  have hbot : Vanish D T = ⊥ := Submodule.finrank_eq_zero.mp hzero
  let F' : DegreeSpace D := ⟨F, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have mem : F' ∈ Vanish D T := mem_vanish.mpr fun z hz => (mem_filter.mp (hT hz)).2
  rw [hbot, Submodule.mem_bot] at mem
  exact hn (congrArg Subtype.val mem)

private lemma choose_center {I : Type} (Q : Finset I) (hQ : Q.Nonempty) (U Bad : Finset Plane)
    (W : I → Finset Plane) (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hpos : 0 < ρ * (n : ℝ))
    (hU : U.card ≤ n) (hBad : (Bad.card : ℝ) ≤ ρ * n / 2)
    (rows : ∀ e ∈ Q, W e ⊆ U) (rich : ∀ e ∈ Q, ρ * n ≤ ((W e).card : ℝ)) :
    ∃ z ∈ U \ Bad, (ρ / 2) * (Q.card : ℝ) ≤ ((Q.filter fun e => z ∈ W e).card : ℝ) := by
  let G := U \ Bad
  have enough (e : I) (he : e ∈ Q) :
      ρ * n / 2 ≤ ((G.filter fun z => z ∈ W e).card : ℝ) := by
    have incl : W e ⊆ (G.filter fun z => z ∈ W e) ∪ Bad := by
      intro z hz
      by_cases h : z ∈ Bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rows e he hz, h⟩, hz⟩)
    have hc := (card_le_card incl).trans (card_union_le _ _)
    have hc' : ((W e).card : ℝ) ≤ ((G.filter fun z => z ∈ W e).card : ℝ) + Bad.card := by
      exact_mod_cast hc
    linarith [rich e he]
  have hG : G.Nonempty := by
    obtain ⟨e, he⟩ := hQ
    have hp : (0 : ℝ) < ((G.filter fun z => z ∈ W e).card : ℝ) :=
      (half_pos hpos).trans_le (enough e he)
    exact (card_pos.mp (by exact_mod_cast hp)).mono (filter_subset _ _)
  refine average_incidence Q G hG (fun e z => z ∈ W e) (ρ / 2) fun e he => ?_
  have hn : (G.card : ℝ) ≤ n := by exact_mod_cast (card_le_card sdiff_subset).trans hU
  calc
    (ρ / 2) * G.card ≤ (ρ / 2) * n := mul_le_mul_of_nonneg_left hn (div_nonneg hρ.le (by norm_num))
    _ = ρ * n / 2 := by ring
    _ ≤ _ := enough e he


private lemma card_biUnion_bound {I : Type} (T : Finset I) (F : I → Finset Plane) (c : ℝ)
    (h : ∀ i ∈ T, ((F i).card : ℝ) ≤ c) : ((T.biUnion F).card : ℝ) ≤ T.card * c := by
  calc
    ((T.biUnion F).card : ℝ) ≤ ∑ i ∈ T, ((F i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ T, c := sum_le_sum h
    _ = _ := by simp

private lemma find_extension {E : Type} (D k n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hn : 0 < n)
    (U S C : Finset Plane) (hU : U.card ≤ n) (hUS : U ⊆ S) (hc : C.card ≤ k)
    (cap : NonCollinearFor 5 (S : Set Plane))
    (big : 4 * ((k : ℝ) + 4 * (k : ℝ) ^ 2) ≤ ρ * n)
    (sparse : ∀ F : DegreeSpace D, F ≠ 0 →
      ((U.filter fun z => eval (fun i => z i) F.val = 0).card : ℝ) <
        ρ * n / (4 * (2 : ℝ) ^ k))
    (geom : GeometricPosition C) (rank : RankPosition D C)
    (Q : Finset E) (ne : Q.Nonempty) (W : E → Finset Plane)
    (rows : ∀ e ∈ Q, W e ⊆ U) (rich : ∀ e ∈ Q, ρ * n ≤ ((W e).card : ℝ)) :
    ∃ z ∈ U, z ∉ C ∧ GeometricPosition (insert z C) ∧ RankPosition D (insert z C) ∧
      (ρ / 2) * (Q.card : ℝ) ≤ ((Q.filter fun e => z ∈ W e).card : ℝ) := by
  let δ := ρ * n / (4 * (2 : ℝ) ^ k)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  let tests := C.powerset.filter fun T => T.card < Module.finrank ℝ (DegreeSpace D)
  let test (T : Finset Plane) : DegreeSpace D :=
    if ht : T.card < Module.finrank ℝ (DegreeSpace D) then (find_test D T ht).choose else 0
  have htest (T : Finset Plane) (ht : T.card < Module.finrank ℝ (DegreeSpace D)) :
      test T ≠ 0 ∧ test T ∈ Vanish D T := by
    simpa only [test, dif_pos ht] using (find_test D T ht).choose_spec
  let zeros (T : Finset Plane) := U.filter fun z => eval (fun i => z i) (test T).val = 0
  let curves := tests.biUnion zeros
  have tests_bound : (tests.card : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (tests.card : ℝ) ≤ (C.powerset.card : ℝ) := by exact_mod_cast card_filter_le _ _
      _ = (2 : ℝ) ^ C.card := by simp
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hc
  have curves_bound : (curves.card : ℝ) ≤ ρ * n / 4 := by
    calc
      (curves.card : ℝ) ≤ (tests.card : ℝ) * δ :=
        card_biUnion_bound tests zeros δ (fun T hT => (sparse _ (htest T (mem_filter.mp hT).2).1).le)
      _ ≤ (2 : ℝ) ^ k * δ := mul_le_mul_of_nonneg_right tests_bound hδ
      _ = ρ * n / 4 := by
        have nz : (2 : ℝ) ^ k ≠ 0 := by positivity
        dsimp [δ]
        field_simp
  let lines := lineObstructions U C
  have lines_bound : (lines.card : ℝ) ≤ ρ * n / 4 := by
    have h := lineObstructions_bound (C := C) hUS cap
    have h' : (lines.card : ℝ) ≤ (C.card : ℝ) + 4 * (C.card : ℝ) ^ 2 := by exact_mod_cast h
    have hk : (C.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
    calc
      (lines.card : ℝ) ≤ (C.card : ℝ) + 4 * (C.card : ℝ) ^ 2 := h'
      _ ≤ (k : ℝ) + 4 * (k : ℝ) ^ 2 := by gcongr
      _ ≤ ρ * n / 4 := by linarith
  have bound : ((lines ∪ curves).card : ℝ) ≤ ρ * n / 2 := by
    have h : ((lines ∪ curves).card : ℝ) ≤ (lines.card : ℝ) + curves.card := by
      exact_mod_cast card_union_le lines curves
    linarith
  have hpos : 0 < ρ * (n : ℝ) := by positivity
  obtain ⟨z, hz, freq⟩ := choose_center Q ne U (lines ∪ curves) W n ρ hρ hpos hU bound rows rich
  obtain ⟨hzU, hznot⟩ := mem_sdiff.mp hz
  have hzlines : z ∉ lines := fun h => hznot (mem_union_left _ h)
  have hzC : z ∉ C := fun h => hzlines (mem_union_left _ h)
  refine ⟨z, hzU, hzC, extend_geometry geom hzU hzlines, extend_rank rank ?_, freq⟩
  intro T hT small
  have hTtest : T ∈ tests := mem_filter.mpr ⟨mem_powerset.mpr hT, small⟩
  exact ⟨test T, (htest T small).2, fun h =>
    hznot (mem_union_right _ (mem_biUnion.mpr ⟨T, hTtest, mem_filter.mpr ⟨hzU, h⟩⟩))⟩

end CenterSelection

open CenterSelection EuclideanGeometry MvPolynomial Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro E D k P U S A B a b W X Y n ρ hn hρ ne hU hUS hAS hBS hAB hUA hUB cap rows rich off hx hy big
  by_cases captured : ∃ F : Poly, F ≠ 0 ∧ F.totalDegree ≤ D ∧
      ρ * n / (4 * (2 : ℝ) ^ k) ≤ ((U.filter fun z => eval (fun i => z i) F = 0).card : ℝ)
  · exact Or.inl captured
  apply Or.inr
  have sparse (F : DegreeSpace D) (hF : F ≠ 0) :
      ((U.filter fun z => eval (fun i => z i) F.val = 0).card : ℝ) <
        ρ * n / (4 * (2 : ℝ) ^ k) := by
    apply lt_of_not_ge
    intro h
    exact captured ⟨F.val, fun hz => hF (Subtype.ext hz), (mem_restrictTotalDegree _ _ _).mp F.property, h⟩
  have build (j : ℕ) (hj : j ≤ k) :
      ∃ C ⊆ U, C.card = j ∧ GeometricPosition C ∧ RankPosition D C ∧
        ∃ f : Plane → Plane → Plane → Prop, (∀ z ∈ C, PartialMatch (f z)) ∧
          ∃ Q ⊆ P, (ρ / 32) ^ j * (P.card : ℝ) ≤ (Q.card : ℝ) ∧
            ∀ e ∈ Q, C ⊆ W e ∧ ∀ z ∈ C, f z (a e) (Y e z) ∧ f z (X e z) (b e) := by
    induction j with
    | zero =>
      refine ⟨∅, empty_subset _, rfl, ?_, ?_, fun _ _ _ => False, ?_, P, Subset.rfl, ?_, ?_⟩
      · intro p q
        simp
      · intro T hT _
        have he : T = ∅ := subset_empty.mp hT
        rw [he, card_empty, add_zero]
        exact Submodule.finrank_le _
      · simp
      · simp
      · intro e _
        simp
    | succ j ih =>
      obtain ⟨C, hCU, hc, geom, rank, f, hf, Q, hQP, dens, hits⟩ := ih (Nat.le_of_succ_le hj)
      have neQ : Q.Nonempty := by
        have hp : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast card_pos.mpr ne
        have hp' : 0 < (ρ / 32) ^ j * (P.card : ℝ) := by positivity
        exact card_pos.mp (by exact_mod_cast hp'.trans_le dens)
      have hc' : C.card ≤ k := hc.trans_le (Nat.le_of_succ_le hj)
      obtain ⟨z, hzU, hzC, geom', rank', load⟩ :=
        find_extension D k n ρ hρ hn U S C hU hUS hc' cap big sparse geom rank Q neQ W
          (fun e he => rows e (hQP he)) (fun e he => rich e (hQP he))
      let R := Q.filter fun e => z ∈ W e
      have rel (e : E) (he : e ∈ R) : e ∈ P ∧ z ∈ W e :=
        ⟨hQP (mem_filter.mp he).1, (mem_filter.mp he).2⟩
      obtain ⟨fz, hb, Q', hQR, hQ', hits'⟩ :=
        choose_matching R hAS hBS (hUS hzU) hAB
          (fun h => disjoint_left.mp hUA hzU h) (fun h => disjoint_left.mp hUB hzU h)
          cap a b (fun e => X e z) (fun e => Y e z)
          (fun e he => off e (rel e he).1 z (rel e he).2)
          (fun e he => hx e (rel e he).1 z (rel e he).2)
          (fun e he => hy e (rel e he).1 z (rel e he).2)
      let f' (w : Plane) := if w = z then fz else f w
      refine ⟨insert z C, insert_subset hzU hCU, by rw [card_insert_of_notMem hzC, hc],
        geom', rank', f', ?_, Q', hQR.trans ((filter_subset _ _).trans hQP), ?_, ?_⟩
      · intro w hw
        by_cases eq : w = z
        · simpa [f', eq] using hb
        · simpa [f', eq] using hf w ((mem_insert.mp hw).resolve_left eq)
      · have gain : (ρ / 32) * (Q.card : ℝ) ≤ (Q'.card : ℝ) := calc
          (ρ / 32) * (Q.card : ℝ) = (1 / 16 : ℝ) * (ρ / 2 * (Q.card : ℝ)) := by ring
          _ ≤ (1 / 16 : ℝ) * (R.card : ℝ) := mul_le_mul_of_nonneg_left load (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (R.card : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ _ := hQ'
        calc
          (ρ / 32) ^ (j + 1) * (P.card : ℝ) =
              (ρ / 32) * ((ρ / 32) ^ j * (P.card : ℝ)) := by rw [pow_succ]; ring
          _ ≤ (ρ / 32) * (Q.card : ℝ) := mul_le_mul_of_nonneg_left dens (by positivity)
          _ ≤ _ := gain
      · intro e he
        have heR := hQR he
        have heQ := (mem_filter.mp heR).1
        have ez := (rel e heR).2
        refine ⟨insert_subset ez (hits e heQ).1, ?_⟩
        intro w hw
        by_cases eq : w = z
        · subst w
          simpa [f'] using hits' e he
        · have hwC := (mem_insert.mp hw).resolve_left eq
          simpa [f', eq] using (hits e heQ).2 w hwC
  obtain ⟨C, hC, hc, geom, rank, f, hf, Q, hQ, dens, hits⟩ := build k le_rfl
  exact ⟨C, hC, hc, geom, finish_rank rank, f, hf, Q, hQ, dens, hits⟩
