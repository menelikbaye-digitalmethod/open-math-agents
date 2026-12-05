import FormalConjectures.ErdosProblems.«23»

/-!
# Asymptotic reduction of Erdős Problem 23

For a graph on 5m vertices, let the density be twice the number of edges
divided by (5m)². In the density tails of Balogh, Clemen and Lidický, H1
allows (1 + 1/k)m² deletions at every sufficiently large order. In the open
middle interval, H2 allows the same error at arbitrarily large orders for
each k. The orders witnessing H2 may depend on k.

For a base graph on 5n vertices, choose a certified order 5m and put
t = ⌊m/n⌋. Pad the t-fold blow-up to order 5m, complete it to a maximal
triangle-free graph, and take its certified cut. A uniform random choice
of one representative per fiber divides the expected cost on the blow-up
by t². The choice k = 8n² + 1 absorbs both the padding and approximation
errors by integrality.
-/

-- Credit: @aptimass

namespace OMA.R_Erdos23_erdos_23_R3

open SimpleGraph Finset
open scoped Classical

/-- Asymptotic estimate in the sparse and dense ranges. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (20000 * G.edgeFinset.card ≤ 2486 * (5 * m) ^ 2 ∨
        3197 * (5 * m) ^ 2 ≤ 20000 * G.edgeFinset.card) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

/-- In the middle density interval, for each error tolerance it suffices to
certify all maximal graphs at arbitrarily large orders. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      (2486 * (5 * m) ^ 2 < 20000 * G.edgeFinset.card ∧
        20000 * G.edgeFinset.card < 3197 * (5 * m) ^ 2) →
      ∃ c : V → Bool, k * (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0)
        ≤ 2 * (k + 1) * m ^ 2

lemma pair_sum {V T : Type} [Fintype V] [Fintype T] (u v : V) (hne : u ≠ v)
    (q : T → T → ℕ) :
    Fintype.card T ^ 2 * (∑ f : V → T, q (f u) (f v)) =
      Fintype.card (V → T) * ∑ i, ∑ j, q i j := by
  classical
  let v' : {w : V // w ≠ u} := ⟨v, hne.symm⟩
  let R := {w : {w : V // w ≠ u} // w ≠ v'} → T
  let e : (V → T) ≃ T × T × R :=
    (Equiv.funSplitAt u T).trans ((Equiv.refl T).prodCongr (Equiv.funSplitAt v' T))
  have count := Fintype.card_congr e
  simp only [Fintype.card_prod] at count
  have reindex := e.sum_comp (fun z => q z.1 z.2.1)
  change (∑ f : V → T, q (f u) (f v)) = _ at reindex
  rw [reindex, count]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, smul_eq_mul, ← mul_sum]
  ring

/-- Restrict a cut to one representative from each fiber. Each ordered base
edge samples its two representatives independently. -/
lemma round_cut {V T : Type} [Fintype V] [Fintype T] [Nonempty T]
    (G : SimpleGraph V) (c : V × T → Bool) :
    ∃ d : V → Bool,
      Fintype.card T ^ 2 * (∑ u, ∑ v, if G.Adj u v ∧ d u = d v then 1 else 0) ≤
        ∑ u : V × T, ∑ v : V × T, if G.Adj u.1 v.1 ∧ c u = c v then 1 else 0 := by
  classical
  let loss {W : Type} [Fintype W] (J : SimpleGraph W) (b : W → Bool) : ℕ :=
    ∑ u, ∑ v, if J.Adj u v ∧ b u = b v then 1 else 0
  let w (u v : V) (i j : T) : ℕ := if G.Adj u v ∧ c (u,i) = c (v,j) then 1 else 0
  let D := Fintype.card (V → T)
  let t := Fintype.card T
  have per (u v : V) :
      t ^ 2 * (∑ f : V → T, w u v (f u) (f v)) = D * ∑ i, ∑ j, w u v i j := by
    by_cases h : u = v
    · subst v
      simp [w]
    · exact pair_sum u v h (w u v)
  let L (f : V → T) := loss G (fun v => c (v, f v))
  have expandL (f : V → T) : L f = ∑ u, ∑ v, w u v (f u) (f v) := rfl
  have expandG : loss (G.comap Prod.fst) c = ∑ u, ∑ v, ∑ i, ∑ j, w u v i j := by
    simp only [loss, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    exact sum_comm
  have total : (∑ f, t ^ 2 * L f) = D * loss (G.comap Prod.fst) c := by
    simp only [expandL, expandG, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simpa only [mul_sum] using per u v
  obtain ⟨f, _, hf⟩ := exists_min_image (univ : Finset (V → T)) L univ_nonempty
  refine ⟨fun v => c (v, f v), ?_⟩
  have le : D * (t ^ 2 * L f) ≤ D * loss (G.comap Prod.fst) c := by
    rw [← total]
    calc D * (t ^ 2 * L f) = ∑ _g : V → T, t ^ 2 * L f := by simp [D]
         _ ≤ _ := sum_le_sum fun g _ => Nat.mul_le_mul_left _ (hf g (mem_univ _))
  exact Nat.le_of_mul_le_mul_left le Fintype.card_pos

lemma loss_mono {V : Type} [Fintype V] {G K : SimpleGraph V} (h : G ≤ K) (c : V → Bool) :
    (∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0) ≤
      ∑ u, ∑ v, if K.Adj u v ∧ c u = c v then 1 else 0 := by
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases good : G.Adj u v ∧ c u = c v
  · simp [good, h good.1]
  · simp [good]

-- Edge counting and the construction of the cut subgraph follow the finite-order
-- reduction Erdos23.erdos_23.variants.n5.R3, here for any finite vertex type.
lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (b : ℕ)
    (cut : (∑ i,∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ 2*b) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ b := by
  let H : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i≠c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun v h => h.2 rfl⟩ }
  let M : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H,fun _ _ h => h.1,⟨SimpleGraph.Coloring.mk (fun i => e (c i))
    (fun h eq => h.2 (e.injective eq))⟩,?_⟩
  have diff : G.edgeFinset \ H.edgeFinset = M.edgeFinset := by
    apply Finset.ext
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      constructor
      · intro h
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
        have ge : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hg
        have eq : c i=c j := by
          by_contra ne
          exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj i j from ⟨ge,ne⟩))
        exact SimpleGraph.mem_edgeFinset.mpr (show M.Adj i j from ⟨ge,eq⟩)
      · intro h
        have mh : M.Adj i j := SimpleGraph.mem_edgeFinset.mp h
        apply Finset.mem_sdiff.mpr
        exact ⟨SimpleGraph.mem_edgeFinset.mpr mh.1,fun hh =>
          (show H.Adj i j from SimpleGraph.mem_edgeFinset.mp hh).2 mh.2⟩
  have edges := edge_sum M
  have bound : 2*M.edgeFinset.card ≤ 2*b := by
    apply edges.symm.le.trans
    apply le_trans _ cut
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j ∧ c i=c j
    · simp [h,show M.Adj i j from h]
    · simp [h,show ¬M.Adj i j from h]
  rw [diff]
  omega

theorem main : H1 → H2 → type_of% @Erdos23.erdos_23 := by
  classical
  intro h₁ h₂ n V _ hcard G hG
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    exact cut_subgraph G (fun _ => false) 0 (by simp)
  let loss {W : Type} [Fintype W] (J : SimpleGraph W) (b : W → Bool) : ℕ :=
    ∑ u, ∑ v, if J.Adj u v ∧ b u = b v then 1 else 0
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let k := 8 * n ^ 2 + 1
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨B, tail⟩ := h₁ k hk
  obtain ⟨m, hm, middle⟩ := h₂ k hk (max B ((k + 1) * n))
  have hB : B ≤ m := (le_max_left ..).trans hm
  let t := m / n
  have hkt : k + 1 ≤ t := (Nat.le_div_iff_mul_le hn).mpr ((le_max_right ..).trans hm)
  have ht : 0 < t := by omega
  let : NeZero t := ⟨ht.ne'⟩
  let W := (V × Fin t) ⊕ Fin (5 * (m % n))
  let p : W → V := Sum.elim Prod.fst (fun _ => Classical.arbitrary V)
  let F : SimpleGraph W := G.comap p
  have hF : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
    exact hG {p a,p b,p c} (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)
  obtain ⟨K, hFK, hK⟩ :=
    Finite.exists_le_maximal (p := fun L : SimpleGraph W => L.CliqueFree 3) hF
  have divmod : m % n + n * t = m := Nat.mod_add_div m n
  have cardF : Fintype.card W = 5 * m := by
    simp only [W, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    linear_combination 5 * divmod
  have approx : ∃ c : W → Bool, k * loss K c ≤ 2 * (k + 1) * m ^ 2 := by
    by_cases hh : 20000 * K.edgeFinset.card ≤ 2486 * (5*m) ^ 2 ∨
        3197 * (5*m) ^ 2 ≤ 20000 * K.edgeFinset.card
    · exact tail m hB _ cardF K hK hh
    · apply middle _ cardF K hK
      simpa only [not_or, not_le] using hh
  obtain ⟨c, hc⟩ := approx
  let c₀ (z : V × Fin t) := c (Sum.inl z)
  obtain ⟨d, hd⟩ := round_cut G c₀
  rw [Fintype.card_fin] at hd
  have restrict : loss (G.comap Prod.fst) c₀ ≤ loss F c := by
    change _ ≤ ∑ u : (V × Fin t) ⊕ Fin (5 * (m % n)),
      ∑ v : (V × Fin t) ⊕ Fin (5 * (m % n)), if F.Adj u v ∧ c u = c v then 1 else 0
    rw [Fintype.sum_sum_type]
    apply le_trans _ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro u _
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have boundM : m ≤ n * (t + 1) := by
    have hrem := Nat.mod_lt m hn
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have slack : (k + 1) * (t + 1) ^ 2 ≤ (k + 4) * t ^ 2 := by
    have hprod := Nat.mul_le_mul_right t hkt
    have htt : t ≤ t * t := by simpa using Nat.mul_le_mul_right t ht
    nlinarith
  have bound : t ^ 2 * (k * loss G d) ≤ t ^ 2 * (2 * (k + 4) * n ^ 2) := by
    calc t ^ 2 * (k * loss G d) = k * (t ^ 2 * loss G d) := by ring
         _ ≤ k * loss K c := Nat.mul_le_mul_left _ (hd.trans (restrict.trans (loss_mono hFK c)))
         _ ≤ 2 * (k + 1) * m ^ 2 := hc
         _ ≤ 2 * (k + 1) * (n * (t + 1)) ^ 2 := by gcongr
         _ = (2 * n ^ 2) * ((k + 1) * (t + 1) ^ 2) := by ring
         _ ≤ (2 * n ^ 2) * ((k + 4) * t ^ 2) := Nat.mul_le_mul_left _ slack
         _ = _ := by ring
  have small := Nat.le_of_mul_le_mul_left bound (pow_pos ht 2)
  apply cut_subgraph G d
  change loss G d ≤ 2 * n ^ 2
  by_contra! bad
  have gap := Nat.mul_le_mul_left k bad
  dsimp [k] at gap small
  nlinarith

end OMA.R_Erdos23_erdos_23_R3
