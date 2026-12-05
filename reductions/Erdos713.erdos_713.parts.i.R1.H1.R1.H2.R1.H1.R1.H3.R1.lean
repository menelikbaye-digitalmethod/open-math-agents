import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1

/-!
Two sharp classes of cores with vertices of degree at least three on both sides.

For s, a, b let B(s,a,b) be the graph made of s copies of the complete
bipartite graph with parts of sizes a and b+1, glued at one vertex of the
side of size b+1 (the root) and otherwise disjoint. Its vertices are the root,
written none, the pair vertices (i, inl j) and the private witnesses
(i, inr k) of the copy i; a pair vertex is joined to the root and to the
witnesses of its own copy.

The twin class. W(s,m) = B(s,2,m) is s copies of K(2,m+1) glued at a vertex
of the side of size m+1. H1 says ex(n, W(s,m)) ≤ (1+o(1)) (sqrt(m)/2) n^(3/2):
gluing costs nothing in the leading term. For s = 1 this is the bound of
Kővári, Sós and Turán as sharpened by Füredi. The first half of H3 is
Füredi's matching lower bound for K(2,t), New asymptotics for bipartite Turán
numbers, JCTA 75 (1996). Every J with K(2,m+1) ⊑ J ⊑ W(s,m) therefore has
ex(n,J) asymptotic to (sqrt(m)/2) n^(3/2). For s ≥ 2 and m ≥ 2 the graph
W(s,m) has a vertex of degree at least three on each side of its bipartition.

The book of K(3,3). B(s) = B(s,3,2) is s copies of K(3,3) glued at one vertex.
H2 is the bound ex(n, B(s)) ≤ (1+o(1)) n^(5/3)/2, an extension of Füredi's
upper bound for K(3,3) (An upper bound on Zarankiewicz' problem, Combin.
Probab. Comput. 5 (1996)). The second half of H3 is the lower bound
ex(n, K(3,3)) ≥ (1-o(1)) n^(5/3)/2 of Brown (On graphs that do not contain a
Thomsen graph, Canad. Math. Bull. 9 (1966)). Every J with K(3,3) ⊑ J ⊑ B(s)
has ex(n,J) asymptotic to n^(5/3)/2.

So H1 and H2 are the two upper bounds, H3 collects the two lower bounds from
the literature, and H4 is the power law for the cores in neither class.
-/

open SimpleGraph Filter Asymptotics Finset
open scoped Topology Classical

namespace E713Twin

/-- Two sided eventual bounds with every relative error give asymptotic equivalence. -/
theorem squeeze (f : ℕ → ℝ) (c α : ℝ) (hc : 0 < c)
    (up : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (1+ε)*c*(n:ℝ)^α)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε)*c*(n:ℝ)^α ≤ f n) :
    IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α) := by
  have pos : ∀ᶠ n : ℕ in atTop, 0 < c*(n:ℝ)^α := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  rw [isEquivalent_iff_tendsto_one (pos.mono fun _ h => h.ne'),Metric.tendsto_nhds]
  intro ε he
  filter_upwards [up (ε/2) (by positivity),lo (ε/2) (by positivity),pos] with n h1 h2 h3
  have h4 := mul_pos he h3
  rw [Real.dist_eq,abs_lt]
  simp only [Pi.div_apply]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ h3]
    nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ h3]
    nlinarith

end E713Twin

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-- Upper bound for s copies of K(2,m+1) glued at one vertex of the side of size m+1:
the extremal number is at most (1+o(1)) (sqrt(m)/2) n^(3/2). -/
def H1 : Prop := ∀ s m : ℕ, 1 ≤ s → 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 2 ⊕ Fin m))) =>
      ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) : ℝ) ≤
      (1+ε)*(Real.sqrt (m:ℝ)/2)*(n:ℝ)^(3/2:ℝ)

/-- Upper bound for s copies of K(3,3) glued at one vertex: the extremal number is at most
(1+o(1)) n^(5/3)/2. -/
def H2 : Prop := ∀ s : ℕ, 1 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (extremalNumber n (SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 3 ⊕ Fin 2))) =>
      ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) : ℝ) ≤
      (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ)

/-- The matching lower bounds: Füredi's for complete bipartite graphs with one side of size
two, and Brown's for K(3,3). -/
def H3 : Prop :=
    (∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*(Real.sqrt ((t:ℝ)-1)/2)*(n:ℝ)^(3/2:ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*(1/2)*(n:ℝ)^(5/3:ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))

/-- The superlinear power law for the remaining cores: those outside the class of the parent
reduction that are neither between K(2,m+1) and glued copies of it, nor between K(3,3) and
glued copies of it. -/
def H4 : Prop := ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → 5 ≤ r → 6 ≤ J.edgeFinset.card →
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J →
    ¬ Nonempty (J ≃g completeBipartiteGraph (Fin 2) (Fin 2)) →
    (∀ p : ℕ, p.Prime → p ^ 3 ≤ extremalNumber (2 * p ^ 2) J) →
    ¬ (∃ c : Fin r → Bool, (∀ x y, J.Adj x y → c x ≠ c y) ∧ (∀ v, c v = true → J.degree v ≤ 2) ∧
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ c a = false ∧ c b = false ∧
        J.Adj a u ∧ J.Adj b u ∧ J.Adj a v ∧ J.Adj b v) →
    ¬ (∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ completeBipartiteGraph (Fin 2) (Fin (m+1)) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 2 ⊕ Fin m))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) →
    ¬ (∃ s : ℕ, 1 ≤ s ∧ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 3 ⊕ Fin 2))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ)/n) atTop atTop →
    ∃ α c : ℝ, α ∈ Set.Ioo 1 2 ∧ 0<c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c*(n:ℝ)^α)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro twin book lower rest r J bip conn deg r5 e6 c4 square primes thin growth
  by_cases tw : ∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧ completeBipartiteGraph (Fin 2) (Fin (m+1)) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 2 ⊕ Fin m))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))
  · obtain ⟨s,m,s1,m1,inner,outer⟩ := tw
    have mpos : 0 < Real.sqrt (m:ℝ)/2 := by
      have : (0:ℝ) < m := by exact_mod_cast m1
      have := Real.sqrt_pos.mpr this
      positivity
    refine ⟨3/2,Real.sqrt (m:ℝ)/2,by norm_num,mpos,E713Twin.squeeze _ _ _ mpos ?_ ?_⟩
    · intro ε he
      filter_upwards [twin s m s1 m1 ε he] with n hn
      exact le_trans (by exact_mod_cast outer.extremalNumber_le) hn
    · intro ε he
      filter_upwards [lower.1 (m+1) (by omega) ε he] with n hn
      have cast : (((m+1 : ℕ) : ℝ))-1 = (m:ℝ) := by push_cast; ring
      rw [cast] at hn
      exact le_trans hn (by exact_mod_cast inner.extremalNumber_le)
  by_cases bk : ∃ s : ℕ, 1 ≤ s ∧ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ J ∧
      J ⊑ SimpleGraph.fromRel (fun (u v : Option (Fin s × (Fin 3 ⊕ Fin 2))) =>
        ∃ i j, u = some (i,Sum.inl j) ∧ (v = none ∨ ∃ k, v = some (i,Sum.inr k)))
  · obtain ⟨s,s1,inner,outer⟩ := bk
    refine ⟨5/3,1/2,by norm_num,by norm_num,E713Twin.squeeze _ _ _ (by norm_num) ?_ ?_⟩
    · intro ε he
      filter_upwards [book s s1 ε he] with n hn
      exact le_trans (by exact_mod_cast outer.extremalNumber_le) hn
    · intro ε he
      filter_upwards [lower.2 ε he] with n hn
      exact le_trans hn (by exact_mod_cast inner.extremalNumber_le)
  exact rest r J bip conn deg r5 e6 c4 square primes thin tw bk growth

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1
