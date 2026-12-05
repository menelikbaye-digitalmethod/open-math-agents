import Mathlib

/-!
# Smallest planar point set with genuinely different hierarchical clusterings

Source: https://mathoverflow.net/questions/159968
Credit: @strickvl

The problem asks for the least number of distinct points in the Euclidean plane for which single,
complete, average, centroid and minimum energy linkage yield pairwise different dendrograms.
For minimum energy linkage we use the formula in the question's linked table at the time of
posting: twice the mean cross-distance minus the two mean within-cluster distances. See
https://en.wikipedia.org/w/index.php?title=Hierarchical_clustering&oldid=597207577#Linkage_criteria.

A dendrogram is identified by its family of labeled clusters. Swapping children, reordering
independent merges, or changing merge heights alone does not distinguish trees. We require a
unique minimizing unordered pair at each step, so the differences are due to the linkage rules.
All five rules choose the closest two points for the first merge. We specify that pair once.
-/

namespace OMA.S_mo_159968

abbrev Point := ℝ × ℝ
abbrev Cluster (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Cluster n)

noncomputable def euclid (a b : Point) : ℝ := Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)

noncomputable def distances {n : ℕ} (p : Fin n → Point) (A B : Cluster n) : Finset ℝ :=
  (A.product B).image fun ij => euclid (p ij.1) (p ij.2)

noncomputable def meanDist {n : ℕ} (p : Fin n → Point) (A B : Cluster n) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ B, euclid (p i) (p j)) / ((A.card : ℝ) * B.card)

noncomputable def center {n : ℕ} (p : Fin n → Point) (A : Cluster n) : Point :=
  ((∑ i ∈ A, (p i).1) / A.card, (∑ i ∈ A, (p i).2) / A.card)

/-- The five linkage scores, in the order single, complete, average, centroid, minimum energy. -/
noncomputable def link {n : ℕ} (j : Fin 5) (p : Fin n → Point) (A B : Cluster n) : ℝ :=
  let D := distances p A B
  ![if h : D.Nonempty then D.min' h else 0,
    if h : D.Nonempty then D.max' h else 0,
    meanDist p A B, euclid (center p A) (center p B),
    2 * meanDist p A B - meanDist p A A - meanDist p B B] j

def initial (n : ℕ) : Family n := Finset.univ.image fun i => {i}

def merge {n : ℕ} (active : Family n) (A B : Cluster n) : Family n :=
  insert (A ∪ B) ((active.erase A).erase B)

def SamePair {α : Type*} (a b c d : α) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The unique unordered pair of distinct active clusters minimizing the linkage score. -/
def Wins {n : ℕ} (score : Cluster n → Cluster n → ℝ) (active : Family n) (A B : Cluster n) : Prop :=
  A ∈ active ∧ B ∈ active ∧ A ≠ B ∧
    ∀ C ∈ active, ∀ D ∈ active, C ≠ D → ¬ SamePair A B C D → score A B < score C D

/-- All nonsingleton clusters produced from the current partition by strict agglomerative merges. -/
inductive Builds {n : ℕ} (score : Cluster n → Cluster n → ℝ) : Family n → Family n → Prop
  | stop {active} (h : active.card ≤ 1) : Builds score active ∅
  | step {active A B nodes} (h : Wins score active A B)
      (rest : Builds score (merge active A B) nodes) : Builds score active (insert (A ∪ B) nodes)

/-- Five pairwise different labeled trees on a configuration of distinct points. -/
def Separates {n : ℕ} (p : Fin n → Point) : Prop :=
  Function.Injective p ∧ ∃ a b : Fin n, a ≠ b ∧
    (∀ i j : Fin n, i ≠ j → ¬ SamePair a b i j → euclid (p a) (p b) < euclid (p i) (p j)) ∧
    ∃ trees : Fin 5 → Family n, Function.Injective (fun j => insert {a,b} (trees j)) ∧
      ∀ j, Builds (link j p) (merge (initial n) {a} {b}) (trees j)

theorem main : IsLeast {n : ℕ | ∃ p : Fin n → Point, Separates p} 5 := by
  sorry

end OMA.S_mo_159968
