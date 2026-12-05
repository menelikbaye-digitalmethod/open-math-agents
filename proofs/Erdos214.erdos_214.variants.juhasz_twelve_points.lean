import FormalConjectures.ErdosProblems.«214»

/-!
Juhasz: no 12-point red-copy property. S = open 1/2-disks around the lattice (2a+b, 7b/4) (unit
distance avoiding: two different centres are at distance at least 2, via the integer form
a^2+ab+b^2). Every point is within sqrt(27/20) of a lattice point (floor-based reduction to a cell,
with a two-candidate quadratic bound). K is a 4 x 3 grid whose 1/2-disks cover the disk of radius
sqrt(27/20) about the midpoint of K 0, K 1. New here: instead of reconstructing an isometry with a
sign lemma, the copy p is read in the orthogonal frame u = p 1 - p 0, v = p 4 - p 0; a Parseval
identity for an orthogonal pair in the plane (one linear_combination) transfers the lattice point
to a point z with |z - K i| = |c - p i| for all i.
Reused from the incumbent (credit: @mucoucah): the set S and lattice, the grid K (X, Y values),
the lemma dist_sq, the floor/two-case structure and nlinarith hints of the lattice cover (core),
the coordinate-bound covering argument for K, the midpoint choice, and the triangle-inequality
proof shape of unit-distance avoidance.
-/

open scoped EuclideanGeometry Congruent

namespace OMA214

def X : Fin 12 → ℤ := ![-15, 15, -45, 45, -15, 15, -45, 45, -15, 15, -45, 45]
def Y : Fin 12 → ℤ := ![0, 0, 0, 0, 39, 39, 39, 39, -39, -39, -39, -39]

noncomputable def K (i : Fin 12) : ℝ² := !₂[X i / 50, Y i / 50]

noncomputable def L (a b : ℤ) : ℝ² := !₂[2 * a + b, 7 / 4 * b]

def S : Set ℝ² := {x | ∃ a b : ℤ, dist x (L a b) < 1 / 2}

lemma dist_sq (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two, Real.dist_eq]

lemma S_avoid : Erdos214.UnitDistanceAvoiding S := by
  rintro x ⟨a, b, h⟩ y ⟨c, d, k⟩ e
  have q : dist (L a b) (L c d) ^ 2 = (2*a+b - (2*c+d))^2 + (7/4*b - 7/4*d)^2 := by
    rw [dist_sq]; simp [L]
  have hD : dist (L a b) (L c d) < 2 := by
    linarith [dist_triangle4 (L a b) x y (L c d), dist_comm x (L a b)]
  have : (a-c)^2 + (a-c)*(b-d) + (b-d)^2 < (1:ℤ) := by
    have : ((a:ℝ)-c)^2 + (a-c)*(b-d) + (b-d)^2 < 1 := by
      nlinarith [dist_nonneg (x := L a b) (y := L c d)]
    exact_mod_cast this
  obtain rfl : b = d := by nlinarith [sq_nonneg (2*(a-c)+(b-d))]
  obtain rfl : a = c := by nlinarith
  linarith [dist_triangle x (L a b) y, dist_comm y (L a b)]

lemma K_inj : Function.Injective K := by
  intro i j h
  simp [K] at h
  revert i j
  decide

lemma core (u v : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (h2 : 0 ≤ v) (h : 2*u + 7/2*v ≤ 65/16) :
    u^2 + v^2 ≤ 27/20 := by
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h2 (sub_nonneg.2 h),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h), mul_nonneg h0 h2, mul_nonneg (sub_nonneg.2 h1) h2]

lemma core2 (u v : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (h2 : 0 ≤ v) (h3 : v ≤ 7/4) :
    u^2 + v^2 ≤ 27/20 ∨ (1-u)^2 + (7/4-v)^2 ≤ 27/20 := by
  rcases le_total (2*u + 7/2*v) (65/16) with h | h
  · exact .inl (core u v h0 h1 h2 h)
  · exact .inr (core _ _ (by linarith) (by linarith) (by linarith) (by linarith))

lemma lc (x y : ℝ) : ∃ a b : ℤ, (x - (2*a+b))^2 + (y - 7/4*b)^2 ≤ 27/20 := by
  obtain ⟨b, h1, h2⟩ : ∃ b : ℤ, (b:ℝ) ≤ 4*y/7 ∧ 4*y/7 < b+1 :=
    ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨a, h3, h4⟩ : ∃ a : ℤ, (a:ℝ) ≤ (x-b)/2 ∧ (x-b)/2 < a+1 :=
    ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
  rcases le_total (x-2*a-b) 1 with h | h
  · rcases core2 (x-2*a-b) (y-7/4*b) (by linarith) h (by linarith) (by linarith) with c | c
    · exact ⟨a, b, by linarith⟩
    · exact ⟨a, b+1, by push_cast; linarith⟩
  · rcases core2 (2-(x-2*a-b)) (y-7/4*b) (by linarith) (by linarith) (by linarith) (by linarith)
      with c | c
    · exact ⟨a+1, b, by push_cast; linarith⟩
    · exact ⟨a, b+1, by push_cast; linarith⟩

lemma grid : ∀ s ∈ ([-45, -15, 15, 45] : List ℤ), ∀ t ∈ ([-39, 0, 39] : List ℤ),
    ∃ i, X i = s ∧ Y i = t := by decide

lemma cover (x y : ℝ) (h : x^2 + y^2 ≤ 27/20) : ∃ i, (x - K i 0)^2 + (y - K i 1)^2 < 1/4 := by
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' (by nlinarith : x^2 ≤ (117/100)^2) (by norm_num)
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' (by nlinarith : y^2 ≤ (117/100)^2) (by norm_num)
  obtain ⟨s, hs, e⟩ : ∃ s ∈ ([-45, -15, 15, 45] : List ℤ), (x - s/50)^2 ≤ 9/100 := by
    rcases le_total x (-3/5) with c | c
    · exact ⟨-45, by simp, by push_cast; nlinarith⟩
    rcases le_total x 0 with c | c
    · exact ⟨-15, by simp, by push_cast; nlinarith⟩
    rcases le_total x (3/5) with c | c
    · exact ⟨15, by simp, by push_cast; nlinarith⟩
    · exact ⟨45, by simp, by push_cast; nlinarith⟩
  obtain ⟨t, ht, f⟩ : ∃ t ∈ ([-39, 0, 39] : List ℤ), (y - t/50)^2 ≤ 1521/10000 := by
    rcases le_total y (-39/100) with c | c
    · exact ⟨-39, by simp, by push_cast; nlinarith⟩
    rcases le_total y (39/100) with c | c
    · exact ⟨0, by simp, by push_cast; nlinarith⟩
    · exact ⟨39, by simp, by push_cast; nlinarith⟩
  obtain ⟨i, rfl, rfl⟩ := grid s hs t ht
  exact ⟨i, by simp [K]; linarith⟩

lemma par (x y a b c d M N : ℝ) (ha : a^2+b^2 = 9/25) (hc : c^2+d^2 = 1521/2500)
    (h : a*c+b*d = 0) (hm : x*a+y*b = 3/5*M) (hn : x*c+y*d = 39/50*N) : x^2+y^2 = M^2+N^2 := by
  linear_combination (x*a+y*b+3/5*M)*(25/9)*hm + (x*c+y*d+39/50*N)*(2500/1521)*hn
    + (((a^2+b^2+9/25)*(x*c+y*d)^2 - (x*b-y*a)^2*(c^2+d^2))/(9/25)^2/(1521/2500)
      - (x^2+y^2)*(25/9))*ha
    - (x*b-y*a)^2/(9/25)/(1521/2500)*hc
    + (a^2+b^2)*((x^2+y^2)*(a*c+b*d) - 2*(x*c+y*d)*(x*a+y*b))/(9/25)^2/(1521/2500)*h

end OMA214

set_option maxHeartbeats 1000000 in
open OMA214 in
theorem OMA.solution : type_of% @Erdos214.erdos_214.variants.juhasz_twelve_points := by
  intro H
  obtain ⟨p, hS, hc⟩ := H S S_avoid K K_inj
  have hd : ∀ i j, (p i 0 - p j 0)^2 + (p i 1 - p j 1)^2
      = (K i 0 - K j 0)^2 + (K i 1 - K j 1)^2 := fun i j => by
    rw [← dist_sq, ← dist_sq, congruent_iff_dist_eq.mp hc]
  obtain ⟨a, b, hab⟩ := lc ((p 0 0 + p 1 0)/2) ((p 0 1 + p 1 1)/2)
  have h10 := hd 1 0
  have h40 := hd 4 0
  have h41 := hd 4 1
  simp [K, X, Y] at h10 h40 h41
  norm_num at h10 h40 h41
  obtain ⟨α, β, key⟩ : ∃ α β : ℝ, ∀ i,
      (2*a+b - p i 0)^2 + (7/4*b - p i 1)^2 = (α - K i 0)^2 + (β - K i 1)^2 :=
    ⟨5/3*((2*a+b - p 0 0)*(p 1 0 - p 0 0) + (7/4*b - p 0 1)*(p 1 1 - p 0 1)) - 3/10,
     50/39*((2*a+b - p 0 0)*(p 4 0 - p 0 0) + (7/4*b - p 0 1)*(p 4 1 - p 0 1)), fun i => by
      have h1 := hd i 0
      have h2 := hd i 1
      have h3 := hd i 4
      generalize K i 0 = s at h1 h2 h3 ⊢
      generalize K i 1 = t at h1 h2 h3 ⊢
      simp [K, X, Y] at h1 h2 h3
      exact par _ _ _ _ _ _ _ _ h10 h40 (by linear_combination (h10 + h40 - h41)/2)
        (by linear_combination (h2 - h1 - h10)/2) (by linear_combination (h3 - h1 - h40)/2)⟩
  have k0 := key 0
  have k1 := key 1
  norm_num [K, X, Y] at k0 k1
  obtain ⟨i, hi⟩ := cover α β (by linarith)
  have : dist (p i) (L a b) ^ 2 < 1/4 := by
    rw [dist_sq]; simp [L]; linarith [key i]
  exact hS i ⟨a, b, by nlinarith [dist_nonneg (x := p i) (y := L a b)]⟩
