import OMAStatements.S_mo_144917
import Mathlib.GroupTheory.CoprodI
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace OMA.S_mo_144917

namespace Counterexample

private theorem min_sum_le (a b c d e f : ℝ)
    (h₁ : min c f ≤ a) (h₂ : min e d ≤ a)
    (h₃ : min c e ≤ b) (h₄ : min f d ≤ b) :
    min (c + d) (e + f) ≤ a + b := by
  rw [min_le_iff] at h₁ h₂ h₃ h₄ ⊢
  rcases le_total a b <;> grind

/-- Pairwise lengths of common initial segments, specified before filling in the segments. -/
private structure RootedKernel (A : Type*) where
  k : A → A → ℝ
  symm : ∀ x y, k x y = k y x
  nonneg : ∀ x y, 0 ≤ k x y
  le_diag : ∀ x y, k x y ≤ k x x
  trans : ∀ x y z, min (k x y) (k y z) ≤ k x z

namespace RootedKernel

variable {A : Type*} (K : RootedKernel A)

private structure RayPoint where
  label : A
  height : ℝ
  nonneg : 0 ≤ height
  le_diag : height ≤ K.k label label

private noncomputable def meet (x y : RayPoint K) : ℝ :=
  min (min x.height y.height) (K.k x.label y.label)

private theorem meet_symm (x y : RayPoint K) : K.meet x y = K.meet y x := by
  simp [meet, min_comm, K.symm x.label y.label]

private theorem meet_self (x : RayPoint K) : K.meet x x = x.height := by
  simp [meet, min_eq_left x.le_diag]

private theorem meet_nonneg (x y : RayPoint K) : 0 ≤ K.meet x y :=
  le_min (le_min x.nonneg y.nonneg) (K.nonneg _ _)

private theorem meet_le_left (x y : RayPoint K) : K.meet x y ≤ x.height :=
  (min_le_left _ _).trans (min_le_left _ _)

private theorem meet_le_right (x y : RayPoint K) : K.meet x y ≤ y.height :=
  (K.meet_symm x y).le.trans (K.meet_le_left y x)

private theorem meet_trans (x y z : RayPoint K) :
    min (K.meet x y) (K.meet y z) ≤ K.meet x z := by
  refine le_min (le_min ?_ ?_) ?_
  · exact (min_le_left _ _).trans (K.meet_le_left _ _)
  · exact (min_le_right _ _).trans (K.meet_le_right _ _)
  · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (K.trans _ _ _)

private noncomputable def rayDist (x y : RayPoint K) :=
  x.height + y.height - 2 * K.meet x y

private noncomputable instance : PseudoMetricSpace (RayPoint K) where
  dist := K.rayDist
  dist_self x := by simp only [rayDist, K.meet_self]; ring
  dist_comm x y := by simp only [rayDist, K.meet_symm x y, add_comm x.height y.height]
  dist_triangle x y z := by
      have h := K.meet_trans x y z
      have hxy := K.meet_le_right x y
      have hyz := K.meet_le_left y z
      simp only [rayDist]
      rcases le_total (K.meet x y) (K.meet y z) with hle | hle
      · rw [min_eq_left hle] at h
        linarith
      · rw [min_eq_right hle] at h
        linarith

private abbrev Hull := SeparationQuotient (RayPoint K)

private noncomputable def ray (a : A) (s : ℝ) (hs : 0 ≤ s) (hle : s ≤ K.k a a) :
    K.Hull := SeparationQuotient.mk (⟨a, s, hs, hle⟩ : RayPoint K)

private noncomputable def vertex (a : A) : K.Hull :=
  K.ray a (K.k a a) (K.nonneg a a) le_rfl

private theorem dist_ray (a b : A) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsa : s ≤ K.k a a) (htb : t ≤ K.k b b) :
    dist (K.ray a s hs hsa) (K.ray b t ht htb) = s + t - 2 * min (min s t) (K.k a b) :=
  rfl

private theorem dist_vertex (a b : A) :
    dist (K.vertex a) (K.vertex b) = K.k a a + K.k b b - 2 * K.k a b := by
  rw [vertex, vertex, dist_ray]
  rw [min_eq_right (le_min (K.le_diag a b) ((K.symm a b).le.trans (K.le_diag b a)))]

private theorem fourPoint (w x y z : K.Hull) :
    dist w x + dist y z ≤ max (dist w y + dist x z) (dist w z + dist x y) := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk w
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
  have h : min (K.meet w y + K.meet x z) (K.meet w z + K.meet x y) ≤
      K.meet w x + K.meet y z := by
    apply min_sum_le
    · simpa only [K.meet_symm y x] using K.meet_trans w y x
    · simpa only [K.meet_symm z x] using K.meet_trans w z x
    · simpa only [K.meet_symm y w] using K.meet_trans y w z
    · simpa only [K.meet_symm y x] using K.meet_trans y x z
  change K.rayDist w x + K.rayDist y z ≤
    max (K.rayDist w y + K.rayDist x z) (K.rayDist w z + K.rayDist x y)
  rw [min_le_iff] at h
  rw [le_max_iff]
  rcases h with h | h
  · left
    dsimp [rayDist]
    linarith
  · right
    dsimp [rayDist]
    linarith

private theorem exists_between (x y : K.Hull) (r : ℝ) (hr : 0 ≤ r) (hle : r ≤ dist x y) :
    ∃ p : K.Hull, Between x p y ∧ dist x p = r := by
  obtain ⟨⟨a, s, hs, hsa⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨⟨b, t, ht, htb⟩, rfl⟩ := SeparationQuotient.surjective_mk y
  change r ≤ dist (K.ray a s hs hsa) (K.ray b t ht htb) at hle
  change ∃ p : K.Hull, Between (K.ray a s hs hsa) p (K.ray b t ht htb) ∧
    dist (K.ray a s hs hsa) p = r
  let m := min (min s t) (K.k a b)
  have hms : m ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hmt : m ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hm0 : 0 ≤ m := le_min (le_min hs ht) (K.nonneg _ _)
  rw [dist_ray] at hle
  change r ≤ s + t - 2 * m at hle
  by_cases h : r ≤ s - m
  · have hpos : 0 ≤ s - r := by linarith
    have hlu : s - r ≤ K.k a a := by linarith
    refine ⟨K.ray a (s-r) hpos hlu, ?_, ?_⟩
    · unfold Between
      rw [dist_ray, dist_ray, dist_ray]
      have heq : min (min (s - r) t) (K.k a b) = m := by
        dsimp [m] at *
        grind
      rw [heq, min_eq_right (by linarith : s-r ≤ s), min_eq_left hlu]
      change s + (s - r) - 2 * (s - r) + (s - r + t - 2 * m) = s + t - 2 * m
      ring
    · rw [dist_ray, min_eq_right (by linarith : s-r ≤ s), min_eq_left hlu]
      ring
  · let u := r - s + 2 * m
    have hu : m ≤ u := by dsimp [u]; linarith
    have hut : u ≤ t := by dsimp [u]; linarith
    have hku : u ≤ K.k b b := hut.trans htb
    have heq : min (min s u) (K.k a b) = m := by
      dsimp [u, m] at *
      grind
    refine ⟨K.ray b u (hm0.trans hu) hku, ?_, ?_⟩
    · unfold Between
      rw [dist_ray, dist_ray, dist_ray, heq, min_eq_left hut, min_eq_left hku]
      change s + u - 2 * m + (u + t - 2 * u) = s + t - 2 * m
      ring
    · rw [dist_ray, heq]
      dsimp [u]
      ring

private theorem realTree (a : A) : RealTree K.Hull :=
  ⟨⟨K.vertex a⟩, K.exists_between, K.fourPoint⟩

private theorem dist_of_between {x p y : K.Hull} (h : Between x p y) (v : K.Hull) :
    dist p v = max (dist x v - dist x p) (dist y v - dist y p) := by
  have hf := K.fourPoint x y p v
  have hx := dist_triangle x p v
  have hy := dist_triangle y p v
  rw [dist_comm y p] at hy
  unfold Between at h
  rw [← h, dist_comm y p, le_max_iff] at hf
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [le_max_iff]
    rcases hf with hf | hf
    · right
      linarith [dist_comm y p]
    · left
      linarith [dist_comm y p]
  · linarith
  · linarith [dist_comm y p]

private theorem span (o : A) (ho : K.k o o = 0) (p : K.Hull) :
    ∃ a : A, Between (K.vertex o) p (K.vertex a) := by
  obtain ⟨⟨a, s, hs, hsa⟩, rfl⟩ := SeparationQuotient.surjective_mk p
  refine ⟨a, ?_⟩
  change Between (K.vertex o) (K.ray a s hs hsa) (K.vertex a)
  have hz : K.k o a = 0 :=
    le_antisymm ((K.le_diag o a).trans ho.le) (K.nonneg _ _)
  unfold Between
  have h₁ : dist (K.vertex o) (K.ray a s hs hsa) = s := by
    rw [vertex, dist_ray, ho, hz]
    rw [min_eq_left hs, min_self]
    ring
  have h₂ : dist (K.ray a s hs hsa) (K.vertex a) = K.k a a - s := by
    rw [vertex, dist_ray, min_eq_left hsa, min_eq_left hsa]
    ring
  rw [h₁, h₂, dist_vertex, ho, hz]
  ring

private theorem dist_le_of_profile (o : A) (ho : K.k o o = 0) (p q : K.Hull) (r : ℝ)
    (h : ∀ a, dist q (K.vertex a) ≤ dist p (K.vertex a) + r) : dist p q ≤ r := by
  obtain ⟨a, hp⟩ := K.span o ho p
  rw [K.dist_of_between hp, max_le_iff]
  constructor
  · have := h o
    rw [dist_comm q (K.vertex o), dist_comm p (K.vertex o)] at this
    linarith
  · have := h a
    rw [dist_comm q (K.vertex a), dist_comm p (K.vertex a)] at this
    linarith

private theorem eq_of_profile (o : A) (ho : K.k o o = 0) {p q : K.Hull}
    (h : ∀ a, dist p (K.vertex a) = dist q (K.vertex a)) : p = q := by
  apply dist_le_zero.mp
  apply K.dist_le_of_profile o ho
  intro a
  simp [h a]

section Action

variable {G : Type*} [Group G] (L : RootedKernel G)
variable (h0 : L.k 1 1 = 0)
variable (hinv : ∀ g x y : G, dist (L.vertex (g * x)) (L.vertex (g * y)) =
    dist (L.vertex x) (L.vertex y))

include h0 hinv

private theorem exists_translate (g : G) (p : L.Hull) :
    ∃ q : L.Hull, ∀ a : G, dist q (L.vertex (g * a)) = dist p (L.vertex a) := by
  obtain ⟨b, hb⟩ := L.span 1 h0 p
  have hle : dist (L.vertex 1) p ≤ dist (L.vertex (g * 1)) (L.vertex (g * b)) := by
    rw [hinv, ← hb]
    exact le_add_of_nonneg_right dist_nonneg
  obtain ⟨q, hq, hr⟩ := L.exists_between (L.vertex (g * 1)) (L.vertex (g * b))
    (dist (L.vertex 1) p) dist_nonneg hle
  have hr' : dist (L.vertex (g * b)) q = dist (L.vertex b) p := by
    have H := hq
    unfold Between at H hb
    rw [hinv, hr, dist_comm q] at H
    rw [dist_comm p] at hb
    linarith
  refine ⟨q, fun a => ?_⟩
  rw [L.dist_of_between hq, L.dist_of_between hb, hr, hr', hinv, hinv]

private noncomputable def translate (g : G) (p : L.Hull) : L.Hull :=
  (L.exists_translate h0 hinv g p).choose

private theorem translate_profile (g : G) (p : L.Hull) (a : G) :
    dist (L.translate h0 hinv g p) (L.vertex (g * a)) = dist p (L.vertex a) :=
  (L.exists_translate h0 hinv g p).choose_spec a

private theorem translate_one (p : L.Hull) : L.translate h0 hinv 1 p = p := by
  apply L.eq_of_profile 1 h0
  intro a
  simpa using L.translate_profile h0 hinv 1 p a

private theorem translate_mul (g h : G) (p : L.Hull) :
    L.translate h0 hinv (g * h) p = L.translate h0 hinv g (L.translate h0 hinv h p) := by
  apply L.eq_of_profile 1 h0
  intro a
  obtain ⟨b, rfl⟩ : ∃ b : G, (g * h) * b = a := ⟨(g * h)⁻¹ * a, mul_inv_cancel_left (g * h) a⟩
  rw [L.translate_profile, mul_assoc, L.translate_profile, L.translate_profile]

private theorem translate_vertex (g a : G) :
    L.translate h0 hinv g (L.vertex a) = L.vertex (g * a) := by
  apply dist_eq_zero.mp
  rw [L.translate_profile, dist_self]

private theorem translate_dist (g : G) (p q : L.Hull) :
    dist (L.translate h0 hinv g p) (L.translate h0 hinv g q) = dist p q := by
  apply le_antisymm
  · apply L.dist_le_of_profile 1 h0
    intro a
    obtain ⟨b, rfl⟩ : ∃ b : G, g * b = a := ⟨g⁻¹ * a, by simp⟩
    rw [L.translate_profile, L.translate_profile]
    simpa only [dist_comm q p, add_comm (dist p q)] using dist_triangle q p (L.vertex b)
  · apply L.dist_le_of_profile 1 h0
    intro a
    rw [← L.translate_profile h0 hinv g p a, ← L.translate_profile h0 hinv g q a]
    rw [add_comm, dist_comm (L.translate h0 hinv g p) (L.translate h0 hinv g q)]
    exact dist_triangle _ _ _

private noncomputable def action : G →* (L.Hull ≃ᵢ L.Hull) where
  toFun g :=
    { toEquiv :=
        { toFun := L.translate h0 hinv g
          invFun := L.translate h0 hinv g⁻¹
          left_inv p := by rw [← L.translate_mul, inv_mul_cancel, L.translate_one]
          right_inv p := by rw [← L.translate_mul, mul_inv_cancel, L.translate_one] }
      isometry_toFun := Isometry.of_dist_eq (L.translate_dist h0 hinv g) }
  map_one' := by ext p; exact L.translate_one h0 hinv p
  map_mul' g h := by ext p; exact L.translate_mul h0 hinv g h p

private theorem action_vertex (g a : G) :
    L.action h0 hinv g (L.vertex a) = L.vertex (g * a) :=
  L.translate_vertex h0 hinv g a

end Action

end RootedKernel


open Monoid.CoprodI

private abbrev F (_ : Fin 3) := Multiplicative ℤ
private abbrev G := Monoid.CoprodI F
private abbrev W := Word F
private abbrev NW := NeWord F

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def cost (i : Fin 3) (a : F i) : ℝ :=
  if i = 0 then (padicNorm 2 (a.toAdd : ℚ) : ℝ) else if a = 1 then 0 else 1

private theorem cost_one (i : Fin 3) : cost i 1 = 0 := by
  by_cases hi : i = 0 <;> simp [cost, hi]

private theorem cost_nonneg (i : Fin 3) (a : F i) : 0 ≤ cost i a := by
  unfold cost
  split_ifs
  · exact_mod_cast padicNorm.nonneg (p := 2) (a.toAdd : ℚ)
  · exact le_rfl
  · exact zero_le_one

private theorem cost_le_one (i : Fin 3) (a : F i) : cost i a ≤ 1 := by
  unfold cost
  split_ifs
  · exact_mod_cast padicNorm.of_int (p := 2) a.toAdd
  · exact zero_le_one
  · exact le_rfl

private theorem cost_inv (i : Fin 3) (a : F i) : cost i a⁻¹ = cost i a := by
  by_cases hi : i = 0 <;> simp [cost, hi, toAdd_inv]

private theorem cost_mul (i : Fin 3) (a b : F i) :
    cost i (a * b) ≤ max (cost i a) (cost i b) := by
  by_cases hi : i = 0
  · simp only [cost, if_pos hi, toAdd_mul, Int.cast_add, ← Rat.cast_max]
    exact_mod_cast padicNorm.nonarchimedean (p := 2) (q := (a.toAdd : ℚ)) (r := (b.toAdd : ℚ))
  · by_cases ha : a = 1
    · subst a
      rw [one_mul]
      exact le_max_right _ _
    · have h₁ : cost i a = 1 := by simp [cost, hi, ha]
      rw [h₁]
      exact (cost_le_one _ _).trans (le_max_left _ _)

private noncomputable def delta (i : Fin 3) (a b : F i) : ℝ :=
  cost i (a⁻¹ * b)

private theorem delta_symm (i : Fin 3) (a b : F i) : delta i a b = delta i b a := by
  unfold delta
  calc
    cost i (a⁻¹ * b) = cost i (a⁻¹ * b)⁻¹ := (cost_inv i _).symm
    _ = cost i (b⁻¹ * a) := by rw [mul_inv_rev, inv_inv]

private theorem delta_tri (i : Fin 3) (a b c : F i) :
    delta i a c ≤ max (delta i a b) (delta i b c) := by
  have h := cost_mul i (a⁻¹ * b) (b⁻¹ * c)
  have e : (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c := by simp [mul_assoc]
  rw [e] at h
  exact h

private theorem delta_four (i : Fin 3) (w x y z : F i) :
    delta i w x + delta i y z ≤
      max (delta i w y + delta i x z) (delta i w z + delta i x y) := by
  have tri (a b c : F i) : min (-delta i a b) (-delta i b c) ≤ -delta i a c := by
    rw [min_le_iff]
    rcases le_max_iff.mp (delta_tri i a b c) with h | h
    · exact Or.inl (neg_le_neg h)
    · exact Or.inr (neg_le_neg h)
  have h : min (-delta i w y + -delta i x z) (-delta i w z + -delta i x y) ≤
      -delta i w x + -delta i y z := by
    apply min_sum_le
    · simpa only [delta_symm i y x] using tri w y x
    · simpa only [delta_symm i z x] using tri w z x
    · simpa only [delta_symm i y w] using tri y w z
    · simpa only [delta_symm i y x] using tri y x z
  rw [min_le_iff] at h
  rw [le_max_iff]
  rcases h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private noncomputable def factorMeet (i : Fin 3) (a b : F i) : ℝ :=
  (cost i a + cost i b - delta i a b) / 2

private theorem factorMeet_nonneg (i : Fin 3) (a b : F i) : 0 ≤ factorMeet i a b := by
  have h := cost_mul i a⁻¹ b
  rw [cost_inv] at h
  have hx := cost_nonneg i a
  have hy := cost_nonneg i b
  unfold factorMeet delta
  rw [le_max_iff] at h
  rcases h <;> linarith

private theorem factorMeet_le (i : Fin 3) (a b : F i) : factorMeet i a b ≤ cost i a := by
  have h := delta_tri i 1 a b
  have ha := cost_nonneg i a
  have hd := cost_nonneg i (a⁻¹ * b)
  unfold factorMeet delta at *
  simp only [inv_one, one_mul] at h
  rw [le_max_iff] at h
  rcases h <;> linarith

private theorem factorMeet_trans (i : Fin 3) (a b c : F i) :
    min (factorMeet i a b) (factorMeet i b c) ≤ factorMeet i a c := by
  have h := delta_four i 1 b a c
  unfold factorMeet
  rw [min_le_iff]
  rw [le_max_iff] at h
  simp only [delta, inv_one, one_mul] at h
  have hsym : a⁻¹ * b = (b⁻¹ * a)⁻¹ := by simp
  unfold delta
  rw [hsym, cost_inv]
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

private noncomputable def wordLength (w : W) : ℝ :=
  (w.toList.map fun a => cost a.1 a.2).sum

private noncomputable def length (g : G) : ℝ :=
  wordLength (Word.equiv g)

private theorem length_prod (w : W) : length w.prod = wordLength w :=
  congrArg wordLength (Word.equiv.apply_symm_apply w)

private theorem length_empty : length 1 = 0 := by
  rw [← Word.prod_empty (M := F), length_prod]
  rfl

private theorem length_cons {i : Fin 3} (a : F i) (u : W)
    (hu : u.fstIdx ≠ some i) (ha : a ≠ 1) :
    length (Word.cons a u hu ha).prod = cost i a + length u.prod := by
  rw [length_prod, length_prod]
  rfl

private theorem length_rcons {i : Fin 3} (p : Word.Pair F i) :
    length (Word.rcons p).prod = cost i p.head + length p.tail.prod := by
  by_cases h : p.head = 1
  · rw [Word.rcons, dif_pos h, h, cost_one, zero_add]
  · rw [Word.rcons, dif_neg h, length_cons]

private theorem length_of (i : Fin 3) (a : F i) : length (of a) = cost i a := by
  let p : Word.Pair F i := ⟨a, Word.empty, by simp [Word.fstIdx, Word.empty]⟩
  simpa [p, length_empty] using length_rcons p

private theorem length_append {i j k l : Fin 3} (u : NW i j) (v : NW k l) (h : j ≠ k) :
    length (NeWord.append u h v).prod = length u.prod + length v.prod := by
  simp [NeWord.prod, length_prod, wordLength, NeWord.toWord]

private theorem length_nwinv {i j : Fin 3} (u : NW i j) :
    length u.inv.prod = length u.prod := by
  induction u with
  | singleton a ha => simp [NeWord.inv, -map_inv, length_of, cost_inv]
  | append u h v ihu ihv =>
    simp only [NeWord.inv, length_append, ihu, ihv, add_comm]

private theorem length_inv (g : G) : length g⁻¹ = length g := by
  let w : W := Word.equiv g
  have hw : w.prod = g := Word.equiv.symm_apply_apply g
  by_cases h : w = Word.empty
  · simp [← hw, h]
  · obtain ⟨i, j, u, hu⟩ := NeWord.of_word w h
    rw [← hw, ← hu]
    exact (NeWord.inv_prod u ▸ length_nwinv u)

private theorem length_nonneg (g : G) : 0 ≤ length g := by
  unfold length wordLength
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro x ⟨a, _, rfl⟩
  exact cost_nonneg _ _

private theorem fstIdx_toWord {i j : Fin 3} (u : NW i j) :
    u.toWord.fstIdx = some i := by
  simp [Word.fstIdx, NeWord.toWord]

private theorem length_bridge {i : Fin 3} (u v : W) (hu : u.fstIdx ≠ some i)
    (hv : v.fstIdx ≠ some i) (a : F i) (ha : a ≠ 1) :
    length (u.prod⁻¹ * of a * v.prod) = length u.prod + cost i a + length v.prod := by
  let s : NW i i := NeWord.singleton a ha
  have hs : s.prod = of a := NeWord.prod_singleton _ _
  by_cases he : u = Word.empty
  · subst u
    rw [Word.prod_empty, inv_one, one_mul, length_empty, zero_add]
    have hp := length_rcons (⟨a, v, hv⟩ : Word.Pair F i)
    simpa only [Word.prod_rcons] using hp
  · obtain ⟨j, k, u', rfl⟩ := NeWord.of_word u he
    rw [fstIdx_toWord] at hu
    have hji : j ≠ i := fun h => hu (congrArg some h)
    by_cases hv' : v = Word.empty
    · subst v
      rw [Word.prod_empty, length_empty, add_zero, mul_one, ← hs]
      change length (u'.prod⁻¹ * s.prod) = length u'.prod + cost i a
      rw [← NeWord.inv_prod, ← NeWord.append_prod (hne := hji), length_append, length_nwinv,
        hs, length_of]
    · obtain ⟨l, m, v', rfl⟩ := NeWord.of_word v hv'
      rw [fstIdx_toWord] at hv
      have hil : i ≠ l := fun h => hv (congrArg some h.symm)
      rw [← hs]
      change length (u'.prod⁻¹ * s.prod * v'.prod) = length u'.prod + cost i a + length v'.prod
      rw [← NeWord.inv_prod, ← NeWord.append_prod (hne := hji),
        ← NeWord.append_prod (hne := hil), length_append, length_append, length_nwinv,
        hs, length_of]

private noncomputable def rawMeet (x y : G) : ℝ :=
  (length x + length y - length (x⁻¹ * y)) / 2

private theorem rawMeet_one (g : G) : rawMeet 1 g = 0 := by
  simp [rawMeet, length_empty]

private theorem rawMeet_self (g : G) : rawMeet g g = length g := by
  simp [rawMeet, length_empty]

private theorem rawMeet_symm (x y : G) : rawMeet x y = rawMeet y x := by
  unfold rawMeet
  rw [← length_inv (x⁻¹ * y), mul_inv_rev, inv_inv, add_comm (length x)]

private theorem rawMeet_rcons {i : Fin 3} (p q : Word.Pair F i) :
    rawMeet (Word.rcons p).prod (Word.rcons q).prod =
      if p.head = q.head then cost i p.head + rawMeet p.tail.prod q.tail.prod
      else factorMeet i p.head q.head := by
  unfold rawMeet factorMeet delta
  rw [length_rcons, length_rcons, Word.prod_rcons, Word.prod_rcons]
  have h : (of p.head * p.tail.prod)⁻¹ * (of q.head * q.tail.prod) =
      p.tail.prod⁻¹ * of (p.head⁻¹ * q.head) * q.tail.prod := by
    simp [mul_inv_rev, map_mul, mul_assoc]
  rw [h]
  split_ifs with heq
  · rw [heq, inv_mul_cancel, map_one, mul_one]
    ring
  · rw [length_bridge _ _ p.fstIdx_ne q.fstIdx_ne _ (fun he => heq (by simpa using (congrArg (p.head * ·) he).symm))]
    ring

private theorem rawMeet_nonneg (x y : G) : 0 ≤ rawMeet x y := by
  obtain ⟨w, rfl⟩ := Word.equiv.symm.surjective x
  change 0 ≤ rawMeet w.prod y
  induction w using Word.consRecOn generalizing y with
  | empty => rw [Word.prod_empty, rawMeet_one]
  | cons i a u hu ha ih =>
    let p : Word.Pair F i := ⟨a, u, hu⟩
    let q : Word.Pair F i := Word.equivPair i (Word.equiv y)
    have hq : (Word.rcons q).prod = y := by
      unfold q
      rw [← Word.equivPair_symm, Equiv.symm_apply_apply]
      exact Word.equiv.symm_apply_apply y
    have hp : Word.rcons p = Word.cons a u hu ha := by simp [Word.rcons, p, ha]
    rw [← hp, ← hq, rawMeet_rcons]
    split_ifs
    · exact add_nonneg (cost_nonneg _ _) (ih _)
    · exact factorMeet_nonneg _ _ _

private theorem rawMeet_trans (x y z : G) : min (rawMeet x y) (rawMeet y z) ≤ rawMeet x z := by
  obtain ⟨w, rfl⟩ := Word.equiv.symm.surjective x
  change min (rawMeet w.prod y) (rawMeet y z) ≤ rawMeet w.prod z
  induction w using Word.consRecOn generalizing y z with
  | empty => simp [Word.prod_empty, rawMeet_one]
  | cons i a u hu ha ih =>
    let p : Word.Pair F i := ⟨a, u, hu⟩
    let pair (g : G) : Word.Pair F i := Word.equivPair i (Word.equiv g)
    have hpair (g : G) : (Word.rcons (pair g)).prod = g := by
      unfold pair
      rw [← Word.equivPair_symm, Equiv.symm_apply_apply]
      exact Word.equiv.symm_apply_apply g
    have hp : Word.rcons p = Word.cons a u hu ha := by simp [Word.rcons, p, ha]
    conv =>
      lhs
      rw [← hp, ← hpair y, ← hpair z, rawMeet_rcons, rawMeet_rcons]
    conv =>
      rhs
      rw [← hp, ← hpair z, rawMeet_rcons]
    have htail := ih (pair y).tail.prod (pair z).tail.prod
    have hpos := rawMeet_nonneg p.tail.prod (pair z).tail.prod
    have hle := factorMeet_le i p.head (pair y).head
    have hfac := factorMeet_trans i p.head (pair y).head (pair z).head
    change min (rawMeet p.tail.prod (pair y).tail.prod)
      (rawMeet (pair y).tail.prod (pair z).tail.prod) ≤
        rawMeet p.tail.prod (pair z).tail.prod at htail
    split_ifs at * <;> simp only [min_le_iff] at * <;> grind

private noncomputable def kernel : RootedKernel G where
  k := rawMeet
  symm := rawMeet_symm
  nonneg := rawMeet_nonneg
  trans := rawMeet_trans
  le_diag x y := by
    have h := rawMeet_trans x y x
    rwa [← rawMeet_symm x y, min_self] at h

private abbrev T := kernel.Hull

private noncomputable def point : G → T := kernel.vertex

private theorem point_dist (x y : G) : dist (point x) (point y) = length (x⁻¹ * y) := by
  unfold point
  rw [kernel.dist_vertex]
  change rawMeet x x + rawMeet y y - 2 * rawMeet x y = _
  rw [rawMeet_self, rawMeet_self]
  unfold rawMeet
  ring

private theorem kernel_zero : kernel.k 1 1 = 0 := rawMeet_one 1

private theorem point_invariant (g x y : G) :
    dist (kernel.vertex (g * x)) (kernel.vertex (g * y)) =
      dist (kernel.vertex x) (kernel.vertex y) := by
  change dist (point (g * x)) (point (g * y)) = dist (point x) (point y)
  simp [point_dist, mul_inv_rev, mul_assoc]

private noncomputable def action : G →* (T ≃ᵢ T) := kernel.action kernel_zero point_invariant

private theorem action_point (g x : G) : action g (point x) = point (g * x) :=
  kernel.action_vertex kernel_zero point_invariant g x


private theorem fg : Group.FG G := by
  let a (i : Fin 3) : G := of (i := i) (Multiplicative.ofAdd (1 : ℤ))
  refine Group.fg_iff.mpr ⟨Set.range a, top_unique ?_, Set.finite_range a⟩
  intro g _
  induction g using Monoid.CoprodI.induction_on with
  | one => exact Subgroup.one_mem _
  | of i x =>
    have h : a i ∈ Subgroup.closure (Set.range a) := Subgroup.subset_closure ⟨i, rfl⟩
    convert Subgroup.zpow_mem _ h x.toAdd using 1
    rw [show a i = of (i := i) (Multiplicative.ofAdd (1 : ℤ)) from rfl, ← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp
  | mul x y hx hy => exact Subgroup.mul_mem _ (hx (Subgroup.mem_top _)) (hy (Subgroup.mem_top _))

private theorem length_of_inv_mul_ne {i j : Fin 3} (hij : i ≠ j) (a : F i) (b : F j) :
    length ((of a : G)⁻¹ * of b) = cost i a + cost j b := by
  by_cases ha : a = 1
  · simp [ha, cost_one, length_of]
  by_cases hb : b = 1
  · simp [hb, cost_one, length_of, length_inv]
  let u : NW i i := NeWord.singleton a ha
  let v : NW j j := NeWord.singleton b hb
  have hu : u.prod = of a := NeWord.prod_singleton _ _
  have hv : v.prod = of b := NeWord.prod_singleton _ _
  rw [← hu, ← hv, ← NeWord.inv_prod, ← NeWord.append_prod (hne := hij), length_append,
    length_nwinv, hu, hv, length_of, length_of]

private theorem length_of_mul_fst_ne {i : Fin 3} (a : F i) (u : W)
    (h : u.fstIdx ≠ some i) :
    length (of a * u.prod) = cost i a + length u.prod := by
  simpa only [Word.prod_rcons] using length_rcons (⟨a, u, h⟩ : Word.Pair F i)

private theorem aOne (i : Fin 3) : cost i (Multiplicative.ofAdd (1 : ℤ)) = 1 := by
  by_cases hi : i = 0
  · simp [cost, hi]
  · simp [cost, hi, show (Multiplicative.ofAdd (1 : ℤ) : F i) ≠ 1 by decide]

private abbrev gen (i : Fin 3) : G := of (i := i) (Multiplicative.ofAdd (1 : ℤ))

private theorem gen_length (i : Fin 3) : length (gen i) = 1 := by rw [length_of, aOne]

private theorem fix_factor {i : Fin 3} (m : F i) : ∃ p : T, action (of m) p = p := by
  have hL : dist (point 1) (point (gen i)) = 1 := by
    rw [point_dist, inv_one, one_mul, gen_length]
  obtain ⟨p, hp, hp₁⟩ := kernel.exists_between (point 1) (point (gen i)) (1/2)
    (by norm_num) (by rw [hL]; norm_num)
  have hp₂ : dist (point (gen i)) p = 1/2 := by
    rw [dist_comm]
    unfold Between at hp
    linarith
  have hp_le (n : F i) : dist p (point (of n)) ≤ 1/2 := by
    rw [kernel.dist_of_between hp, hp₁, hp₂, max_le_iff, point_dist, point_dist]
    simp only [inv_one, one_mul, gen, ← map_inv, ← map_mul, length_of]
    have h₁ := cost_le_one i n
    have h₂ := cost_le_one i ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * n)
    exact ⟨by linarith, by linarith⟩
  have ht : Between (point (of m)) (action (of m) p) (point (of (m * Multiplicative.ofAdd 1))) := by
    have h := hp
    unfold Between at h ⊢
    simpa only [(action (of m)).dist_eq, action_point, mul_one, map_mul] using
      (show dist (action (of m) (point 1)) (action (of m) p) +
          dist (action (of m) p) (action (of m) (point (gen i))) =
          dist (action (of m) (point 1)) (action (of m) (point (gen i))) by
        simpa only [(action (of m)).dist_eq] using h)
  have ht₁ : dist (point (of m)) (action (of m) p) = 1/2 := by
    simpa only [action_point, mul_one, (action (of m)).dist_eq] using
      (show dist (action (of m) (point 1)) (action (of m) p) = 1/2 by
        rwa [(action (of m)).dist_eq])
  have ht₂ : dist (point (of (m * Multiplicative.ofAdd 1))) (action (of m) p) = 1/2 := by
    simpa only [map_mul, action_point, (action (of m)).dist_eq, gen] using
      (show dist (action (of m) (point (gen i))) (action (of m) p) = 1/2 by
        rwa [(action (of m)).dist_eq])
  refine ⟨p, dist_le_zero.mp ?_⟩
  rw [kernel.dist_of_between ht, ht₁, ht₂, max_le_iff]
  have h₁ := hp_le m
  have h₂ := hp_le (m * Multiplicative.ofAdd 1)
  rw [dist_comm p] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

private def count (g : G) : ℕ := (Word.equiv g).toList.length

private theorem count_prod (w : W) : count w.prod = w.toList.length :=
  congrArg (fun r : W => r.toList.length) (Word.equiv.apply_symm_apply w)

private theorem count_rcons {i : Fin 3} (p : Word.Pair F i) :
    count (Word.rcons p).prod = p.tail.toList.length + if p.head = 1 then 0 else 1 := by
  rw [count_prod]
  by_cases h : p.head = 1 <;> simp [Word.rcons, h]

private theorem count_nwinv {i j : Fin 3} (u : NW i j) :
    count u.inv.prod = count u.prod := by
  induction u with
  | singleton a ha => simp [NeWord.inv, NeWord.prod, count_prod, NeWord.toWord]
  | append u h v ihu ihv =>
    simp only [NeWord.prod, count_prod, NeWord.toWord, NeWord.inv,
      NeWord.toList, List.length_append] at *
    omega

private theorem count_mul_right_same {i j : Fin 3} (u : NW i j) (a : F j) :
    count (u.prod * of a) ≤ count u.prod := by
  let p : Word.Pair F j := Word.equivPair j u.inv.toWord
  have hp : Word.rcons p = u.inv.toWord := by
    rw [← Word.equivPair_symm, Equiv.symm_apply_apply]
  have hhead : p.head ≠ 1 := by
    intro he
    have h := p.fstIdx_ne
    rw [← show Word.rcons p = p.tail by simp [Word.rcons, he], hp, fstIdx_toWord] at h
    exact h rfl
  let q : Word.Pair F j := { p with head := a⁻¹ * p.head }
  have hq : (Word.rcons q).prod = (u.prod * of a)⁻¹ := by
    rw [Word.prod_rcons, mul_inv_rev, ← map_inv, ← NeWord.inv_prod]
    have hh := congrArg Word.prod hp
    rw [Word.prod_rcons] at hh
    change of (a⁻¹ * p.head) * p.tail.prod = of a⁻¹ * u.inv.toWord.prod
    rw [← hh, map_mul, mul_assoc]
  have hcount : count (Word.rcons q).prod ≤ count (Word.rcons p).prod := by
    rw [count_rcons, count_rcons, if_neg hhead]
    change p.tail.toList.length + (if q.head = 1 then 0 else 1) ≤ p.tail.toList.length + 1
    split_ifs <;> omega
  rw [hp, hq] at hcount
  by_cases ha : a = 1
  · simp [ha]
  · let w := Word.equiv (u.prod * of a)
    have hw : w.prod = u.prod * of a := Word.equiv.symm_apply_apply _
    by_cases he : w = Word.empty
    · have hzero : count (u.prod * of a) = 0 := by rw [← hw, he, count_prod]; rfl
      rw [hzero]
      exact Nat.zero_le _
    · obtain ⟨k, l, nw, hnw⟩ := NeWord.of_word w he
      rw [← hw, ← hnw] at hcount ⊢
      change count nw.prod⁻¹ ≤ count u.inv.prod at hcount
      rw [← NeWord.inv_prod, count_nwinv, count_nwinv] at hcount
      exact hcount

private theorem cyclic_or_factor (g : G) :
    (∃ h : G, ∃ i : Fin 3, ∃ a : F i, h⁻¹ * g * h = of a) ∨
    (∃ h : G, ∃ i j : Fin 3, ∃ w : NW i j, i ≠ j ∧ h⁻¹ * g * h = w.prod) := by
  classical
  let P (n : ℕ) := ∃ h : G, count (h⁻¹ * g * h) = n
  have hP : ∃ n, P n := ⟨_, 1, rfl⟩
  obtain ⟨h, hh⟩ := Nat.find_spec hP
  have hmin (k : G) : count (h⁻¹ * g * h) ≤ count (k⁻¹ * g * k) :=
    hh.symm ▸ Nat.find_min' hP ⟨k, rfl⟩
  let v := h⁻¹ * g * h
  obtain ⟨w, hw⟩ : ∃ w : W, w.prod = v := Word.equiv.symm.surjective v
  revert hw
  induction w using Word.consRecOn with
  | empty =>
    intro hw
    exact Or.inl ⟨h, 0, 1, by simpa using hw.symm⟩
  | cons i a u hu ha _ =>
    intro hw
    by_cases he : u = Word.empty
    · left
      refine ⟨h, i, a, ?_⟩
      simpa [he] using hw.symm
    obtain ⟨j, k, t, rfl⟩ := NeWord.of_word u he
    have hi : i ≠ j := fun h => hu (by rw [fstIdx_toWord, h])
    by_cases hik : i = k
    · subst k
      have hEq : (h * of a)⁻¹ * g * (h * of a) = t.prod * of a := by
        have hw' : of a * t.prod = h⁻¹ * g * h := by simpa [v, NeWord.prod] using hw
        calc
          (h * of a)⁻¹ * g * (h * of a) =
              (of a)⁻¹ * (h⁻¹ * g * h) * of a := by simp [mul_inv_rev, mul_assoc]
          _ = t.prod * of a := by rw [← hw']; simp
      have h := hmin (h * of a)
      rw [hEq] at h
      change count v ≤ _ at h
      rw [← hw, count_prod] at h
      have hle := count_mul_right_same t a
      change count (t.prod * of a) ≤ count t.toWord.prod at hle
      rw [count_prod] at hle
      change t.toWord.toList.length + 1 ≤ _ at h
      omega
    · right
      refine ⟨h, i, k, NeWord.append (NeWord.singleton a ha) hi t, hik, ?_⟩
      rw [NeWord.append_prod, NeWord.prod_singleton]
      simpa [v, NeWord.prod] using hw.symm

private theorem length_ge_head {i j : Fin 3} (w : NW i j) :
    cost i w.head ≤ length w.prod := by
  induction w with
  | singleton a ha => simp [length_of]
  | append u h v ihu _ =>
    rw [NeWord.append_head, length_append]
    exact ihu.trans (le_add_of_nonneg_right (length_nonneg _))

private theorem head_ne_one {i j : Fin 3} (w : NW i j) : w.head ≠ 1 := by
  induction w <;> simp_all

private theorem cyclic_length {i j : Fin 3} (w : NW i j) (h : i ≠ j) : 1 ≤ length w.prod := by
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by intro he; exact h (hi.trans he.symm)
    rw [← length_nwinv w]
    have he : w.inv.head ≠ 1 := head_ne_one w.inv
    exact (show 1 = cost j w.inv.head by rw [cost, if_neg hj, if_neg he]).le.trans
      (length_ge_head w.inv)
  · exact (show 1 = cost i w.head by simp [cost, hi, head_ne_one w]).le.trans
      (length_ge_head w)

private theorem cyclic_iter {i j : Fin 3} (w : NW i j) (h : i ≠ j) (n : ℕ) :
    ∃ v : NW i j, v.prod = w.prod ^ (n + 1) ∧
      length v.prod = (n + 1 : ℕ) * length w.prod := by
  induction n with
  | zero => exact ⟨w, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hl⟩ := ih
    refine ⟨NeWord.append v h.symm w, ?_, ?_⟩
    · rw [NeWord.append_prod, hv]
      exact (pow_succ _ _).symm
    · rw [length_append, hl]
      push_cast
      ring

private theorem displacement_pow (g : G) (p : T) (n : ℕ) :
    dist p (action (g ^ n) p) ≤ n * dist p (action g p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, IsometryEquiv.mul_apply, Nat.cast_succ, add_mul, one_mul]
    apply (dist_triangle p (action (g ^ n) p) (action (g ^ n) (action g p))).trans
    rw [(action (g ^ n)).dist_eq]
    exact add_le_add_left ih _

private theorem large_cyclic {i j : Fin 3} (w : NW i j) (h : i ≠ j) (p : T) :
    1 ≤ dist p (action w.prod p) := by
  by_contra! hsmall
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt
    (2 * dist (point 1) p / (1 - dist p (action w.prod p)))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hn
  obtain ⟨v, hv, hl⟩ := cyclic_iter w h n
  have hL := cyclic_length w h
  have hg : (n + 1 : ℕ) ≤ dist (point 1) (action (w.prod ^ (n + 1)) (point 1)) := by
    rw [action_point, mul_one, point_dist, inv_one, one_mul, ← hv, hl]
    simpa using mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
  have hd := dist_triangle (point 1) p (action (w.prod ^ (n + 1)) (point 1))
  have hd' := dist_triangle p (action (w.prod ^ (n + 1)) p) (action (w.prod ^ (n + 1)) (point 1))
  rw [(action (w.prod ^ (n + 1))).dist_eq, dist_comm p (point 1)] at hd'
  have hpow := displacement_pow w.prod p (n + 1)
  push_cast at *
  nlinarith only [hn', hsmall, hg, hd, hd', hpow]

private theorem displacement_conj (g h : G) (p : T) :
    dist (action h⁻¹ p) (action (h⁻¹ * g * h) (action h⁻¹ p)) =
      dist p (action g p) := by
  rw [show h⁻¹ * g * h = h⁻¹ * (g * h) by simp [mul_assoc], map_mul,
    IsometryEquiv.mul_apply, (action h⁻¹).dist_eq]
  congr 1
  have he := congrArg (fun f : T ≃ᵢ T => f p) (show action (g * h) * action h⁻¹ = action g by
    rw [← map_mul]; simp [mul_assoc])
  exact he

private theorem zero_length_of_fixed {g : G} {p : T} (hp : action g p = p) :
    translationLength action g = 0 := by
  unfold translationLength
  have hb : BddBelow (Set.range (fun x : T => dist x (action g x))) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact dist_nonneg⟩
  have : Nonempty T := ⟨p⟩
  exact le_antisymm ((ciInf_le hb p).trans (by rw [hp, dist_self])) (le_ciInf (fun _ => dist_nonneg))

private theorem length_gap (g : G) :
    translationLength action g = 0 ∨ 1 ≤ translationLength action g := by
  rcases cyclic_or_factor g with ⟨h, i, a, he⟩ | ⟨h, i, j, w, hij, he⟩
  · obtain ⟨p, hp⟩ := fix_factor a
    left
    apply zero_length_of_fixed (p := action h p)
    apply dist_eq_zero.mp
    have hd := displacement_conj g h (action h p)
    have hh : action h⁻¹ (action h p) = p := by
      rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [he, hh, hp, dist_self] at hd
    rw [dist_comm, ← hd]
  · right
    have : Nonempty T := ⟨point 1⟩
    apply le_ciInf
    intro p
    rw [← displacement_conj g h p, he]
    exact large_cyclic w hij _

private theorem rawMeet_cons_of_fst_ne {i : Fin 3} (a : F i) (u v : W)
    (hu : u.fstIdx ≠ some i) (hv : v.fstIdx ≠ some i) (ha : a ≠ 1) :
    rawMeet (Word.cons a u hu ha).prod v.prod = 0 := by
  let p : Word.Pair F i := ⟨a, u, hu⟩
  let q : Word.Pair F i := ⟨1, v, hv⟩
  have hp : Word.rcons p = Word.cons a u hu ha := by simp [Word.rcons, p, ha]
  have hq : Word.rcons q = v := by simp [Word.rcons, q]
  rw [← hp, ← hq, rawMeet_rcons]
  simp [p, q, ha, factorMeet, delta, cost_one, cost_inv]

private theorem between_action (g : G) {x p y : T} (h : Between x p y) :
    Between (action g x) (action g p) (action g y) := by
  simpa only [Between, (action g).dist_eq] using h

private theorem minimal : Minimal action := by
  intro S hS hconv hinv
  obtain ⟨p, hp⟩ := hS
  obtain ⟨x, hx⟩ := kernel.span 1 kernel_zero p
  change Between (point 1) p (point x) at hx
  let w := Word.equiv x
  have hw : w.prod = x := Word.equiv.symm_apply_apply x
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 3, i ≠ j ∧
      w.fstIdx ≠ some i ∧ w.fstIdx ≠ some j := by
    cases w.fstIdx with
    | none => exact ⟨0, 1, by decide, by simp, by simp⟩
    | some k =>
      fin_cases k
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hspan (k : Fin 3) (hk : w.fstIdx ≠ some k) :
      Between (point 1) (action (gen k) p) (point (gen k * x)) := by
    have h₁ : Between (point (gen k)) (action (gen k) p) (point (gen k * x)) := by
      simpa only [action_point, mul_one] using between_action (gen k) hx
    have h₂ : dist (point 1) (point (gen k * x)) =
        dist (point 1) (point (gen k)) + dist (point (gen k)) (point (gen k * x)) := by
      have h := length_of_mul_fst_ne (Multiplicative.ofAdd (1 : ℤ)) w hk
      rw [hw, aOne] at h
      simp only [point_dist, inv_one, one_mul, inv_mul_cancel_left, gen_length]
      exact h
    unfold Between at *
    apply le_antisymm
    · linarith [dist_triangle (point 1) (point (gen k)) (action (gen k) p)]
    · exact dist_triangle _ _ _
  let m : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hm : m ≠ 1 := by decide
  let wi := Word.cons (i := i) m w hi hm
  let wj := Word.cons (i := j) m w hj hm
  have hwi : wi.prod = gen i * x := by simp [wi, hw, m]
  have hwj : wj.prod = gen j * x := by simp [wj, hw, m]
  have hroot : rawMeet (gen i * x) (gen j * x) = 0 := by
    rw [← hwi, ← hwj]
    apply rawMeet_cons_of_fst_ne
    simp [wj, hij.symm]
  have hdist : dist (point (gen i * x)) (point (gen j * x)) =
      dist (point 1) (point (gen i * x)) + dist (point 1) (point (gen j * x)) := by
    simp only [point, kernel.dist_vertex]
    change rawMeet _ _ + rawMeet _ _ - 2 * rawMeet (gen i * x) (gen j * x) = _
    simp only [kernel, hroot, rawMeet_one, mul_zero, zero_add, sub_zero]
  have h1 : point 1 ∈ S := by
    apply hconv (hinv (gen i) hp) (hinv (gen j) hp)
    have hxi := hspan i hi
    have hxj := hspan j hj
    unfold Between at hxi hxj ⊢
    rw [dist_comm (action (gen i) p) (point 1)]
    apply le_antisymm
    · have htri := dist_triangle (point (gen i * x)) (action (gen i) p) (point (gen j * x))
      have htri' := dist_triangle (action (gen i) p) (action (gen j) p) (point (gen j * x))
      rw [dist_comm (point (gen i * x)) (action (gen i) p)] at htri
      linarith
    · rw [← dist_comm (action (gen i) p) (point 1)]
      exact dist_triangle _ _ _
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨g, hg⟩ := kernel.span 1 kernel_zero y
  have hv : point g ∈ S := by simpa only [action_point, mul_one] using hinv g h1
  exact hconv h1 hv hg

private theorem nonabelian : Nonabelian action := by
  rintro ⟨χ, hχ⟩
  have hz (i : Fin 3) : χ (gen i) = 1 := by
    obtain ⟨p, hp⟩ := fix_factor (i := i) (Multiplicative.ofAdd (1 : ℤ))
    have hh := hχ (gen i)
    rw [zero_length_of_fixed hp, eq_comm, abs_eq_zero] at hh
    exact Multiplicative.toAdd.injective hh
  let m : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hm : m ≠ 1 := by decide
  let w : NW 1 2 :=
    NeWord.append (NeWord.singleton m hm) (by decide) (NeWord.singleton m hm)
  have hw : w.prod = gen 1 * gen 2 := by simp [w, m]
  have : Nonempty T := ⟨point 1⟩
  have hg : 1 ≤ translationLength action (gen 1 * gen 2) := by
    rw [← hw]
    exact le_ciInf (large_cyclic w (by decide))
  rw [hχ, map_mul, hz, hz, mul_one] at hg
  norm_num at hg

private theorem root_is_branch : point 1 ∈ BranchPoints T := by
  have hx (i : Fin 3) : dist (point (gen i)) (point 1) = 1 := by
    rw [dist_comm, point_dist, inv_one, one_mul, gen_length]
  have hd (i j : Fin 3) (hij : i ≠ j) : dist (point (gen i)) (point (gen j)) = 2 := by
    rw [point_dist, gen, gen, length_of_inv_mul_ne hij, aOne, aOne]
    norm_num
  have hn (i : Fin 3) : point (gen i) ≠ point 1 := by
    intro h
    simpa [h] using hx i
  refine ⟨point (gen 0), point (gen 1), point (gen 2), hn _, hn _, hn _, ?_, ?_, ?_⟩
  all_goals unfold Between
  · rw [dist_comm (point 1), hx, hx, hd _ _ (by decide)]; norm_num
  · rw [dist_comm (point 1), hx, hx, hd _ _ (by decide)]; norm_num
  · rw [dist_comm (point 1), hx, hx, hd _ _ (by decide)]; norm_num

private theorem points_near_root (ε : ℝ) (hε : 0 < ε) :
    ∃ p : T, p ∈ BranchPoints T ∧ 0 < dist p (point 1) ∧ dist p (point 1) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  let y : G := of (i := 0) (Multiplicative.ofAdd ((2 : ℤ) ^ (n+1)))
  let z := gen 0
  let δ : ℝ := (2 : ℝ)⁻¹ ^ (n+1)
  have hδ : 0 < δ := by positivity
  have hδle : δ ≤ 1 := by
    dsimp [δ]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδlt : δ < ε := by
    dsimp [δ]
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt hn
  have hpow (k : ℕ) : padicNorm 2 ((2 : ℚ) ^ k) = (2 : ℚ)⁻¹ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, padicNorm.mul, ih]
      have hh : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := padicNorm.padicNorm_p (by decide)
      rw [hh]
  have hy : dist (point 1) (point y) = δ := by
    rw [point_dist, inv_one, one_mul, length_of]
    change (padicNorm 2 (((2 : ℤ) ^ (n+1) : ℤ) : ℚ) : ℝ) = δ
    rw [Int.cast_pow]
    norm_num only [Int.cast_ofNat, hpow, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, δ]
  have hz : dist (point 1) (point z) = 1 := by
    rw [point_dist, inv_one, one_mul, gen_length]
  have hyz : dist (point y) (point z) = 1 := by
    rw [point_dist, ← map_inv, ← map_mul, length_of]
    simp only [z, gen, y, cost, ite_true, toAdd_mul, toAdd_inv,
      toAdd_ofAdd]
    have h : ¬ (2 : ℤ) ∣ -2 ^ (n + 1) + 1 := by
      rw [pow_succ]
      omega
    exact_mod_cast (padicNorm.int_eq_one_iff (p := 2) _).mpr h
  obtain ⟨p, hp, hp₀⟩ := kernel.exists_between (point 1) (point y) (δ/2)
    (by linarith) (by rw [hy]; linarith)
  have hp₁ : dist (point y) p = δ/2 := by
    have h := hp
    unfold Between at h
    rw [dist_comm p, hp₀] at h
    linarith
  have hp₂ : dist p (point z) = 1 - δ/2 := by
    rw [kernel.dist_of_between hp, hp₀, hp₁, hz, hyz, max_self]
  refine ⟨p, ⟨point 1, point y, point z, ?_, ?_, ?_, hp, ?_, ?_⟩, ?_, ?_⟩
  · exact fun h => by simpa [h] using (show 0 < dist (point 1) p by rw [hp₀]; positivity)
  · exact fun h => by simpa [h] using (show 0 < dist (point y) p by rw [hp₁]; positivity)
  · exact fun h => by simpa [h] using (show 0 < dist p (point z) by rw [hp₂]; linarith)
  · unfold Between
    rw [hp₁, hp₂, hyz]
    ring
  · unfold Between
    rw [dist_comm (point z), dist_comm p (point 1), dist_comm (point z) (point 1),
      hp₀, hp₂, hz]
    ring
  · rw [dist_comm, hp₀]; positivity
  · rw [dist_comm, hp₀]; linarith

private theorem not_discrete : ¬ IsDiscrete (BranchPoints T) := by
  intro h
  obtain ⟨U, hUo, hU⟩ := (isDiscrete_iff_forall_mem_exists_isOpen.mp h) (point 1) root_is_branch
  have hroot : point 1 ∈ U := by
    have hs : point 1 ∈ ({point 1} : Set T) := rfl
    rw [← hU] at hs
    exact hs.1
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo (point 1) hroot
  obtain ⟨p, hp, hp₀, hpε⟩ := points_near_root ε hε
  have hmem : p ∈ U ∩ BranchPoints T := ⟨hεU hpε, hp⟩
  rw [hU] at hmem
  rw [Set.mem_singleton_iff.mp hmem, dist_self] at hp₀
  exact lt_irrefl _ hp₀

end Counterexample
end OMA.S_mo_144917

open OMA.S_mo_144917.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144917.main) := by
  intro h
  let : Group.FG G := fg
  exact not_discrete ((h G T (kernel.realTree 1) action minimal nonabelian
    ⟨1, zero_lt_one, length_gap⟩).2)
