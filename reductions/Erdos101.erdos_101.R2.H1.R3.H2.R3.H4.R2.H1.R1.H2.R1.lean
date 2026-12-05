import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R1
import Mathlib
/-!
# Popular gains on rich external pencils

The two obligations count triangles only when their finite external centre is on
secants containing more than a fixed number of distinct points of the original set.
The two geometric estimates distinguish a centre lying on another four-point line from a centre lying only on its marked line.

Credits: @AlfredMelson, PR 87194 and desk note 361843, for simultaneously thinning moderate classes;
@ChristFollower873461, note 339700, for the first-moment test; @AlbertYe2, notes 278780,
279843 and 280978, for the overlap bound, pinned centre identity and an unbounded sparse
pencil; and the row-label selection in PR 78688. The rich-centre transfer uses the
injective companion of each completing third vertex. Four points on each secant imply
that a centre passing the test lies on more than R distinct secants.
-/
namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R1_H2_R1
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical


/-- Rich external centres with sole four-point line. -/
def H1 : Prop :=
  ∀ ρ:ℝ, 0<ρ → ∃ k M R D N:ℕ, ∀ S:Finset ℝ², N≤S.card →
    NonCollinearFor 5 (S:Set ℝ²) →
    ∀ T:Finset (S×S×S), ExplicitDisjoint T → ρ*(S.card:ℝ)^2≤T.card →
    (T:Set (S×S×S)).InjOn (fun e=>line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) →
    (∀e∈T,e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧
      line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]∈linesWithPointsFor 4 (S:Set ℝ²)) →
    ∀a b d:S→S→ℝˣ,
    (∀e∈T,(a e.1 e.2.2:ℝ)+(b e.2.1 e.2.2:ℝ)=1 ∧
      (a e.1 e.2.2:ℝ) • (e.1:ℝ²)+(b e.2.1 e.2.2:ℝ) • (e.2.1:ℝ²)=(e.2.2:ℝ²) ∧
      d e.1 e.2.1=b e.2.1 e.2.2/a e.1 e.2.2) →
    ∃ A⊆T, T.card≤(D+1)*A.card ∧ ∃ K:Finset ℝˣ, K.card≤k ∧ ∀v∉K, |(v:ℝ)|≠1 →
    ((univ:Finset (S×S×S)).filter (fun p=>
      ((∃z,(p.1,p.2.1,z)∈A) ∧ (∃y,(p.1,y,p.2.2)∈A) ∧ (∃x,(x,p.2.1,p.2.2)∈A)) ∧
      a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2=v ∧
      ∃o:ℝ², o∉S ∧ (p.2.1:ℝ²)-o=((v/d p.1 p.2.1:ℝˣ):ℝ) • ((p.1:ℝ²)-o) ∧
        (¬(∃ L∈linesWithPointsFor 4 (S:Set ℝ²), o∈L ∧ L≠line[ℝ,(p.1:ℝ²),(p.2.1:ℝ²)])) ∧
        4*R<(S.filter (fun t=>∃q∈S,q≠t ∧ o∈line[ℝ,t,q])).card)).card≤M*A.card

/-- Rich external centres with additional four-point line. -/
def H2 : Prop :=
  ∀ ρ:ℝ, 0<ρ → ∃ k M R D N:ℕ, ∀ S:Finset ℝ², N≤S.card →
    NonCollinearFor 5 (S:Set ℝ²) →
    ∀ T:Finset (S×S×S), ExplicitDisjoint T → ρ*(S.card:ℝ)^2≤T.card →
    (T:Set (S×S×S)).InjOn (fun e=>line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]) →
    (∀e∈T,e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧
      line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)]∈linesWithPointsFor 4 (S:Set ℝ²)) →
    ∀a b d:S→S→ℝˣ,
    (∀e∈T,(a e.1 e.2.2:ℝ)+(b e.2.1 e.2.2:ℝ)=1 ∧
      (a e.1 e.2.2:ℝ) • (e.1:ℝ²)+(b e.2.1 e.2.2:ℝ) • (e.2.1:ℝ²)=(e.2.2:ℝ²) ∧
      d e.1 e.2.1=b e.2.1 e.2.2/a e.1 e.2.2) →
    ∃ A⊆T, T.card≤(D+1)*A.card ∧ ∃ K:Finset ℝˣ, K.card≤k ∧ ∀v∉K, |(v:ℝ)|≠1 →
    ((univ:Finset (S×S×S)).filter (fun p=>
      ((∃z,(p.1,p.2.1,z)∈A) ∧ (∃y,(p.1,y,p.2.2)∈A) ∧ (∃x,(x,p.2.1,p.2.2)∈A)) ∧
      a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2=v ∧
      ∃o:ℝ², o∉S ∧ (p.2.1:ℝ²)-o=((v/d p.1 p.2.1:ℝˣ):ℝ) • ((p.1:ℝ²)-o) ∧
        ((∃ L∈linesWithPointsFor 4 (S:Set ℝ²), o∈L ∧ L≠line[ℝ,(p.1:ℝ²),(p.2.1:ℝ²)])) ∧
        4*R<(S.filter (fun t=>∃q∈S,q≠t ∧ o∈line[ℝ,t,q])).card)).card≤M*A.card

section Sampling
private theorem scalar_selection {ι : Type} [DecidableEq ι] (A : Finset ι)
    (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
    ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
      (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
      |a i * b j * c k| = 1 := by
  classical
  let near (y : ℝ) : Prop := ⌊y⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)


  let turn (x : ℝ) (f : ℝ → ℚ) (s : ℝ) : ℚ :=
    (∑ k : Fin 32, f (s + k.val / x)) / 32

  let avg (xs : List ℝ) (f : ℝ→ℚ) := xs.foldr turn f

  have turn_comm (x y : ℝ) (f : ℝ → ℚ) :
      turn x (turn y f) = turn y (turn x f) := by
    funext s
    simp only [turn, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [add_right_comm]

  have avg_turn (xs : List ℝ) (y : ℝ) (f : ℝ → ℚ) :
      avg xs (turn y f) = turn y (avg xs f) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [avg,List.foldr_cons,List.foldr_nil, ih] using turn_comm x y (avg xs f)

  have avg_const (xs : List ℝ) (q : ℚ) (s : ℝ) :
      avg xs (fun _ => q) s = q := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => simp [avg,List.foldr_cons,List.foldr_nil, turn, ih]

  have avg_mono (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t ≤ g t)
      (s : ℝ) : avg xs f s ≤ avg xs g s := by
    induction xs generalizing s with
    | nil => exact h s
    | cons x xs ih =>
      apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 32)
      exact Finset.sum_le_sum (fun _ _ => ih _)

  have avg_lt (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t < g t)
      (s : ℝ) : avg xs f s < avg xs g s := by
    induction xs generalizing s with
    | nil => exact h s
    | cons x xs ih =>
      apply div_lt_div_of_pos_right _ (by norm_num : (0:ℚ) < 32)
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ => ih _)

  have avg_sum {ι : Type} (A : Finset ι) (xs : List ℝ) (f : ι → ℝ → ℚ) (s : ℝ) :
      avg xs (fun t => ∑ i ∈ A, f i t) s = ∑ i ∈ A, avg xs (f i) s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      simp only [avg,List.foldr_cons,List.foldr_nil, turn, ih, ← Finset.sum_div]
      rw [Finset.sum_comm]

  let bad (x s : ℝ) : ℚ := by
    classical
    exact if x ≠ 0 ∧ near (s * x) then 1 else 0

  have count_grid (z : ℤ) :
      (∑ k : Fin 32, (if (z+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
    have h (a : Fin 32) :
        (∑ k : Fin 32, (if ((a.val : ℤ)+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
      revert a
      decide +kernel
    let a : Fin 32 := ⟨(z % 32).toNat, by omega⟩
    convert h a using 2 with k
    have ha : (a.val : ℤ) = z % 32 := by dsimp [a]; omega
    rw [ha, Int.emod_add_emod]

  have turn_bad (x s : ℝ) : turn x (bad x) s ≤ 1/8 := by
    classical
    by_cases hx : x = 0
    · simp [hx, turn, bad]
    · have hr (k : Fin 32) : (s + (k.val : ℝ)/x)*x = s*x + k.val := by
        rw [add_mul, div_mul_cancel₀ _ hx]
      simp only [turn, bad, hx, ne_eq, not_false_eq_true, true_and, hr, near, Int.floor_add_natCast]
      rw [count_grid]
      norm_num

  have avg_bad (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) (s : ℝ) :
      avg xs (bad x) s ≤ 1/8 := by
    induction xs generalizing s with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with e | h
      · subst y
        change turn x (avg ys (bad x)) s ≤ _
        rw [← avg_turn, ← avg_const ys (1/8) s]
        exact avg_mono ys (turn_bad x) s
      · calc
          avg (y::ys) (bad x) s ≤ turn y (fun _ => 1/8) s :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ih h _) (by norm_num)
          _ = 1/8 := by simp [turn]

  have avoid {ι : Type} [DecidableEq ι] (A : Finset ι) (x : ι → Fin 3 → ℝ) :
      ∃ θ : ℝ, ∃ G ⊆ A, A.card ≤ 2 * G.card ∧
        ∀ i ∈ G, ∀ t, x i t ≠ 0 → ¬ near (θ * x i t) := by
    classical
    let labels := (A ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => x p.1 p.2)
    let xs := labels.toList
    have hx (i) (hi : i ∈ A) (t) : x i t ∈ xs := by
      apply Finset.mem_toList.mpr
      exact Finset.mem_image.mpr ⟨(i,t), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
    let total (s : ℝ) := ∑ i ∈ A, ∑ t : Fin 3, bad (x i t) s
    have expBound : avg xs total 0 ≤ (A.card : ℚ) * (3/8) := by
      change avg xs (fun s => ∑ i ∈ A, ∑ t : Fin 3, bad (x i t) s) 0 ≤ _
      rw [avg_sum]
      calc
        _ ≤ ∑ i ∈ A, ∑ _t : Fin 3, (1/8 : ℚ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [avg_sum]
          exact Finset.sum_le_sum (fun t _ => avg_bad xs _ (hx i hi t) 0)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
    obtain ⟨θ,hθ⟩ : ∃ θ, total θ ≤ (A.card : ℚ) * (3/8) := by
      by_contra! h
      have h' := avg_lt xs h 0
      rw [avg_const] at h'
      linarith
    let good (i : ι) := ∀ t, x i t ≠ 0 → ¬ near (θ * x i t)
    let G := A.filter good
    refine ⟨θ, G, Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
    have hb (i : ι) : (if good i then 0 else 1 : ℚ) ≤ ∑ t : Fin 3, bad (x i t) θ := by
      have hn (t : Fin 3) : 0 ≤ bad (x i t) θ := by unfold bad; split <;> norm_num
      by_cases hh : good i
      · simp only [hh, if_true]
        exact Finset.sum_nonneg (fun t _ => hn t)
      · simp only [hh, if_false]
        change ¬(∀ t, x i t ≠ 0 → ¬ near (θ*x i t)) at hh
        push Not at hh
        obtain ⟨t,ht,hu⟩ := hh
        calc
          (1:ℚ) = bad (x i t) θ := by simp [bad, ht, hu]
          _ ≤ _ := Finset.single_le_sum (fun t _ => hn t) (Finset.mem_univ t)
    have hsum := Finset.sum_le_sum (s:=A) (fun i _ => hb i)
    change _ ≤ total θ at hsum
    have cover : (A.card : ℚ) = (G.card : ℚ) + ∑ i ∈ A, (if good i then 0 else 1 : ℚ) := by
      change _ = ((A.filter good).card : ℚ) + _
      rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
      calc
        (A.card : ℚ) = ∑ _i ∈ A, (1 : ℚ) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          change (1:ℚ) = (if good i then 1 else 0) + (if good i then 0 else 1)
          by_cases h : good i <;> simp only [h, if_true, if_false, zero_add, add_zero]
    have hcast : (A.card : ℚ) ≤ 2 * G.card := by linarith
    exact_mod_cast hcast





  let paletteNear (x : ℝ) : Prop :=
    ⌊x⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)

  let bin (x : ℝ) : Fin 32 :=
    ⟨(⌊x⌋ % 32).toNat, by omega⟩

  have bin_eq_mod {x y : ℝ} (h : bin x = bin y) :
      ⌊x⌋ % 32 = ⌊y⌋ % 32 := by
    have he := congrArg Fin.val h
    change (⌊x⌋ % 32).toNat = (⌊y⌋ % 32).toNat at he
    omega

  have near_differences {x y z t : ℝ} (hxy : bin x = bin y) (hzt : bin z = bin t) :
      paletteNear ((x - y) + (z - t)) := by
    have h₁ := bin_eq_mod hxy
    have h₂ := bin_eq_mod hzt
    let m : ℤ := ⌊x⌋ - ⌊y⌋ + (⌊z⌋ - ⌊t⌋)
    have hm : m % 32 = 0 := by dsimp [m]; omega
    have hlo : m - 2 ≤ ⌊(x - y) + (z - t)⌋ := by
      apply Int.le_floor.mpr
      dsimp [m]
      push_cast
      linarith [Int.floor_le x, Int.lt_floor_add_one y, Int.floor_le z, Int.lt_floor_add_one t]
    have hhi : ⌊(x - y) + (z - t)⌋ < m + 2 := by
      apply Int.floor_lt.mpr
      dsimp [m]
      push_cast
      linarith [Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one z, Int.floor_le t]
    simp only [paletteNear, Finset.mem_insert, Finset.mem_singleton]
    omega

  have best_cell {ι : Type} [DecidableEq ι] (G : Finset ι)
      (color : ι → Fin 32 × Fin 32) :
      ∃ p, G.card ≤ 1024 * (G.filter (fun i => color i = p)).card := by
    classical
    by_cases h : G.card = 0
    · exact ⟨(0,0), by omega⟩
    have hn : (Finset.univ : Finset (Fin 32 × Fin 32)).card *
        ((G.card - 1) / 1024) < G.card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := G) (f := color) (fun _ _ => Finset.mem_univ _) hn
    exact ⟨p, by omega⟩

  have mass_of_avoid {ι : Type} [DecidableEq ι] (A : Finset ι)
      (hav : ∀ x : ι → Fin 3 → ℝ, ∃ θ : ℝ, ∃ G ⊆ A, A.card ≤ 2 * G.card ∧
        ∀ i ∈ G, ∀ t, x i t ≠ 0 → ¬ (⌊θ * x i t⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)))
      (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
      ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
        (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
        |a i * b j * c k| = 1 := by
    classical
    let x : ι → Fin 3 → ℝ := fun i => ![Real.log (r₀ i), Real.log (r₁ i), Real.log (r₂ i)]
    obtain ⟨θ,G,hGA,hcards,hsafe⟩ := hav x
    let color : ι → Fin 32 × Fin 32 := fun l => (bin (θ * Real.log (a l)), bin (θ * Real.log (b l)))
    obtain ⟨p,hcell⟩ := best_cell G color
    refine ⟨G.filter (fun l => color l = p), (Finset.filter_subset _ _).trans hGA, by omega, ?_⟩
    intro i hi j hj k hk hit
    obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hpj⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, hpk⟩ := Finset.mem_filter.mp hk
    have nz (l : ι) (hl : l ∈ G) : a l ≠ 0 ∧ b l ≠ 0 ∧ c l ≠ 0 := by
      have hn := hd l (hGA hl)
      exact ⟨fun h => by simp [h] at hn, fun h => by simp [h] at hn, fun h => by simp [h] at hn⟩
    have log_prod : Real.log (a i * b j * c k) =
        Real.log (a i) + Real.log (b j) + Real.log (c k) := by
      rw [Real.log_mul (mul_ne_zero (nz i hi).1 (nz j hj).2.1) (nz k hk).2.2,
        Real.log_mul (nz i hi).1 (nz j hj).2.1]
    have diag : Real.log (a k) + Real.log (b k) + Real.log (c k) = 0 := by
      rw [← Real.log_mul (nz k hk).1 (nz k hk).2.1,
        ← Real.log_mul (mul_ne_zero (nz k hk).1 (nz k hk).2.1) (nz k hk).2.2,
        hd k (hGA hk), Real.log_one]
    have hnear : paletteNear (θ * Real.log (a i * b j * c k)) := by
      have he : θ * Real.log (a i * b j * c k) =
          (θ * Real.log (a i) - θ * Real.log (a k)) +
          (θ * Real.log (b j) - θ * Real.log (b k)) := by
        rw [log_prod]
        linear_combination θ * diag
      rw [he]
      exact near_differences (congrArg Prod.fst (hpi.trans hpk.symm))
        (congrArg Prod.snd (hpj.trans hpk.symm))
    have force (l : ι) (hl : l ∈ G) (t : Fin 3)
        (he : Real.log (a i * b j * c k) = x l t) :
        Real.log (a i * b j * c k) = 0 := by
      rw [he] at hnear ⊢
      by_contra h
      exact hsafe l hl t h hnear
    have hlog : Real.log (a i * b j * c k) = 0 := by
      rcases hit with he | he | he
      · exact force i hi 0 (by simpa [x] using congrArg Real.log he)
      · exact force j hj 1 (by simpa [x] using congrArg Real.log he)
      · exact force k hk 2 (by simpa [x] using congrArg Real.log he)
    rcases Real.log_eq_zero.mp hlog with he | he | he
    · exact ((mul_ne_zero (mul_ne_zero (nz i hi).1 (nz j hj).2.1) (nz k hk).2.2) he).elim
    · simp [he]
    · simp [he]





  have mass {ι : Type} [DecidableEq ι] (A : Finset ι)
      (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
      ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
        (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
        |a i * b j * c k| = 1 :=
    mass_of_avoid A (avoid A) a b c r₀ r₁ r₂ hd
  exact mass A a b c r₀ r₁ r₂ hd


set_option maxHeartbeats 8000000 in
private theorem uniform_sampling (ρ : ℝ) (hρ : 0<ρ) (M : ℕ) :
    ∃ η:ℝ, 0<η ∧ ∃ N:ℕ, ∀ {S V : Type} [Fintype S] [DecidableEq S],
    ∀ T : Finset (S×S×S), N≤Fintype.card S → ExplicitDisjoint T →
      ρ*(Fintype.card S:ℝ)^2≤T.card →
    ∀ (g : S×S×S→V) (u:V) (K:Finset V), (∀ e∈T, g e=u) →
      (∀ v, v∉K → v≠u → (fun (W:Finset (S×S×S)) (g:S×S×S→V) (v:V) => (univ.filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) W p ∧ g p=v)).card) T g v≤M*T.card) →
      ∃ W⊆T, η*(Fintype.card S:ℝ)^2≤W.card ∧
        ∀ v, W.card<(fun (W:Finset (S×S×S)) (g:S×S×S→V) (v:V) => (univ.filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) W p ∧ g p=v)).card) W g v → v∈insert u K := by
  classical
  let avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
    (∑ ω, f ω)/Fintype.card Ω

  have avg_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
      avg (fun i => f i+g i)=avg f+avg g := by simp [avg,sum_add_distrib,add_div]
  have avg_sub {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
      avg (fun i => f i-g i)=avg f-avg g := by simp [avg,sum_sub_distrib,sub_div]
  have avg_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
      avg (fun _ : Ω => c)=c := by simp [avg,Fintype.card_ne_zero]
  have avg_smul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
      avg (fun i => c*f i)=c*avg f := by simp only [avg,←mul_sum,mul_div_assoc]
  have avg_sum {Ω X : Type} [Fintype Ω] (S : Finset X) (f : X → Ω → ℝ) :
      avg (fun i => ∑ x ∈ S, f x i) = ∑ x ∈ S, avg (f x) := by
    dsimp only [avg]; rw [sum_comm]; simp [sum_div]
  have avg_mono {Ω : Type} [Fintype Ω] {f g : Ω→ℝ} (hf : ∀ i, f i≤g i) : avg f≤avg g := by
    dsimp only [avg]; exact div_le_div_of_nonneg_right (sum_le_sum fun i _=>hf i) (by positivity)

  let hit {E : Type} [DecidableEq E] {q : ℕ} [NeZero q]
      (s : Finset E) (ω : E→Fin q) : ℝ :=
    if ∀ x ∈ s, ω x=0 then 1 else 0

  have avg_hit {E : Type} [Fintype E] [DecidableEq E] {q : ℕ} [NeZero q] (s : Finset E) :
      avg (hit (q:=q) s) = ((q:ℝ)⁻¹)^s.card := by
    classical
    let U := (univ : Finset (E→Fin q)).filter (fun ω => ∀ x∈s, ω x=0)
    let B (x : E) : Finset (Fin q) := if x∈s then {0} else univ
    have he : U = Fintype.piFinset B := by
      ext ω
      simp only [U,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      constructor
      · intro h x
        by_cases hx:x∈s <;> simp [B,hx,h x]
      · intro h x hx
        simpa [B,hx] using h x
    have hb (x:E) : (B x).card = if x∉s then q else 1 := by
      by_cases h:x∈s <;> simp [B,h]
    have hcard : U.card = q^(Fintype.card E-s.card) := by
      rw [he,Fintype.card_piFinset]
      simp_rw [hb]
      rw [←prod_filter]
      simp [filter_not,card_sdiff_of_subset (subset_univ s)]
    have hsum : (∑ ω, hit (q:=q) s ω) = (U.card:ℝ) := by
      simp only [U,hit,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      apply sum_congr rfl
      intro ω _
      split_ifs <;> simp_all
    dsimp only [avg]
    rw [hsum,hcard]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow]
    have hpow : (q:ℝ)^(Fintype.card E-s.card)*(q:ℝ)^s.card = (q:ℝ)^(Fintype.card E) := by
      rw [←pow_add,Nat.sub_add_cancel (card_le_univ s)]
    have hq : (q:ℝ)≠0 := by exact_mod_cast (NeZero.ne q)
    field_simp
    exact hpow

  have hit_union {E : Type} [DecidableEq E] {q : ℕ} [NeZero q] (s t : Finset E) (ω : E→Fin q) :
      hit s ω * hit t ω = hit (s∪t) ω := by
    classical
    dsimp only [hit]
    simp only [mem_union,or_imp,forall_and]
    split_ifs <;> simp_all







  have centered_pair {E : Type} [Fintype E] [DecidableEq E] {q : ℕ} [NeZero q]
      (s t : Finset E) :
      let h (a : Finset E) := ((q:ℝ)⁻¹)^a.card
      avg (fun ω => (hit (q:=q) s ω-h s)*(hit t ω-h t)) = h (s∪t)-h s*h t := by
    intro h
    have he (ω : E→Fin q) :
        (hit s ω-h s)*(hit t ω-h t) =
        (hit (s∪t) ω-h s*hit t ω)-(h t*hit s ω-h s*h t) := by
      rw [←hit_union]; ring
    simp_rw [he]
    rw [avg_sub,avg_sub,avg_sub,avg_smul,avg_smul,avg_const,avg_hit,avg_hit,avg_hit]
    change h (s∪t)-h s*h t-(h t*h s-h s*h t)=_
    ring

  have block_variance {E X : Type} [Fintype E] [DecidableEq E] {q : ℕ} [NeZero q]
      (A : Finset X) (b : X→Finset E) (r : ℕ) (hr : ∀ x∈A, (b x).card=r) :
      let h := ((q:ℝ)⁻¹)^r
      avg (fun ω => ((∑ x∈A, hit (q:=q) (b x) ω) - A.card*h)^2)
        ≤ h * ∑ x∈A, ((A.filter (fun y => ¬ Disjoint (b x) (b y))).card:ℝ) := by
    classical
    intro h
    let Z (x : X) (ω : E→Fin q) := hit (b x) ω-h
    have he (ω : E→Fin q) : (∑ x∈A, hit (q:=q) (b x) ω) - A.card*h = ∑ x∈A, Z x ω := by
      simp [Z,sum_sub_distrib]
    have hq : 0 ≤ (q:ℝ)⁻¹ := by positivity
    have hu : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ q))
    have hp (x y : X) (hx : x∈A) (hy : y∈A) :
        avg (fun ω => Z x ω*Z y ω) ≤ if Disjoint (b x) (b y) then 0 else h := by
      have hh := centered_pair (q:=q) (b x) (b y)
      dsimp only at hh
      rw [hr x hx,hr y hy] at hh
      dsimp only [Z,h]
      rw [hh]
      by_cases hd : Disjoint (b x) (b y)
      · simp only [hd,if_true,card_union_of_disjoint hd,hr x hx,hr y hy,pow_add,sub_self,le_refl]
      · simp only [hd,if_false]
        have ht : r ≤ (b x∪b y).card := (hr x hx) ▸ card_le_card (subset_union_left (s₁:=b x) (s₂:=b y))
        exact (sub_le_self _ (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))).trans
          (pow_le_pow_of_le_one hq hu ht)
    simp_rw [he,pow_two,sum_mul,mul_sum,avg_sum]
    calc _ ≤ ∑ x∈A, ∑ y∈A, (if Disjoint (b x) (b y) then 0 else h) :=
           sum_le_sum fun x hx => sum_le_sum fun y hy => hp x y hx hy
         _ = _ := by
           apply sum_congr rfl
           intro x hx
           calc _ = ∑ y∈A.filter (fun y => ¬Disjoint (b x) (b y)), h := by
                      rw [sum_filter]
                      apply sum_congr rfl
                      intro y _
                      by_cases hd : Disjoint (b x) (b y) <;> simp [hd]
                _ = _ := by simp [mul_comm]







  have overlap_sum {X E V : Type} [DecidableEq X] [DecidableEq E] [DecidableEq V]
      (P : Finset X) (L : Finset V) (f : X→V) (b : X→Finset E) (d : ℕ)
      (hsize : ∀ x∈P, (b x).card≤3)
      (hdeg : ∀ e, (P.filter (fun x=>e∈b x)).card≤d) :
      let A (v : V) := P.filter (fun x=>f x=v)
      (∑ v∈L, ∑ x∈A v, ((A v).filter (fun y=>¬ Disjoint (b x) (b y))).card) ≤
        3*d*P.card := by
    classical
    intro A
    have hlocal (v : V) (x : X) (hx : x∈A v) :
        ((A v).filter (fun y=>¬ Disjoint (b x) (b y))).card ≤ 3*d := by
      let F (e : E) := P.filter (fun y=>e∈b y)
      have sub : (A v).filter (fun y=>¬ Disjoint (b x) (b y)) ⊆ (b x).biUnion F := by
        intro y hy
        obtain ⟨hy,hxy⟩ := mem_filter.mp hy
        obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hxy
        exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨(mem_filter.mp hy).1,he'⟩⟩
      calc _ ≤ ((b x).biUnion F).card := card_le_card sub
           _ ≤ ∑ e∈b x, (F e).card := card_biUnion_le
           _ ≤ ∑ _e∈b x, d := sum_le_sum fun e _=>hdeg e
           _ ≤ 3*d := by simpa using Nat.mul_le_mul_right d (hsize x (mem_filter.mp hx).1)
    have htot : ∑ v∈L, (A v).card ≤ P.card := by
      dsimp only [A]
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_le_card (filter_subset ..)
    calc _ ≤ ∑ v∈L, ∑ _x∈A v, 3*d := sum_le_sum fun v _ => sum_le_sum fun x hx=>hlocal v x hx
         _ = (∑ v∈L, (A v).card)*(3*d) := by simp [sum_mul]
         _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (3*d) htot

  let sharesPair {S : Type} (p e : S×S×S) : Prop :=
    (p.1=e.1 ∧ p.2.1=e.2.1) ∨ (p.1=e.1 ∧ p.2.2=e.2.2) ∨ (p.2.1=e.2.1 ∧ p.2.2=e.2.2)

  have match_degree {S E : Type} [Fintype S] [DecidableEq S] [DecidableEq E]
      (P : Finset (S×S×S)) (e : E) (tr : E→S×S×S) (b : (S×S×S)→Finset E)
      (hb : ∀ p∈P, ∀ k∈b p, sharesPair p (tr k)) :
      (P.filter (fun x=>e∈b x)).card ≤ 3*Fintype.card S := by
    classical
    let t := tr e
    let X := (univ:Finset S).image (fun z => (t.1,t.2.1,z))
    let Y := (univ:Finset S).image (fun y => (t.1,y,t.2.2))
    let Z := (univ:Finset S).image (fun x => (x,t.2.1,t.2.2))
    have sub : P.filter (fun x=>e∈b x) ⊆ (X∪Y)∪Z := by
      rintro ⟨x,y,z⟩ hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      rcases hb _ hx _ he with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
      · apply mem_union_left; apply mem_union_left
        exact mem_image.mpr ⟨z,mem_univ _,by simp_all [t]⟩
      · apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨y,mem_univ _,by simp_all [t]⟩
      · apply mem_union_right
        exact mem_image.mpr ⟨x,mem_univ _,by simp_all [t]⟩
    have hx : X.card≤Fintype.card S := by simpa using (card_image_le (s:=univ) (f:=fun z:S=>(t.1,t.2.1,z)))
    have hy : Y.card≤Fintype.card S := by simpa using (card_image_le (s:=univ) (f:=fun y:S=>(t.1,y,t.2.2)))
    have hz : Z.card≤Fintype.card S := by simpa using (card_image_le (s:=univ) (f:=fun x:S=>(x,t.2.1,t.2.2)))
    have h := card_le_card sub
    have h' := card_union_le (X∪Y) Z
    have h'' := card_union_le X Y
    omega

  have shadow_size {S E : Type} [Fintype S] [DecidableEq S] [Fintype E]
      (P : Finset (S×S×S)) (tr : E→S×S×S)
      (hp : ∀ p∈P, ∃ e, p.1=(tr e).1 ∧ p.2.1=(tr e).2.1) :
      P.card ≤ Fintype.card E*Fintype.card S := by
    classical
    let F (e:E) := (univ:Finset S).image (fun z => ((tr e).1,(tr e).2.1,z))
    have hs : P ⊆ univ.biUnion F := by
      rintro ⟨x,y,z⟩ h
      obtain ⟨e,hx,hy⟩ := hp _ h
      exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr ⟨z,mem_univ _,by simp_all⟩⟩
    calc _ ≤ (univ.biUnion F).card := card_le_card hs
         _ ≤ ∑ e, (F e).card := card_biUnion_le
         _ ≤ ∑ _e : E, Fintype.card S := sum_le_sum fun e _ => by
           simpa [F] using (card_image_le (s:=univ) (f:=fun z:S=>((tr e).1,(tr e).2.1,z)))
         _ = _ := by simp









  have hit_count {E X : Type} [DecidableEq E] {q : ℕ} [NeZero q]
      (A : Finset X) (b : X → Finset E) (ω : E→Fin q) :
      (∑ x∈A, hit (b x) ω) = ((A.filter (fun x => ∀ e∈b x, ω e=0)).card:ℝ) := by
    classical
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,hit]


  have extract {E X V : Type} [Fintype E] [DecidableEq E] {q : ℕ} [NeZero q]
      (L : Finset V) (A : V → Finset X) (b : X → Finset E)
      (hthree : ∀ v∈L, ∀ x∈A v, (b x).card=3)
      (H : ℝ)
      (hov : (∑ v∈L, ∑ x∈A v, ((A v).filter (fun y => ¬ Disjoint (b x) (b y))).card:ℝ) ≤ H)
      (hmid : ∀ v∈L, ((q:ℝ)⁻¹)^3*(A v).card ≤ (q:ℝ)⁻¹*(Fintype.card E)/4)
      (hsmall : 4*((q:ℝ)⁻¹*Fintype.card E) + 16*((q:ℝ)⁻¹)^3*H <
        ((q:ℝ)⁻¹*Fintype.card E)^2) :
      ∃ W : Finset E, (q:ℝ)⁻¹*Fintype.card E/2 ≤ (W.card:ℝ) ∧
        ∀ v∈L, ((A v).filter (fun x => b x ⊆ W)).card ≤ W.card := by
    classical
    let p := (q:ℝ)⁻¹
    let m := p*Fintype.card E
    let count (v : V) (ω : E → Fin q) := ∑ x∈A v, hit (b x) ω
    let sz (ω : E → Fin q) := ∑ e:E, hit {e} ω
    let U (ω : E → Fin q) := 4*(sz ω-m)^2 + 16*∑ v∈L, (count v ω-(A v).card*p^3)^2
    have hvar : avg (fun ω => (sz ω-m)^2) ≤ m := by
      have h := block_variance (q:=q) (univ:Finset E) (fun e => {e}) 1 (by simp)
      have hc (x:E) : ((univ:Finset E).filter (fun y => x=y)).card=1 := by
        rw [show (univ:Finset E).filter (fun y=>x=y)={x} by ext y; simp [eq_comm]]
        simp
      simpa [sz,m,p,mul_comm,hc] using h
    have ht : avg (fun ω => ∑ v∈L, (count v ω-(A v).card*p^3)^2) ≤ p^3*H := by
      rw [avg_sum]
      calc _ ≤ ∑ v∈L, p^3*∑ x∈A v, (((A v).filter (fun y => ¬ Disjoint (b x) (b y))).card:ℝ) :=
             sum_le_sum fun v hv => block_variance (q:=q) (A v) b 3 (hthree v hv)
           _ = p^3*(∑ v∈L, ∑ x∈A v, (((A v).filter (fun y => ¬ Disjoint (b x) (b y))).card:ℝ)) := by rw [mul_sum]
           _ ≤ _ := mul_le_mul_of_nonneg_left hov (by dsimp [p]; positivity)
    have hmean : avg U < m^2 := by
      dsimp only [U]
      rw [avg_add,avg_smul,avg_smul]
      change 4*m + 16*p^3*H < m^2 at hsmall
      linarith
    obtain ⟨ω,hω⟩ : ∃ ω, U ω < m^2 := by
      by_contra! hn
      have hh := avg_mono (f:=fun _ : E→Fin q => m^2) (g:=U) hn
      rw [avg_const] at hh
      linarith
    let W : Finset E := univ.filter (fun e => ω e=0)
    have he : sz ω = (W.card:ℝ) := by
      simpa [sz,W] using hit_count (univ:Finset E) (fun e=>{e}) ω
    have hmass : m/2 ≤ sz ω := by
      dsimp only [U] at hω
      have hnn : 0 ≤ ∑ v∈L, (count v ω-(A v).card*p^3)^2 := by positivity
      have hm : 0 ≤ m := by dsimp [m,p]; positivity
      by_contra! hbad
      have h0 : 0 ≤ m-2*sz ω := by linarith
      have h1 : 0 ≤ 3*m-2*sz ω := by linarith
      nlinarith [mul_nonneg h0 h1]
    refine ⟨W,?_,?_⟩
    · change m/2 ≤ (W.card:ℝ)
      rwa [←he]
    · intro v hv
      have hz : count v ω = (((A v).filter (fun x => b x ⊆ W)).card:ℝ) := by
        have hw (x : X) : b x ⊆ W ↔ ∀ e∈b x, ω e=0 := by
          constructor
          · intro h e he
            exact (mem_filter.mp (h he)).2
          · intro h e he
            exact mem_filter.mpr ⟨mem_univ _,h e he⟩
        have hf : (A v).filter (fun x => b x ⊆ W) = (A v).filter (fun x => ∀ e∈b x, ω e=0) := by
          ext x
          simp only [mem_filter,hw]
        rw [hf]
        calc count v ω = ∑ x∈A v, hit (b x) ω := rfl
             _ = _ := by
               rw [hit_count]
               congr 2
               ext x
               simp only [mem_filter]
      suffices count v ω ≤ sz ω by exact_mod_cast (hz ▸ he ▸ this)
      have hsingle : (count v ω-(A v).card*p^3)^2 ≤ ∑ u∈L, (count u ω-(A u).card*p^3)^2 :=
        single_le_sum (f:=fun u=> (count u ω-(A u).card*p^3)^2) (fun u _ => sq_nonneg _) hv
      have hh : (A v).card*p^3 ≤ m/4 := by simpa [p,m,mul_comm] using hmid v hv
      have hm : 0 ≤ m := by dsimp [m,p]; positivity
      dsimp only [U] at hω
      by_contra! hc
      have hpos : 0 ≤ 4*(count v ω-(A v).card*p^3)-m := by linarith
      have hpos' : 0 ≤ 4*(count v ω-(A v).card*p^3)+m := by linarith
      nlinarith [mul_nonneg hpos hpos',sq_nonneg (sz ω-m)]







  let shadow {S E : Type} (W : Finset E) (tr : E→S×S×S) (p : S×S×S) : Prop :=
    (∃ e∈W, (tr e).1=p.1 ∧ (tr e).2.1=p.2.1) ∧
    (∃ e∈W, (tr e).1=p.1 ∧ (tr e).2.2=p.2.2) ∧
    (∃ e∈W, (tr e).2.1=p.2.1 ∧ (tr e).2.2=p.2.2)

  have triple_ext {S : Type} {x y : S×S×S}
      (h1 : x.1=y.1) (h2 : x.2.1=y.2.1) (h3 : x.2.2=y.2.2) : x=y :=
    Prod.ext h1 (Prod.ext h2 h3)

  have certificate {S E : Type} [Fintype E] [DecidableEq E] [DecidableEq S]
      (tr : E→S×S×S)
      (hxy : ∀ {e f}, (tr e).1=(tr f).1 → (tr e).2.1=(tr f).2.1 → e=f)
      (hxz : ∀ {e f}, (tr e).1=(tr f).1 → (tr e).2.2=(tr f).2.2 → e=f)
      (hyz : ∀ {e f}, (tr e).2.1=(tr f).2.1 → (tr e).2.2=(tr f).2.2 → e=f)
      (p : S×S×S) (hp : shadow univ tr p) (hn : ∀ e, tr e≠p) :
      let b := univ.filter (fun e => sharesPair p (tr e))
      b.card=3 ∧ ∀ W : Finset E, shadow W tr p ↔ b ⊆ W := by
    classical
    intro b
    obtain ⟨⟨i,_,hi1,hi2⟩,⟨j,_,hj1,hj3⟩,⟨k,_,hk2,hk3⟩⟩ := hp
    have hi : i≠j := by rintro rfl; exact hn i (triple_ext hi1 hi2 hj3)
    have hj : i≠k := by rintro rfl; exact hn i (triple_ext hi1 hi2 hk3)
    have hk : j≠k := by rintro rfl; exact hn j (triple_ext hj1 hk2 hj3)
    have he : b={i,j,k} := by
      ext e
      change e ∈ (univ.filter (fun a => sharesPair p (tr a))) ↔ e∈({i,j,k}:Finset E)
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · rintro (⟨h1,h2⟩|⟨h1,h3⟩|⟨h2,h3⟩)
        · exact Or.inl (hxy (h1.symm.trans hi1.symm) (h2.symm.trans hi2.symm))
        · exact Or.inr (Or.inl (hxz (h1.symm.trans hj1.symm) (h3.symm.trans hj3.symm)))
        · exact Or.inr (Or.inr (hyz (h2.symm.trans hk2.symm) (h3.symm.trans hk3.symm)))
      · rintro (rfl|rfl|rfl)
        · exact Or.inl ⟨hi1.symm,hi2.symm⟩
        · exact Or.inr (Or.inl ⟨hj1.symm,hj3.symm⟩)
        · exact Or.inr (Or.inr ⟨hk2.symm,hk3.symm⟩)
    rw [he]
    constructor
    · simp [hi,hj,hk]
    · intro W
      constructor
      · rintro ⟨⟨i',hi',j1,j2⟩,⟨j',hj',k1,k3⟩,⟨k',hk',l2,l3⟩⟩
        have h₁ := hxy (j1.trans hi1.symm) (j2.trans hi2.symm)
        have h₂ := hxz (k1.trans hj1.symm) (k3.trans hj3.symm)
        have h₃ := hyz (l2.trans hk2.symm) (l3.trans hk3.symm)
        simpa only [insert_subset_iff,singleton_subset_iff] using
          And.intro (h₁ ▸ hi') (And.intro (h₂ ▸ hj') (h₃ ▸ hk'))
      · intro sub
        exact ⟨⟨i,sub (by simp),hi1,hi2⟩,⟨j,sub (by simp),hj1,hj3⟩,⟨k,sub (by simp),hk2,hk3⟩⟩








  have thin_shadow {S E V : Type} [Fintype S] [DecidableEq S] [Fintype E]
      [DecidableEq E] [DecidableEq V] {q : ℕ} [NeZero q]
      (tr : E→S×S×S)
      (hxy : ∀ {e f}, (tr e).1=(tr f).1 → (tr e).2.1=(tr f).2.1 → e=f)
      (hxz : ∀ {e f}, (tr e).1=(tr f).1 → (tr e).2.2=(tr f).2.2 → e=f)
      (hyz : ∀ {e f}, (tr e).2.1=(tr f).2.1 → (tr e).2.2=(tr f).2.2 → e=f)
      (f : (S×S×S)→V) (u : V) (hd : ∀ e, f (tr e)=u)
      (L : Finset V) (hu : u∉L)
      (hmid : ∀ v∈L, ((q:ℝ)⁻¹)^3*
        ((univ.filter (fun p => shadow univ tr p ∧ f p=v)).card:ℝ) ≤
        (q:ℝ)⁻¹*(Fintype.card E)/4)
      (hsmall : 4*((q:ℝ)⁻¹*Fintype.card E) +
        16*((q:ℝ)⁻¹)^3*(9*(Fintype.card S:ℝ)^2*Fintype.card E) <
        ((q:ℝ)⁻¹*Fintype.card E)^2) :
      ∃ W : Finset E, (q:ℝ)⁻¹*Fintype.card E/2 ≤ (W.card:ℝ) ∧
        ∀ v∈L, (univ.filter (fun p => shadow W tr p ∧ f p=v)).card ≤ W.card := by
    classical
    let P := univ.filter (fun p => shadow univ tr p ∧ f p≠u)
    let A (v:V) := P.filter (fun p=>f p=v)
    let b (p : S×S×S) := univ.filter (fun e => sharesPair p (tr e))
    have data (p : S×S×S) (hp : p∈P) :
        (b p).card=3 ∧ ∀ W : Finset E, shadow W tr p ↔ b p ⊆ W := by
      obtain ⟨hs,hn⟩ := (mem_filter.mp hp).2
      exact certificate tr hxy hxz hyz p hs (by rintro e rfl; exact hn (hd e))
    have hsize := shadow_size P tr (by
      intro p hp
      obtain ⟨e,_,h1,h2⟩ := (mem_filter.mp hp).2.1.1
      exact ⟨e,h1.symm,h2.symm⟩)
    have hover := overlap_sum P L f b (3*Fintype.card S)
      (fun p hp => (data p hp).1.le)
      (fun e => match_degree P e tr b (fun _ _ _ he => (mem_filter.mp he).2))
    have cap : (∑ v∈L, ∑ x∈A v, ((A v).filter (fun y=>¬Disjoint (b x) (b y))).card) ≤
        9*(Fintype.card S)^2*Fintype.card E := by
      calc _ ≤ 3*(3*Fintype.card S)*P.card := hover
           _ ≤ 3*(3*Fintype.card S)*(Fintype.card E*Fintype.card S) :=
             Nat.mul_le_mul_left _ hsize
           _ = _ := by ring
    have hA v (hv : v∈L) : A v = univ.filter (fun p => shadow univ tr p ∧ f p=v) := by
      ext p
      have hne : v≠u := fun h => hu (h ▸ hv)
      simp only [A,P,mem_filter,mem_univ,true_and]
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · exact fun h=>⟨⟨h.1,fun e=>hne (h.2.symm.trans e)⟩,h.2⟩
    obtain ⟨W,hm,hs⟩ := extract (q:=q) L A b (fun _ _ p hp => (data p (mem_filter.mp hp).1).1)
      (9*(Fintype.card S:ℝ)^2*Fintype.card E) (by exact_mod_cast cap)
      (fun v hv => by rw [hA v hv]; exact hmid v hv) hsmall
    refine ⟨W,hm,fun v hv=>le_trans (card_le_card ?_) (hs v hv)⟩
    intro p hp
    obtain ⟨hsh,heq⟩ := (mem_filter.mp hp).2
    have hW := hsh
    obtain ⟨⟨i,_,hi,hi'⟩,⟨j,_,hj,hj'⟩,⟨k,_,hk,hk'⟩⟩ := hsh
    have hfull : shadow univ tr p :=
      ⟨⟨i,mem_univ _,hi,hi'⟩,⟨j,mem_univ _,hj,hj'⟩,⟨k,mem_univ _,hk,hk'⟩⟩
    have hp' : p∈P := mem_filter.mpr ⟨mem_univ _,hfull,fun h=>hu ((heq.symm.trans h) ▸ hv)⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp',heq⟩,((data p hp').2 W).mp hW⟩







  let seen {S : Type} (W : Finset (S×S×S)) (p : S×S×S) : Prop :=
    (∃ z, (p.1,p.2.1,z)∈W) ∧ (∃ y, (p.1,y,p.2.2)∈W) ∧ (∃ x, (x,p.2.1,p.2.2)∈W)

  have seen_image {S : Type} [DecidableEq S] {T : Finset (S×S×S)}
      (W : Finset T) (p : S×S×S) : shadow W (fun e:T=>e.val) p ↔
        seen (W.image (fun e:T=>e.val)) p := by
    classical
    obtain ⟨x,y,z⟩ := p
    constructor
    · rintro ⟨⟨i,hi,hi1,hi2⟩,⟨j,hj,hj1,hj3⟩,⟨k,hk,hk2,hk3⟩⟩
      exact ⟨⟨i.val.2.2, mem_image.mpr ⟨i,hi,Prod.ext hi1 (Prod.ext hi2 rfl)⟩⟩,
        ⟨j.val.2.1, mem_image.mpr ⟨j,hj,Prod.ext hj1 (Prod.ext rfl hj3)⟩⟩,
        ⟨k.val.1, mem_image.mpr ⟨k,hk,Prod.ext rfl (Prod.ext hk2 hk3)⟩⟩⟩
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
      obtain ⟨i,hi,ei⟩ := mem_image.mp hu
      obtain ⟨j,hj,ej⟩ := mem_image.mp hv
      obtain ⟨k,hk,ek⟩ := mem_image.mp hw
      have ci := congrArg (fun a:S×S×S=>a.1) ei
      have di := congrArg (fun a:S×S×S=>a.2.1) ei
      have cj := congrArg (fun a:S×S×S=>a.1) ej
      have dj := congrArg (fun a:S×S×S=>a.2.2) ej
      have ck := congrArg (fun a:S×S×S=>a.2.1) ek
      have dk := congrArg (fun a:S×S×S=>a.2.2) ek
      exact ⟨⟨i,hi,ci,di⟩,⟨j,hj,cj,dj⟩,⟨k,hk,ck,dk⟩⟩

  let gainCount {S V : Type} [Fintype S] (W : Finset (S×S×S))
      (g : S×S×S→V) (v:V) : ℕ := (univ.filter (fun p=>seen W p ∧ g p=v)).card

  have finset_thin {S V : Type} [Fintype S] [DecidableEq S] [DecidableEq V]
      {q : ℕ} [NeZero q] (T : Finset (S×S×S)) (dis : ExplicitDisjoint T)
      (g : S×S×S→V) (u:V) (diag : ∀ e∈T, g e=u) (L : Finset V) (hu : u∉L)
      (hmid : ∀ v∈L, ((q:ℝ)⁻¹)^3*(gainCount T g v) ≤ (q:ℝ)⁻¹*T.card/4)
      (hsmall : 4*((q:ℝ)⁻¹*T.card) + 16*((q:ℝ)⁻¹)^3*(9*(Fintype.card S:ℝ)^2*T.card) <
         ((q:ℝ)⁻¹*T.card)^2) :
      ∃ W⊆T, (q:ℝ)⁻¹*T.card/2 ≤ (W.card:ℝ) ∧ ∀ v∈L, gainCount W g v≤W.card := by
    classical
    let tr (e:T) := e.val
    have hxy {e f:T} (h1:e.val.1=f.val.1) (h2:e.val.2.1=f.val.2.1) : e=f := by
      obtain ⟨⟨x,y,z⟩,he⟩ := e
      obtain ⟨⟨x',y',z'⟩,hf⟩ := f
      dsimp at h1 h2
      subst x' y'
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (dis.inj₂ he hf)))
    have hxz {e f:T} (h1:e.val.1=f.val.1) (h2:e.val.2.2=f.val.2.2) : e=f := by
      obtain ⟨⟨x,y,z⟩,he⟩ := e
      obtain ⟨⟨x',y',z'⟩,hf⟩ := f
      dsimp at h1 h2
      subst x' z'
      exact Subtype.ext (Prod.ext rfl (Prod.ext (dis.inj₁ he hf) rfl))
    have hyz {e f:T} (h1:e.val.2.1=f.val.2.1) (h2:e.val.2.2=f.val.2.2) : e=f := by
      obtain ⟨⟨x,y,z⟩,he⟩ := e
      obtain ⟨⟨x',y',z'⟩,hf⟩ := f
      dsimp at h1 h2
      subst y' z'
      exact Subtype.ext (Prod.ext (dis.inj₀ he hf) (Prod.ext rfl rfl))
    have hcounts (W : Finset T) (v:V) :
        (univ.filter (fun p=>shadow W tr p ∧ g p=v)).card = gainCount (W.image tr) g v := by
      dsimp only [gainCount]
      congr 1
      ext p
      simp only [mem_filter,mem_univ,true_and,tr,seen_image]
    have him : (univ:Finset T).image tr=T := by
      ext e
      exact ⟨fun h => (mem_image.mp h).choose.property |> fun h' => (mem_image.mp h).choose_spec.2 ▸ h',
        fun h=> mem_image.mpr ⟨⟨e,h⟩,mem_univ _,rfl⟩⟩
    obtain ⟨W,hm,hs⟩ := thin_shadow (q:=q) tr hxy hxz hyz g u (fun e=>diag _ e.property) L hu
      (by intro v hv; rw [hcounts,him,Fintype.card_coe]; exact hmid v hv)
      (by simpa using hsmall)
    have hc : (W.image tr).card=W.card := card_image_of_injective _ Subtype.val_injective
    refine ⟨W.image tr,fun e he=>?_,?_,?_⟩
    · obtain ⟨s,_,rfl⟩ := mem_image.mp he
      exact s.property
    · simpa [hc] using hm
    · intro v hv
      rw [←hcounts,hc]
      exact hs v hv







  have admissible {q M n t : ℕ} [NeZero q] {ρ:ℝ} (_hρ : 0<ρ)
      (hd : ρ*(n:ℝ)^2 ≤ t) (ht : 16*q≤t) (hq : 576≤(q:ℝ)*ρ)
      (hM : 4*M≤q^2) :
      ((q:ℝ)⁻¹)^3*((M:ℝ)*t) ≤ (q:ℝ)⁻¹*t/4 ∧
      4*((q:ℝ)⁻¹*t) + 16*((q:ℝ)⁻¹)^3*(9*(n:ℝ)^2*t) < ((q:ℝ)⁻¹*t)^2 := by
    have hqp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have htt : (16:ℝ)*q ≤ t := by exact_mod_cast ht
    have hmt : (4:ℝ)*M ≤ (q:ℝ)^2 := by exact_mod_cast hM
    have htp : (0:ℝ)<t := by linarith
    have hp : 576*(n:ℝ)^2 ≤ (q:ℝ)*t := by
      calc 576*(n:ℝ)^2 ≤ ((q:ℝ)*ρ)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
           _ ≤ (q:ℝ)*t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hqp.le
    constructor
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hmt) htp.le]
    · field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) htp.le,
        mul_nonneg (mul_nonneg hqp.le htp.le) (sub_nonneg.mpr htt),
        mul_pos hqp (sq_pos_of_pos htp)]


  have of_moderate_tail {S V : Type} [Fintype S] [DecidableEq S]
      {q M : ℕ} [NeZero q] {ρ:ℝ} (hρ:0<ρ) (T : Finset (S×S×S)) (dis : ExplicitDisjoint T)
      (hd : ρ*(Fintype.card S:ℝ)^2 ≤ T.card) (ht:16*q≤T.card)
      (hq : 576≤(q:ℝ)*ρ) (hM : 4*M≤q^2)
      (g : S×S×S→V) (u:V) (diag : ∀ e∈T, g e=u) (K:Finset V)
      (hK : ∀ v, v∉K → v≠u → gainCount T g v ≤ M*T.card) :
      ∃ W⊆T, (q:ℝ)⁻¹*T.card/2 ≤ (W.card:ℝ) ∧ ∀ v, W.card<gainCount W g v → v∈insert u K := by
    classical
    let L := ((univ : Finset (S×S×S)).image g).filter (fun v=>v∉K ∧ v≠u)
    obtain ⟨hlo,hsmall⟩ := admissible hρ hd ht hq hM
    obtain ⟨W,hWT,hm,hL⟩ := finset_thin (q:=q) T dis g u diag L (by simp [L]) (by
      intro v hv
      obtain ⟨h1,h2⟩ := (mem_filter.mp hv).2
      have hle : (gainCount T g v:ℝ)≤(M:ℝ)*T.card := by exact_mod_cast hK v h1 h2
      exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) hlo) hsmall
    refine ⟨W,hWT,hm,?_⟩
    intro v hv
    by_contra hn
    have h1 : v∉K ∧ v≠u := by simpa [not_or, and_comm] using hn
    have hpos : 0<gainCount W g v := lt_of_le_of_lt (Nat.zero_le _) hv
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
    have hp' : g p=v := by
      simp only [mem_filter,mem_univ,true_and] at hp
      exact hp.2
    exact (Nat.not_lt_of_le (hL v (mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,hp'⟩,h1⟩))) hv









  have uniform_thinning (ρ : ℝ) (hρ : 0<ρ) (M : ℕ) :
      ∃ η:ℝ, 0<η ∧ ∃ N:ℕ, ∀ {S V : Type} [Fintype S] [DecidableEq S],
      ∀ T : Finset (S×S×S), N≤Fintype.card S → ExplicitDisjoint T →
        ρ*(Fintype.card S:ℝ)^2≤T.card →
      ∀ (g : S×S×S→V) (u:V) (K:Finset V), (∀ e∈T, g e=u) →
        (∀ v, v∉K → v≠u → gainCount T g v≤M*T.card) →
        ∃ W⊆T, η*(Fintype.card S:ℝ)^2≤W.card ∧
          ∀ v, W.card<gainCount W g v → v∈insert u K := by
    classical
    obtain ⟨q,hq⟩ := exists_nat_gt (max (576/ρ) (4*(M:ℝ)+1))
    have hq₁ : 576 ≤ (q:ℝ)*ρ :=
      (div_le_iff₀ hρ).mp ((le_max_left _ _).trans hq.le)
    have hq₂ : 4*(M:ℝ)+1 ≤ (q:ℝ) := (le_max_right _ _).trans hq.le
    have hqpos : (0:ℝ)<q := by linarith [Nat.cast_nonneg (α:=ℝ) M]
    have hqnat : 0<q := by exact_mod_cast hqpos
    haveI : NeZero q := ⟨hqnat.ne'⟩
    have hqM : 4*M≤q^2 := by
      have hqr : (4:ℝ)*M ≤ (q:ℝ)^2 := by nlinarith [sq_nonneg ((q:ℝ)-1)]
      exact_mod_cast hqr
    obtain ⟨n,hn⟩ := exists_nat_gt (max (16*(q:ℝ)/ρ) 1)
    refine ⟨ρ/(2*q),by positivity,n,?_⟩
    intro S V _ _ T hsize hdis hd g u K diag htail
    have hn' : (n:ℝ) ≤ Fintype.card S := by exact_mod_cast hsize
    have hlarge : 16*(q:ℝ)≤(Fintype.card S:ℝ)*ρ :=
      (div_le_iff₀ hρ).mp (((le_max_left _ _).trans hn.le).trans hn')
    have hnpos : (1:ℝ)≤Fintype.card S := ((le_max_right _ _).trans hn.le).trans hn'
    have ht : 16*q≤T.card := by
      have hr : (16:ℝ)*q ≤ T.card := by
        calc _ ≤ (Fintype.card S:ℝ)*ρ := hlarge
             _ ≤ ρ*(Fintype.card S:ℝ)^2 := by
               nlinarith [mul_nonneg (mul_nonneg hρ.le (Nat.cast_nonneg (Fintype.card S))) (sub_nonneg.mpr hnpos)]
             _ ≤ _ := hd
      exact_mod_cast hr
    obtain ⟨W,hW,hm,h⟩ := of_moderate_tail (q:=q) hρ T hdis hd ht hq₁ hqM g u diag K htail
    refine ⟨W,hW,le_trans ?_ hm,h⟩
    calc ρ/(2*q)*(Fintype.card S:ℝ)^2 = (q:ℝ)⁻¹*(ρ*(Fintype.card S:ℝ)^2)/2 := by ring
         _ ≤ _ := by gcongr
  obtain ⟨η,hη,N,hs⟩ := uniform_thinning ρ hρ M
  refine ⟨η,hη,N,?_⟩
  intro S V _ _ T hN hD hd g u K hdiag hK
  have eqc (W:Finset (S×S×S)) (v:V) : gainCount W g v = (fun (W:Finset (S×S×S)) (g:S×S×S→V) (v:V) => (univ.filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) W p ∧ g p=v)).card) W g v := by
    apply congrArg Finset.card
    ext p
    simp only [seen,gainCount,mem_filter]
  obtain ⟨W,hW,hm,hp⟩ := hs T hN hD hd g u K hdiag (fun v h1 h2=>by rw [eqc]; exact hK v h1 h2)
  refine ⟨W,hW,hm,fun v hv=>?_⟩
  have hitv := hp v (lt_of_lt_of_eq hv (eqc W v).symm)
  simpa only [mem_insert] using hitv


private theorem good_rows {S:Type} [DecidableEq S] (T : Finset (S×S×S)) (a b d : S→S→ℝˣ)
    (g : S×S×S→ℝˣ) (hg : ∀ p, g p=a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2)
    (diag : ∀ p∈T, g p=1) (s : ℕ) (F : S→S→Fin s→ℝˣ) :
    ∃ B⊆T, T.card≤8192^s*B.card ∧ ∀ p, (fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) B p → ∀ i, g p=F p.1 p.2.1 i → |(g p:ℝ)|=1 := by
  classical
  induction s with
  | zero => exact ⟨T,Subset.rfl,by simp,fun _ _ i=>Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨U,hUT,hU,hu⟩ := ih (fun x y i=>F x y i.castSucc)
    let A (p:S×S×S) := (a p.1 p.2.2:ℝ)
    let D (p:S×S×S) := (d p.1 p.2.1:ℝ)
    let C (p:S×S×S) := (b p.2.1 p.2.2:ℝ)⁻¹
    obtain ⟨B,hBU,hB,hb⟩ := scalar_selection U A D C 0 (fun p=>(F p.1 p.2.1 (Fin.last s):ℝ)) 0 (by
      intro e he
      have h := congrArg (fun k:ℝˣ=>(k:ℝ)) ((hg e).symm.trans (diag e (hUT he)))
      simpa [A,D,C,div_eq_mul_inv] using h)
    refine ⟨B,hBU.trans hUT,?_,?_⟩
    · calc T.card ≤ 8192^s*(8192*B.card) := hU.trans (Nat.mul_le_mul_left _ hB)
           _ = _ := by ring
    · intro p hp i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · intro h
        obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := hp
        let I := (p.1,y,p.2.2)
        let J := (p.1,p.2.1,z)
        let K := (x,p.2.1,p.2.2)
        have he : A I*D J*C K=(g p:ℝ) := by simp [A,D,C,I,J,K,hg,div_eq_mul_inv]
        rw [←he]
        exact hb I hy J hz K hx (Or.inr (Or.inl (he.trans (congrArg (fun k:ℝˣ=>(k:ℝ)) h))))
      · apply hu p
        obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := hp
        exact ⟨⟨z,hBU hz⟩,⟨y,hBU hy⟩,⟨x,hBU hx⟩⟩

private theorem completed_selection : ∀ ρ:ℝ, 0<ρ → ∀ M:ℕ, ∃ η:ℝ, 0<η ∧ ∃ N:ℕ, ∀ {S:Type} [Fintype S] [DecidableEq S],
    ∀ T:Finset (S×S×S), N≤Fintype.card S → ExplicitDisjoint T → ρ*(Fintype.card S:ℝ)^2≤T.card →
    ∀ (a b d:S→S→ℝˣ) (F:S→S→Fin 5→ℝˣ) (K:Finset ℝˣ),
    let seen (B:Finset (S×S×S)) (p:S×S×S) :=
      (∃ z,(p.1,p.2.1,z)∈B) ∧ (∃ y,(p.1,y,p.2.2)∈B) ∧ (∃ x,(x,p.2.1,p.2.2)∈B)
    let g (p:S×S×S) := a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2
    let count (B:Finset (S×S×S)) (v:ℝˣ) := (univ.filter (fun p=>seen B p ∧ g p=v)).card
    (∀e∈T,g e=1) →
    (∀ B⊆T, (∀p,seen B p → ∀i,g p=F p.1 p.2.1 i → |(g p:ℝ)|=1) →
     ∀ v∉K, |(v:ℝ)|≠1 → count B v≤M*T.card) →
    ∃ W⊆T, η*(Fintype.card S:ℝ)^2≤W.card ∧ ∀v, W.card<count W v → v∈insert 1 (insert (-1) K) := by
  intro ρ hρ M
  classical

  let C:ℕ := 8192^5
  have hC: (0:ℝ)<C := by norm_num [C]
  obtain ⟨η,hη,N,hn⟩ := uniform_sampling (ρ/C) (div_pos hρ hC) (M*C)
  refine ⟨η,hη,N,?_⟩
  intro S _ _ T hN hd hT a b d F K seen g count hdiag hbound
  obtain ⟨B,hBT,hs,hf⟩ := good_rows T a b d g (fun _=>rfl) hdiag 5 F
  have hsz : (T.card:ℝ)≤(C:ℝ)*B.card := by exact_mod_cast hs
  have hBd : ExplicitDisjoint B := ⟨fun {_ _ _ _} e f=>hd.inj₀ (hBT e) (hBT f),
    fun {_ _ _ _} e f=>hd.inj₁ (hBT e) (hBT f),fun {_ _ _ _} e f=>hd.inj₂ (hBT e) (hBT f)⟩
  have hb : ρ/C*(Fintype.card S:ℝ)^2≤B.card := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm (B.card:ℝ)]
    exact hT.trans hsz
  obtain ⟨W,hW,hm,hp⟩ := hn B hN hBd hb g 1 (insert (-1) K) (fun e he=>hdiag e (hBT he)) (by
    intro v hv h1
    have hh : |(v:ℝ)|≠1 := by
      intro h
      rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with h|h
      · exact h1 (Units.ext h)
      · exact hv (mem_insert_self .. |> fun hh => (show v=(-1:ℝˣ) from Units.ext h).symm ▸ hh)
    have hmt : M*T.card≤(M*C)*B.card := by simpa only [mul_assoc] using Nat.mul_le_mul_left M hs
    apply le_trans (le_of_eq ?_) ((hbound B hBT hf v (fun h=>hv (mem_insert_of_mem h)) hh).trans hmt)
    first | rfl | apply congrArg Finset.card; ext p; simp [count,seen,g])
  refine ⟨W,hW.trans hBT,hm,fun v hv=>?_⟩
  have hv1 := hp v (lt_of_lt_of_eq hv (by first | rfl | apply congrArg Finset.card; ext p; simp [count,seen,g]))
  simpa only [mem_insert] using hv1

end Sampling
theorem secant_mem {x y z x' y' o : ℝ²} {a b c : ℝ} (hab : a=c*b) (hb : b≠0) (hc : c≠1)
    (h₁ : z=a • x+(1-a) • y') (h₂ : z=(1-b) • x'+b • y)
    (hor : (1-c) • o=y-c • x) :
    o∈line[ℝ,y',x'] := by
  have h : (a-b) • o = (a-1) • y' + (1-b) • x' := by
    subst a
    linear_combination (norm := module) h₁.symm + h₂ - b • hor
  have hne : a-b≠0 := by rw [hab]; intro h; apply hc; exact (mul_right_cancel₀ hb (by simpa using sub_eq_zero.mp h))
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(1-b)/(a-b),?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply (smul_right_injective (ℝ²) hne)
  dsimp only
  rw [h,smul_add,smul_smul,show (a-b)*((1-b)/(a-b))=1-b by field_simp]
  module

theorem anchor_mem {x y o : ℝ²} {c : ℝ} (hc:c≠1) (hor:(1-c) • o=y-c • x) :
    o∈line[ℝ,x,y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(1-c)⁻¹,?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply (smul_right_injective (ℝ²) (sub_ne_zero.mpr hc.symm))
  dsimp only
  rw [hor,smul_add,smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hc.symm),one_smul]
  module

theorem fibre_bound {S : Finset ℝ²} (T : Finset (S×S×S)) (dis : ExplicitDisjoint T)
    (a b d : S→S→ℝˣ)
    (hrel : ∀ e∈T, (a e.1 e.2.2:ℝ)+(b e.2.1 e.2.2:ℝ)=1 ∧
      (a e.1 e.2.2:ℝ) • (e.1:ℝ²)+(b e.2.1 e.2.2:ℝ) • (e.2.1:ℝ²)=(e.2.2:ℝ²))
    (F : Finset S) (x y:S) (v:ℝˣ) (o:ℝ²) (ho:o∉S) (hc : v/d x y≠1)
    (hor:(1-((v/d x y:ℝˣ):ℝ)) • o=(y:ℝ²)-((v/d x y:ℝˣ):ℝ) • (x:ℝ²))
    (hF : ∀ z∈F, (∃ y', (x,y',z)∈T) ∧ (∃ x', (x',y,z)∈T) ∧ a x z*d x y/b y z=v) :
    F.card ≤ (S.filter (fun t=>∃ q∈S, q≠t ∧ o∈line[ℝ,t,q])).card := by
  classical
  choose Y hY using fun z hz => (hF z hz).1
  choose X hX using fun z hz => (hF z hz).2.1
  have hg := fun z hz => (hF z hz).2.2
  let f (z:F) : ℝ² := Y z.val z.property
  have hi : Function.Injective f := by
    intro z z' he
    have he' : Y z.val z.property=Y z'.val z'.property := Subtype.ext he
    apply Subtype.ext
    exact dis.inj₂ (hY _ z.property) (he' ▸ hY _ z'.property)
  calc F.card = ((univ:Finset F).image f).card := by rw [card_image_of_injective _ hi]; simp
       _ ≤ _ := card_le_card (by
         intro p hp
         obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
         let u := z.val
         let yy := Y u z.property
         let xx := X u z.property
         have ha := hrel _ (hY u z.property)
         have hb := hrel _ (hX u z.property)
         have hax : (u:ℝ²)=(a x u:ℝ) • (x:ℝ²)+(1-(a x u:ℝ)) • (yy:ℝ²) := by
           change (a x u:ℝ)+(b yy u:ℝ)=1 ∧ _ at ha
           rw [show 1-(a x u:ℝ)=(b yy u:ℝ) by linarith [ha.1]]; exact ha.2.symm
         have hby : (u:ℝ²)=(1-(b y u:ℝ)) • (xx:ℝ²)+(b y u:ℝ) • (y:ℝ²) := by
           change (a xx u:ℝ)+(b y u:ℝ)=1 ∧ _ at hb
           rw [show 1-(b y u:ℝ)=(a xx u:ℝ) by linarith [hb.1]]; exact hb.2.symm
         have hcoeff : (a x u:ℝ)=((v/d x y:ℝˣ):ℝ)*(b y u:ℝ) := by
           rw [←hg u z.property]; simp; field_simp
         have hr : ((v/d x y:ℝˣ):ℝ)≠1 := fun e=>hc (Units.ext e)
         have hline := secant_mem hcoeff (b y u).ne_zero hr hax hby hor
         refine mem_filter.mpr ⟨yy.property,xx.val,xx.property,?_,hline⟩
         change (xx:ℝ²)≠(yy:ℝ²)
         intro heq
         rw [heq] at hline
         have hyy : o=(yy:ℝ²) := by
           obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
           simpa [AffineMap.lineMap_apply_module'] using ht.symm
         exact ho (hyy.symm ▸ yy.property))
private theorem enumerate {V:Type*} [Nonempty V] (L:Finset V) (h:L.card≤5) :
    ∃ F:Fin 5→V, ∀ v∈L, ∃ i, F i=v := by
  classical
  let j (t:L) : Fin 5 := ((Fintype.equivFin L) t).castLE (by simpa using h)
  have hj : Function.Injective j := by
    intro t s e
    have hval := congrArg (fun i:Fin 5=>i.val) e
    exact (Fintype.equivFin L).injective (Fin.ext hval)
  let F (i:Fin 5) : V := if H:∃t:L,j t=i then H.choose.val else Classical.choice inferInstance
  refine ⟨F,?_⟩
  intro v hv
  let t:L := ⟨v,hv⟩
  refine ⟨j t,?_⟩
  have he : ∃t':L, j t'=j t := ⟨t,rfl⟩
  simp only [F,dif_pos he]
  exact congrArg Subtype.val (hj he.choose_spec)

theorem row_menu (S:Finset ℝ²) (d:S→S→ℝˣ) :
    ∃ F:S→S→Fin 5→ℝˣ, ∀ x y:S, x≠y →
      line[ℝ,(x:ℝ²),(y:ℝ²)]∈linesWithPointsFor 4 (S:Set ℝ²) →
      (∃ i, F x y i=d x y) ∧ ∀ (v:ℝˣ) (o:ℝ²), o∈S → o∈line[ℝ,(x:ℝ²),(y:ℝ²)] →
        (y:ℝ²)-o=((v/d x y:ℝˣ):ℝ) • ((x:ℝ²)-o) → ∃ i, F x y i=v := by
  classical
  suffices ∀ x y:S, ∃ F:Fin 5→ℝˣ, x≠y →
      line[ℝ,(x:ℝ²),(y:ℝ²)]∈linesWithPointsFor 4 (S:Set ℝ²) →
      (∃ i, F i=d x y) ∧ ∀ (v:ℝˣ) (o:ℝ²), o∈S → o∈line[ℝ,(x:ℝ²),(y:ℝ²)] →
        (y:ℝ²)-o=((v/d x y:ℝˣ):ℝ) • ((x:ℝ²)-o) → ∃ i, F i=v by
    choose F hF using this
    exact ⟨F,hF⟩
  intro x y
  by_cases hxy:x=y
  · exact ⟨fun _=>1,fun h=>(h hxy).elim⟩
  by_cases hL:line[ℝ,(x:ℝ²),(y:ℝ²)]∈linesWithPointsFor 4 (S:Set ℝ²)
  · let P := S.filter (fun o=>o∈line[ℝ,(x:ℝ²),(y:ℝ²)])
    have hp : P.card=4 := by
      have he : (P:Set ℝ²)=(line[ℝ,(x:ℝ²),(y:ℝ²)]:Set ℝ²) ∩ S := by ext p; simp [P,and_comm]
      simpa only [←he,Set.ncard_coe_finset] using hL.2
    let cond (o:ℝ²) (v:ℝˣ) := (y:ℝ²)-o=((v/d x y:ℝˣ):ℝ) • ((x:ℝ²)-o)
    let s (o:ℝ²) : ℝˣ := if H:∃v,cond o v then H.choose else 1
    let L := insert (d x y) (P.image s)
    obtain ⟨F,hF⟩ := enumerate L (by calc
      L.card ≤ (P.image s).card+1 := card_insert_le ..
      _ ≤ P.card+1 := Nat.add_le_add_right card_image_le _
      _ = 5 := by omega)
    refine ⟨F,fun _ _=>⟨hF _ (mem_insert_self ..),?_⟩⟩
    intro v o ho hline hc
    have hex : ∃v,cond o v := ⟨v,hc⟩
    have hne : (x:ℝ²)-o≠0 := by
      intro h
      rw [h,smul_zero] at hc
      exact hxy (Subtype.ext ((sub_eq_zero.mp h).trans (sub_eq_zero.mp hc).symm))
    have hv : s o=v := by
      dsimp only [s]
      rw [dif_pos hex]
      have h := hex.choose_spec.symm.trans hc
      have hratio : hex.choose/d x y=v/d x y := Units.ext ((smul_left_injective ℝ hne) h)
      simpa using congrArg (fun r:ℝˣ=>r*d x y) hratio
    apply hF
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨o,mem_filter.mpr ⟨ho,hline⟩,hv⟩
  · exact ⟨fun _=>1,fun _ h=>(hL h).elim⟩
theorem residual_count {S:Finset ℝ²} (A B:Finset (S×S×S)) (hBA:B⊆A) (dis:ExplicitDisjoint B)
    (a b d:S→S→ℝˣ) (g:S×S×S→ℝˣ) (hg:∀p,g p=a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2)
    (hrel:∀e∈B, (a e.1 e.2.2:ℝ)+(b e.2.1 e.2.2:ℝ)=1 ∧
      (a e.1 e.2.2:ℝ) • (e.1:ℝ²)+(b e.2.1 e.2.2:ℝ) • (e.2.1:ℝ²)=(e.2.2:ℝ²))
    (F:S→S→Fin 5→ℝˣ) (hF:∀e∈B, (∃i,F e.1 e.2.1 i=d e.1 e.2.1) ∧
      ∀ (v:ℝˣ) (o:ℝ²), o∈S → o∈line[ℝ,(e.1:ℝ²),(e.2.1:ℝ²)] →
      (e.2.1:ℝ²)-o=((v/d e.1 e.2.1:ℝˣ):ℝ) • ((e.1:ℝ²)-o) → ∃i,F e.1 e.2.1 i=v)
    (clean:∀p,(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) B p → ∀i, g p=F p.1 p.2.1 i → |(g p:ℝ)|=1)
    (v:ℝˣ) (hv:|(v:ℝ)|≠1) (R M:ℕ) :
    let rich (x y:S) := ∃o:ℝ², o∉S ∧ (y:ℝ²)-o=((v/d x y:ℝˣ):ℝ) • ((x:ℝ²)-o) ∧
      4*R<(S.filter (fun t=>∃q∈S,q≠t ∧ o∈line[ℝ,t,q])).card
    ((univ:Finset (S×S×S)).filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) A p ∧ g p=v ∧ rich p.1 p.2.1)).card≤M*A.card →
    (fun (W:Finset (S×S×S)) (g:S×S×S→ℝˣ) (v:ℝˣ) => (univ.filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) W p ∧ g p=v)).card) B g v≤(M+4*R)*A.card := by
  classical
  intro rich hext
  let P := (univ:Finset (S×S×S)).filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) B p ∧ g p=v)
  let E := (univ:Finset (S×S×S)).filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) A p ∧ g p=v ∧ rich p.1 p.2.1)
  let I := A.image (fun p=>(p.1,p.2.1))
  let zs (i:S×S) := (univ:Finset S).filter (fun z=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) B (i.1,i.2,z) ∧ g (i.1,i.2,z)=v ∧ ¬rich i.1 i.2)
  have hsize (i:S×S) : (zs i).card≤4*R := by
    by_contra! high
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) high)
    obtain ⟨hs,hval,hn⟩ := (mem_filter.mp hz).2
    obtain ⟨w,hw⟩ := hs.1
    have row := hF (i.1,i.2,w) hw
    have nlabel (j:Fin 5) : v≠F i.1 i.2 j := by
      intro he
      exact hv (hval ▸ clean _ hs j (hval.trans he))
    have hc : v/d i.1 i.2≠1 := by
      intro he
      obtain ⟨j,hj⟩ := row.1
      exact nlabel j ((div_eq_one.mp he).trans hj.symm)
    let c := ((v/d i.1 i.2:ℝˣ):ℝ)
    have hc' : c≠1 := fun he=>hc (Units.ext he)
    let o := (1-c)⁻¹ • ((i.2:ℝ²)-c • (i.1:ℝ²))
    have hor : (1-c) • o=(i.2:ℝ²)-c • (i.1:ℝ²) := by
      dsimp only [o]; rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr hc'.symm),one_smul]
    have he : (i.2:ℝ²)-o=c • ((i.1:ℝ²)-o) := by linear_combination (norm:=module) -hor
    have ho : o∉S := by
      intro hos
      obtain ⟨j,hj⟩ := row.2 v o hos (anchor_mem hc' hor) he
      exact nlabel j hj.symm
    have hf := fibre_bound B dis a b d hrel (zs i) i.1 i.2 v o ho hc hor (by
      intro t ht
      obtain ⟨hs,hg',_⟩ := (mem_filter.mp ht).2
      exact ⟨hs.2.1,hs.2.2,(hg _).symm.trans hg'⟩)
    exact hn ⟨o,ho,he,high.trans_le hf⟩
  let lift (i : S×S) := (zs i).image (fun z=>(i.1,i.2,z))
  have hs : P⊆E∪I.biUnion lift := by
    intro p hp
    obtain ⟨hsh,hv'⟩ := (mem_filter.mp hp).2
    obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := hsh
    by_cases hh : rich p.1 p.2.1
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_univ _,⟨⟨z,hBA hz⟩,⟨y,hBA hy⟩,⟨x,hBA hx⟩⟩,hv',hh⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨(p.1,p.2.1),mem_image.mpr ⟨(p.1,p.2.1,z),hBA hz,rfl⟩,?_⟩
      exact mem_image.mpr ⟨p.2.2,mem_filter.mpr ⟨mem_univ _,⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩,hv',hh⟩,rfl⟩
  have hi : I.card≤A.card := card_image_le
  have hd : (I.biUnion lift).card ≤ A.card*(4*R) := by
    calc _ ≤ ∑ i∈I, (lift i).card := card_biUnion_le
         _ ≤ ∑ _i∈I,4*R := sum_le_sum fun i _=>le_trans card_image_le (hsize i)
         _ = I.card*(4*R) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ hi
  calc (fun (W:Finset (S×S×S)) (g:S×S×S→ℝˣ) (v:ℝˣ) => (univ.filter (fun p=>(fun (W:Finset (S×S×S)) (p:S×S×S) => (∃ z,(p.1,p.2.1,z)∈W) ∧ (∃ y,(p.1,y,p.2.2)∈W) ∧ (∃ x,(x,p.2.1,p.2.2)∈W)) W p ∧ g p=v)).card) B g v = P.card := by
         first | rfl | apply congrArg Finset.card; ext p; simp [P]
       _ ≤ (E∪I.biUnion lift).card := card_le_card hs
       _ ≤ E.card+(I.biUnion lift).card := card_union_le ..
       _ ≤ M*A.card+A.card*(4*R) := Nat.add_le_add hext hd
       _ = _ := by ring

private theorem positive_density {n t s D:ℕ} {ρ:ℝ} (hρ:ρ*(n:ℝ)^2≤t) (hs:t≤(D+1)*s) :
    ρ/((D:ℝ)+1)*(n:ℝ)^2 ≤ (s:ℝ) := by
  have h : (t:ℝ)≤((D:ℝ)+1)*s := by exact_mod_cast hs
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (s:ℝ)]
  exact hρ.trans h

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R1.H2 := by
  classical
  intro h1 h2 ρ hp
  obtain ⟨k1,M1,R1,D1,N1,h1⟩ := h1 ρ hp
  let ρ1 := ρ/((D1:ℝ)+1)
  have hp1 : 0<ρ1 := by dsimp [ρ1]; positivity
  obtain ⟨k2,M2,R2,D2,N2,h2⟩ := h2 ρ1 hp1
  let ρ2 := ρ1/((D2:ℝ)+1)
  have hp2 : 0<ρ2 := by dsimp [ρ2]; positivity
  let M := M1*(D2+1)+M2
  let R := max R1 R2
  obtain ⟨η,hη,N3,select⟩ := completed_selection ρ2 hp2 (M+4*R)
  refine ⟨k1+k2+2,η,hη,max N1 (max N2 N3),?_⟩
  intro S hN h5 _ T hd hρ hlines he a b d hcoeff _ _ _ _
  let g (p:S×S×S) := a p.1 p.2.2*d p.1 p.2.1/b p.2.1 p.2.2
  let seen (A:Finset (S×S×S)) (p:S×S×S) :=
    (∃z,(p.1,p.2.1,z)∈A) ∧ (∃y,(p.1,y,p.2.2)∈A) ∧ (∃x,(x,p.2.1,p.2.2)∈A)
  let shared (p:S×S×S) (o:ℝ²) := ∃ L∈linesWithPointsFor 4 (S:Set ℝ²), o∈L ∧ L≠line[ℝ,(p.1:ℝ²),(p.2.1:ℝ²)]
  let fan (o:ℝ²) := (S.filter (fun t=>∃q∈S,q≠t ∧ o∈line[ℝ,t,q])).card
  have hmono {A B:Finset (S×S×S)} (hs:A⊆B) (p:S×S×S) (h:seen A p) : seen B p := by
    obtain ⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩ := h
    exact ⟨⟨z,hs hz⟩,⟨y,hs hy⟩,⟨x,hs hx⟩⟩
  have dis_sub {B:Finset (S×S×S)} (hBT:B⊆T) : ExplicitDisjoint B :=
    ⟨fun {_ _ _ _} e f=>hd.inj₀ (hBT e) (hBT f),fun {_ _ _ _} e f=>hd.inj₁ (hBT e) (hBT f),
      fun {_ _ _ _} e f=>hd.inj₂ (hBT e) (hBT f)⟩
  obtain ⟨A,hAT,hsize1,K1,hK1,hA⟩ := h1 S (by omega) h5 T hd hρ hlines he a b d hcoeff
  obtain ⟨B,hBA,hsize2,K2,hK2,hB⟩ := h2 S (by omega) h5 A (dis_sub hAT) (positive_density hρ hsize1)
    (hlines.mono hAT) (fun e h=>he e (hAT h)) a b d (fun e h=>hcoeff e (hAT h))
  have hBT := hBA.trans hAT
  let K := K1∪K2
  obtain ⟨F,hF⟩ := row_menu S d
  have hbρ : ρ2*(S.card:ℝ)^2≤B.card := positive_density (positive_density hρ hsize1) hsize2
  obtain ⟨W,hWB,hm,hpop⟩ := select B (by simp only [Fintype.card_coe]; omega) (dis_sub hBT)
    (by simpa only [Fintype.card_coe] using hbρ) a b d F K (by
      intro e he'
      dsimp only
      rw [(hcoeff e (hBT he')).2.2]
      simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]) (by
    intro C hCB clean v hv habs
    have hv' : v∉K1 ∧ v∉K2 := by simpa [K,not_or] using hv
    have ht := residual_count B C hCB (dis_sub (hCB.trans hBT)) a b d g (fun _=>rfl)
      (fun e he'=>⟨(hcoeff e (hBT (hCB he'))).1,(hcoeff e (hBT (hCB he'))).2.1⟩)
      F (fun e he'=>hF e.1 e.2.1 (he e (hBT (hCB he'))).1 (he e (hBT (hCB he'))).2.2.2)
      clean v habs R M
    apply le_trans (le_of_eq ?_) (ht ?_)
    · apply congrArg Finset.card
      ext p
      simp [g,seen]
    let P (A:Finset (S×S×S)) (r:ℕ) (sel:(S×S×S)→ℝ²→Prop) := univ.filter (fun p=>
      seen A p ∧ g p=v ∧ ∃o:ℝ², o∉S ∧ (p.2.1:ℝ²)-o=((v/d p.1 p.2.1:ℝˣ):ℝ) • ((p.1:ℝ²)-o) ∧
        sel p o ∧ 4*r<fan o)
    let P1 := P A R1 (fun p o=>¬shared p o)
    let P2 := P B R2 shared
    have hp1' : P1.card≤M1*A.card := hA v hv'.1 habs
    have hp2' : P2.card≤M2*B.card := hB v hv'.2 habs
    apply le_trans (card_le_card (t:=P1∪P2) ?_)
    · calc (P1∪P2).card ≤ P1.card+P2.card := card_union_le ..
           _ ≤ M1*A.card+M2*B.card := Nat.add_le_add hp1' hp2'
           _ ≤ M1*((D2+1)*B.card)+M2*B.card := Nat.add_le_add_right (Nat.mul_le_mul_left _ hsize2) _
           _ = M*B.card := by dsimp [M]; ring
    · intro p h
      obtain ⟨hs,hgain,o,ho,hpencil,hfan⟩ := (mem_filter.mp h).2
      by_cases hh : shared p o
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_univ _,hs,hgain,o,ho,hpencil,hh,
          lt_of_le_of_lt (Nat.mul_le_mul_left 4 (le_max_right R1 R2)) hfan⟩
      · apply mem_union_left
        exact mem_filter.mpr ⟨mem_univ _,hmono hBA p hs,hgain,o,ho,hpencil,hh,
          lt_of_le_of_lt (Nat.mul_le_mul_left 4 (le_max_left R1 R2)) hfan⟩)
  refine ⟨W,hWB.trans hBT,by simpa only [Fintype.card_coe] using hm,insert 1 (insert (-1) K),?_,?_⟩
  · have h₁ := card_insert_le (1:ℝˣ) (insert (-1) K)
    have h₂ := card_insert_le (-1:ℝˣ) K
    have h₃ : K.card≤K1.card+K2.card := card_union_le ..
    omega
  · intro v hv
    apply hpop
    exact lt_of_lt_of_le hv (le_of_eq (by apply congrArg Finset.card; ext p; simp [seen,g]))




end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R1_H2_R1
