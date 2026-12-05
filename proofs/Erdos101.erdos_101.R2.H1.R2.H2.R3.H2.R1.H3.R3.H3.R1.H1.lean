import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H3_R1
import Mathlib

/-! Exclude all one-hit triangles in a diffuse family. The finite averaging lemma is
from the accepted selection proof in PR #78688, and the marked cross-ratio laws
are from the reduction in PR #78233. The removal of the exceptional fibers and
the deduction for diffuse classes below combine the two ingredients. -/

namespace Select101

def near (y : ℝ) : Prop := ⌊y⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)

noncomputable section

private def turn (x : ℝ) (f : ℝ → ℚ) (s : ℝ) : ℚ :=
  (∑ k : Fin 32, f (s + k.val / x)) / 32

private def avg : List ℝ → (ℝ → ℚ) → ℝ → ℚ
  | [], f => f
  | x :: xs, f => turn x (avg xs f)

private theorem turn_comm (x y : ℝ) (f : ℝ → ℚ) :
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

private theorem avg_turn (xs : List ℝ) (y : ℝ) (f : ℝ → ℚ) :
    avg xs (turn y f) = turn y (avg xs f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [avg, ih] using turn_comm x y (avg xs f)

private theorem avg_const (xs : List ℝ) (q : ℚ) (s : ℝ) :
    avg xs (fun _ => q) s = q := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [avg, turn, ih]

private theorem avg_mono (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t ≤ g t)
    (s : ℝ) : avg xs f s ≤ avg xs g s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 32)
    exact Finset.sum_le_sum (fun _ _ => ih _)

private theorem avg_lt (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t < g t)
    (s : ℝ) : avg xs f s < avg xs g s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    apply div_lt_div_of_pos_right _ (by norm_num : (0:ℚ) < 32)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ => ih _)

private theorem avg_sum {ι : Type*} (A : Finset ι) (xs : List ℝ) (f : ι → ℝ → ℚ) (s : ℝ) :
    avg xs (fun t => ∑ i ∈ A, f i t) s = ∑ i ∈ A, avg xs (f i) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [avg, turn, ih, ← Finset.sum_div]
    rw [Finset.sum_comm]

private def bad (x s : ℝ) : ℚ := by
  classical
  exact if x ≠ 0 ∧ near (s * x) then 1 else 0

private theorem count_grid (z : ℤ) :
    (∑ k : Fin 32, (if (z+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
  have h (a : Fin 32) :
      (∑ k : Fin 32, (if ((a.val : ℤ)+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
    revert a
    decide +kernel
  let a : Fin 32 := ⟨(z % 32).toNat, by omega⟩
  convert h a using 2 with k
  have ha : (a.val : ℤ) = z % 32 := by dsimp [a]; omega
  rw [ha, Int.emod_add_emod]

private theorem turn_bad (x s : ℝ) : turn x (bad x) s ≤ 1/8 := by
  classical
  by_cases hx : x = 0
  · simp [hx, turn, bad]
  · have hr (k : Fin 32) : (s + (k.val : ℝ)/x)*x = s*x + k.val := by
      rw [add_mul, div_mul_cancel₀ _ hx]
    simp only [turn, bad, hx, ne_eq, not_false_eq_true, true_and, hr, near, Int.floor_add_natCast]
    rw [count_grid]
    norm_num

private theorem avg_bad (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) (s : ℝ) :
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

theorem avoid {ι : Type*} [DecidableEq ι] (A : Finset ι) (x : ι → Fin 3 → ℝ) :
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

end
end Select101

namespace Select101

private def paletteNear (x : ℝ) : Prop :=
  ⌊x⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)

private noncomputable def bin (x : ℝ) : Fin 32 :=
  ⟨(⌊x⌋ % 32).toNat, by omega⟩

private theorem bin_eq_mod {x y : ℝ} (h : bin x = bin y) :
    ⌊x⌋ % 32 = ⌊y⌋ % 32 := by
  have he := congrArg Fin.val h
  change (⌊x⌋ % 32).toNat = (⌊y⌋ % 32).toNat at he
  omega

private theorem near_differences {x y z t : ℝ} (hxy : bin x = bin y) (hzt : bin z = bin t) :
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

private theorem best_cell {ι : Type*} [DecidableEq ι] (G : Finset ι)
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

theorem mass_of_avoid {ι : Type*} [DecidableEq ι] (A : Finset ι)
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

end Select101

namespace Select101

theorem mass {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
    ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
      (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
      |a i * b j * c k| = 1 :=
  mass_of_avoid A (avoid A) a b c r₀ r₁ r₂ hd

end Select101

namespace SignedAreaDiffuse
open EuclideanGeometry Finset
open scoped Classical

private noncomputable def exceptions : Finset ℝ := {-1, 0, 1 / 2, 1, 2}

private lemma off_exception {r : ℝ} (hr : r ∉ exceptions) :
    |-r| ≠ 1 ∧ |1/r-1| ≠ 1 ∧ |1/(r-1)| ≠ 1 := by
  have h0 : r ≠ 0 := fun e => hr (by simp [e,exceptions])
  have h1 : r ≠ 1 := fun e => hr (by simp [e,exceptions])
  have hm : r ≠ -1 := fun e => hr (by simp [e,exceptions])
  have hh : r ≠ 1/2 := fun e => hr (by simp [e,exceptions])
  have h2 : r ≠ 2 := fun e => hr (by simp [e,exceptions])
  have dich {x : ℝ} (h : |x|=1) : x=1 ∨ x= -1 := by
    rcases le_total 0 x with h'|h'
    · left; rwa [abs_of_nonneg h'] at h
    · right; rw [abs_of_nonpos h'] at h; linarith
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases dich h with h'|h'
    · exact hm (by linarith)
    · exact h1 (by linarith)
  · intro h
    rcases dich h with h'|h'
    · have t : 1/r = 2 := by linarith
      exact hh (by linarith [(div_eq_iff h0).mp t])
    · exact (div_ne_zero one_ne_zero h0) (by linarith)
  · intro h
    have hd := sub_ne_zero.mpr h1
    rcases dich h with h'|h'
    · exact h2 (by linarith [(div_eq_iff hd).mp h'])
    · exact h0 (by linarith [(div_eq_iff hd).mp h'])

private lemma trim {ι : Type*} [DecidableEq ι] (A : Finset ι) (f : ι → ℝ)
    (b : ℝ) (small : ∀ r, ((A.filter (fun i => f i=r)).card : ℝ) ≤ b) :
    (A.card : ℝ) ≤ ((A.filter (fun i => f i ∉ exceptions)).card : ℝ) + 5*b := by
  classical
  let E := exceptions.biUnion (fun r => A.filter (fun i => f i=r))
  have cover : A ⊆ (A.filter (fun i => f i ∉ exceptions)) ∪ E := by
    intro i hi
    by_cases h : f i ∈ exceptions
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f i,h,mem_filter.mpr ⟨hi,rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  have htotal := (card_le_card cover).trans (card_union_le ..)
  have hsum : E.card ≤ ∑ r ∈ exceptions, (A.filter fun i => f i=r).card := card_biUnion_le
  have cast : (E.card : ℝ) ≤ ∑ r ∈ exceptions, ((A.filter fun i => f i=r).card : ℝ) := by
    exact_mod_cast hsum
  have nE : exceptions.card = 5 := by norm_num [exceptions,Finset.card_insert_of_notMem]
  have hbound : (E.card : ℝ) ≤ 5*b := calc
    _ ≤ _ := cast
    _ ≤ ∑ _r ∈ exceptions, b := sum_le_sum fun r _ => small r
    _ = _ := by simp [nE]
  have hreal : (A.card : ℝ) ≤ ((A.filter (fun i => f i ∉ exceptions)).card : ℝ) + E.card := by
    exact_mod_cast htotal
  linarith

set_option maxHeartbeats 1800000 in
theorem no_one_hit :
  ∀ ρ : ℝ, 0<ρ → ∃ δ η : ℝ, 0<δ ∧ 0<η ∧ ∃ n : ℕ,
  ∀ (S : Finset ℝ²) (V : Fin 4 → Finset ℝ²), n≤S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ i, V i ⊆ S) →
    (∀ i j, i≠j → Disjoint (V i) (V j)) →
    (∀ i, ρ*(S.card : ℝ)≤(V i).card) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)) (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    ρ*(S.card : ℝ)^2≤A.card → (∀ L∈A, L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀ i, P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀ p∈S, ∀ q∈S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1)) →
    let χ := (fun Q : AffineSubspace ℝ ℝ² =>
      let x := P Q 0 0
      let y := P Q 1 0
      let t := (P Q 2 0-x)/(y-x)
      let s := (P Q 3 0-x)/(y-x)
      t*(1-s)/((1-t)*s))
    (∀ r : ℝ, ((A.filter (fun L => χ L = r)).card : ℝ) < δ*(S.card : ℝ)^2) →
    ∃ B⊆A, η*(S.card : ℝ)^2≤B.card ∧ ∀ L∈B, ∀ M∈B, ∀ N∈B,
      let x := P L 0
      let y := P L 1
      let w := P L 2
      let q := P M 0
      let z := P M 2
      let p := P N 1
      P M 1=y → P N 0=x → P N 2=z →
      let D (a b h : ℝ²) := (b 0-a 0)*(h 1-a 1)-(b 1-a 1)*(h 0-a 0)
      let m : ℕ := if D x y z=0 then 0 else (if D p q (P L 3)=0 then 1 else 0)+
        (if D w p (P M 3)=0 then 1 else 0)+(if D q w (P N 3)=0 then 1 else 0)
      m≠1 := by
  classical
  let det (x y z : ℝ²) :=
    (y 0-x 0)*(z 1-x 1)-(y 1-x 1)*(z 0-x 0)
  let blend (t : ℝ) (x y : ℝ²) := (1-t) • x + t • y
  let cross (t s : ℝ) := t*(1-s)/((1-t)*s)
  let hol (t u v : ℝ) := (1-u)*(t/(1-t))/v

  have coord (t : ℝ) (x y : ℝ²) (i : Fin 2) : blend t x y i=(1-t)*x i+t*y i := rfl

  have laws {x y z p q w : ℝ²} {t u v : ℝ}
      (wt : w=blend t x y) (zu : z=blend u x p) (zv : z=blend v q y)
      (nd : det x y z≠0) (tn : t≠0) (t1 : t≠1) (un : u≠0) (u1 : u≠1) (vn : v≠0) (v1 : v≠1)
      {s : ℝ} (sn : s≠0) (s1 : s≠1) :
      (det p q (blend s x y)=0 → hol t u v = -cross t s) ∧
      (det w p (blend s q y)=0 → hol t u v = 1/cross v s-1) ∧
      (det q w (blend s x p)=0 → hol t u v = 1/(cross u s-1)) := by
    have U : 1-u≠0 := sub_ne_zero.mpr u1.symm
    have V : 1-v≠0 := sub_ne_zero.mpr v1.symm
    have T : 1-t≠0 := sub_ne_zero.mpr t1.symm
    have S : 1-s≠0 := sub_ne_zero.mpr s1.symm
    have pc (i : Fin 2) : p i=(z i-(1-u)*x i)/u := by
      apply (eq_div_iff un).mpr
      have eq := congrArg (fun a : ℝ² => a i) zu
      change z i=(1-u)*x i+u*p i at eq
      linarith only [eq,mul_comm u (p i)]
    have qc (i : Fin 2) : q i=(z i-v*y i)/(1-v) := by
      apply (eq_div_iff V).mpr
      have eq := congrArg (fun a : ℝ² => a i) zv
      change z i=(1-v)*q i+v*y i at eq
      linarith only [eq,mul_comm (1-v) (q i)]
    have wc (i : Fin 2) : w i=(1-t)*x i+t*y i := by rw [wt,coord]
    constructor
    · intro hit
      have eq : u*(1-v)*det p q (blend s x y) = det x y z*(v-s*u-s*v+s) := by
        simp only [det,coord,pc,qc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      unfold hol cross
      field_simp
      linear_combination rel
    constructor
    · intro hit
      have eq : u*(1-v)*det w p (blend s q y) = det x y z*(s*t*u-s-t*u-t*v+t+v) := by
        simp only [det,coord,pc,qc,wc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      unfold hol cross
      field_simp
      linear_combination rel
    · intro hit
      have eq : u*(1-v)*det q w (blend s x p) = det x y z*(-s*t*v+s*t+s*v-t*u) := by
        simp only [det,coord,pc,qc,wc]; field_simp; ring
      rw [hit,mul_zero,eq_comm] at eq
      have rel := (mul_eq_zero.mp eq).resolve_left nd
      have diff : u≠s := by
        rintro rfl
        have eqn : (1-t)*u*v=0 := by linear_combination rel
        exact mul_ne_zero (mul_ne_zero T un) vn eqn
      have de : u*(1-s)-(1-u)*s≠0 := by convert sub_ne_zero.mpr diff using 1 <;> ring
      unfold hol cross
      rw [div_sub_one (mul_ne_zero U sn),one_div_div]
      field_simp
      linear_combination -rel

  let param (x y h : ℝ²) := (h 0-x 0)/(y 0-x 0)
  let label (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    cross (param (P L 0) (P L 1) (P L 2)) (param (P L 0) (P L 1) (P L 3))
  have read_param {x y h : ℝ²} {r : ℝ} (ne : x 0≠y 0) (on : h=blend r x y) :
      param x y h = r := by
    unfold param
    rw [on,coord,div_eq_iff (sub_ne_zero.mpr ne.symm)]
    ring

  have mark {F : Fin 4 → ℝ²} {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
      (isLine : L∈linesWithPointsFor 4 (S : Set ℝ²)) (on : ∀i,F i∈L)
      (sep : ∀ i j : Fin 4,i≠j → F i 0≠F j 0) :
      ∀ j : Fin 4, j≠0 → j≠1 →
        F j=blend (param (F 0) (F 1) (F j)) (F 0) (F 1) ∧
        param (F 0) (F 1) (F j)≠0 ∧ param (F 0) (F 1) (F j)≠1 := by
    obtain ⟨⟨a,_,b,_,_,shape⟩,_⟩ := isLine
    have xy := sep 0 1 (by decide)
    have ne : F 0≠F 1 := fun eq => xy (eq ▸ rfl)
    have span : line[ℝ,F 0,F 1]=L := by
      calc
        _ = line[ℝ,a,b] := affineSpan_pair_eq_of_mem_of_mem_of_ne (by simpa only [shape] using on 0)
          (by simpa only [shape] using on 1) ne
        _ = L := shape
    intro j j0 j1
    have inc : F j∈line[ℝ,F 0,F 1] := span ▸ on j
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp inc
    have blend_eq : F j=blend r (F 0) (F 1) := by simpa only [blend,AffineMap.lineMap_apply_module] using hr.symm
    have val := read_param xy blend_eq
    rw [val]
    refine ⟨blend_eq,?_,?_⟩
    · rintro rfl
      have eq0 : F j=F 0 := by simpa [blend] using blend_eq
      exact sep j 0 j0 (eq0 ▸ rfl)
    · rintro rfl
      have eq1 : F j=F 1 := by simpa [blend] using blend_eq
      exact sep j 1 j1 (eq1 ▸ rfl)

  have single_class {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²} (sub : ∀ i,V i⊆S)
      (dis : ∀i j,i≠j → Disjoint (V i) (V j)) {A : Finset (AffineSubspace ℝ ℝ²)}
      (P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²)
      (good : ∀L∈A,L∈linesWithPointsFor 4 (S : Set ℝ²) ∧
        (∀i,P L i∈V i ∧ P L i∈L ∧ ((V i).filter fun p=>p∈L).card=1) ∧
        (∀p∈S,∀q∈S,p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1))
      {L M N : AffineSubspace ℝ ℝ²} (hl : L∈A) (hm : M∈A) (hn : N∈A)
      (my : P M 1=P L 1) (nx : P N 0=P L 0) (nz : P N 2=P M 2)
      {t u v : ℝ} (wt : P L 2=blend t (P L 0) (P L 1))
      (zu : P M 2=blend u (P L 0) (P N 1)) (zv : P M 2=blend v (P M 0) (P L 1))
      (genuine : det (P L 0) (P L 1) (P M 2)≠0) :
      hol t u v≠0 ∧
      (det (P N 1) (P M 0) (P L 3)=0 → hol t u v = -label P L) ∧
      (det (P L 2) (P N 1) (P M 3)=0 → hol t u v = 1/label P M-1) ∧
      (det (P M 0) (P L 2) (P N 3)=0 → hol t u v = 1/(label P N-1)) := by
    have diff (Q) (hq : Q∈A) (i j : Fin 4) (ij : i≠j) : P Q i 0≠P Q j 0 := by
      obtain ⟨_,pts,xy⟩ := good Q hq
      obtain ⟨ip,ion,_⟩ := pts i
      obtain ⟨jp,jon,_⟩ := pts j
      have ne : P Q i≠P Q j := fun eq => disjoint_left.mp (dis i j ij) (eq ▸ ip) jp
      exact (xy _ (sub i ip) _ (sub j jp) ion jon ne).1
    have atMark (Q) (hq : Q∈A) := mark (F:=P Q) (good _ hq).1 (fun i => ((good _ hq).2.1 i).2.1) (diff Q hq)
    have tv := read_param (diff L hl 0 1 (by decide)) wt
    have uv := read_param (diff N hn 0 1 (by decide)) (show P N 2=blend u (P N 0) (P N 1) by rwa [nz,nx])
    have vv := read_param (diff M hm 0 1 (by decide)) (show P M 2=blend v (P M 0) (P M 1) by rwa [my])
    have lt := (atMark L hl 2 (by decide) (by decide)).2
    have nu := (atMark N hn 2 (by decide) (by decide)).2
    have mv := (atMark M hm 2 (by decide) (by decide)).2
    rw [tv] at lt; rw [uv] at nu; rw [vv] at mv
    have applyLaws := fun {s : ℝ} (s0 : s≠0) (s1 : s≠1) =>
      laws wt zu zv genuine lt.1 lt.2 nu.1 nu.2 mv.1 mv.2 s0 s1
    obtain ⟨fl,sl0,sl1⟩ := atMark L hl 3 (by decide) (by decide)
    obtain ⟨fm,sm0,sm1⟩ := atMark M hm 3 (by decide) (by decide)
    obtain ⟨fn,sn0,sn1⟩ := atMark N hn 3 (by decide) (by decide)
    refine ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr nu.2.symm) (div_ne_zero lt.1 (sub_ne_zero.mpr lt.2.symm))) mv.1,?_,?_,?_⟩
    · intro hit
      rw [fl] at hit
      simpa only [label,tv] using (applyLaws sl0 sl1).1 hit
    · intro hit
      have fm' := fm.trans (congrArg (fun y => blend (param (P M 0) (P M 1) (P M 3)) (P M 0) y) my)
      rw [fm'] at hit
      simpa only [label,vv] using (applyLaws sm0 sm1).2.1 hit
    · intro hit
      have fn' := fn.trans (congrArg (fun x => blend (param (P N 0) (P N 1) (P N 3)) x (P N 1)) nx)
      rw [fn'] at hit
      simpa only [label,uv] using (applyLaws sn0 sn1).2.2 hit
  intro ρ hρ
  refine ⟨ρ/10,ρ/16384,by positivity,by positivity,0,?_⟩
  intro S V _ _ sub dis _ A P dense good
  intro χ' diffuse
  have diff (Q) (hq : Q∈A) (i j : Fin 4) (ij : i≠j) : P Q i 0 ≠ P Q j 0 := by
    obtain ⟨_,pts,xy⟩ := good Q hq
    obtain ⟨ip,ion,_⟩ := pts i
    obtain ⟨jp,jon,_⟩ := pts j
    have ne : P Q i ≠ P Q j := fun e => disjoint_left.mp (dis i j ij) (e ▸ ip) jp
    exact (xy _ (sub i ip) _ (sub j jp) ion jon ne).1
  let a := fun L => param (P L 0) (P L 1) (P L 2)
  let χ := label P
  let E := A.filter (fun L => χ L ∉ exceptions)
  have thin := trim A χ ((ρ/10)*(S.card:ℝ)^2) (fun r => (diffuse r).le)
  have plenty : (ρ/2)*(S.card:ℝ)^2 ≤ E.card := by
    change (A.card:ℝ) ≤ (E.card:ℝ) + 5*((ρ/10)*(S.card:ℝ)^2) at thin
    linarith only [dense,thin]
  have atMark (L) (hl : L∈A) := mark (F:=P L) (good _ hl).1
    (fun i => ((good _ hl).2.1 i).2.1) (diff L hl)
  have diagonal (L) (hl : L∈E) : a L/(1-a L) * (1/a L) * (1-a L) = 1 := by
    have h := (atMark L (mem_filter.mp hl).1 2 (by decide) (by decide)).2
    change a L≠0 ∧ a L≠1 at h
    field_simp [h.1,sub_ne_zero.mpr h.2.symm]
  obtain ⟨B,hBE,cardB,keep⟩ := Select101.mass E (fun L => a L/(1-a L))
    (fun M => 1/a M) (fun N => 1-a N) (fun L => -χ L)
    (fun M => 1/χ M-1) (fun N => 1/(χ N-1)) diagonal
  have realB : (E.card:ℝ) ≤ 8192*(B.card:ℝ) := by exact_mod_cast cardB
  have hBA : B ⊆ A := hBE.trans (filter_subset _ _)
  refine ⟨B,hBA,by linarith only [plenty,realB],?_⟩
  intro L hl M hm N hn x y w q z p my nx nz D m hits
  have l₀ := atMark L (hBA hl) 2 (by decide) (by decide)
  have m₀ := atMark M (hBA hm) 2 (by decide) (by decide)
  have n₀ := atMark N (hBA hn) 2 (by decide) (by decide)
  have wt : P L 2=blend (a L) (P L 0) (P L 1) := l₀.1
  have zu : P M 2=blend (a N) (P L 0) (P N 1) := by
    change P N 0 = P L 0 at nx
    change P N 2 = P M 2 at nz
    rw [← nz,← nx]
    exact n₀.1
  have zv : P M 2=blend (a M) (P M 0) (P L 1) := by
    change P M 1 = P L 1 at my
    rw [← my]
    exact m₀.1
  have genuine : det x y z≠0 := by
    intro he
    have hh : D x y z = 0 := he
    simp [m,hh] at hits
  have hit : det p q (P L 3)=0 ∨ det w p (P M 3)=0 ∨ det q w (P N 3)=0 := by
    by_contra! no
    have u : D p q (P L 3)≠0 := no.1
    have v : D w p (P M 3)≠0 := no.2.1
    have s : D q w (P N 3)≠0 := no.2.2
    by_cases f : D x y z=0 <;> simp [m,f,u,v,s] at hits
  obtain ⟨_,v₁,v₂,v₃⟩ := single_class sub dis P good (hBA hl) (hBA hm) (hBA hn)
    my nx nz wt zu zv genuine
  let g := a L/(1-a L)*(1/a M)*(1-a N)
  have eq : g = hol (a L) (a N) (a M) := by dsimp [g,hol]; ring
  have cor : g = -χ L ∨ g=1/χ M-1 ∨ g=1/(χ N-1) := by
    rw [eq]
    rcases hit with h|h|h
    · exact Or.inl (v₁ h)
    · exact Or.inr (Or.inl (v₂ h))
    · exact Or.inr (Or.inr (v₃ h))
  have force : |g|=1 := keep L hl M hm N hn cor
  have clean (i) (hi : i∈B) := off_exception (mem_filter.mp (hBE hi)).2
  rcases cor with h|h|h
  · exact (clean L hl).1 (h ▸ force)
  · exact (clean M hm).2.1 (h ▸ force)
  · exact (clean N hn).2.2 (h ▸ force)

end SignedAreaDiffuse

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H3_R1.H1 := by
  intro ρ hρ
  obtain ⟨δ,η,hδ,hη,n,sel⟩ := SignedAreaDiffuse.no_one_hit ρ hρ
  refine ⟨δ,η,hδ,hη,n,?_⟩
  intro S V large cap sub dis parts A P den good χ diffuse
  obtain ⟨B,hBA,cardB,avoid⟩ := sel S V large cap sub dis parts A P den good diffuse
  refine ⟨B,hBA,cardB,?_⟩
  intro L hl M hm N hn x y w q z p my nx nz D m g hits
  exact (avoid L hl M hm N hn my nx nz hits).elim
