import OMAReductions.R_erdos_811_R1_H2_R1
import Mathlib

-- Erdos811Finite
section


open Finset
open OMA.S_erdos_811

namespace Erdos811Finite

theorem palette_degree {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (hc : Balanced c)
    (v : Fin n) (H : Finset (Fin 6)) :
    (univ.filter (fun w : Fin n => w ≠ v ∧ c s(v,w) ∈ H)).card = H.card * (n/6) := by
  classical
  let S : Finset (Fin n) := univ.filter (· ≠ v)
  have h := sum_card_fiberwise_eq_card_filter S H (fun w => c s(v,w))
  rw [← filter_filter] 
  change (S.filter (fun w => c s(v,w) ∈ H)).card = _
  rw [← h]
  apply sum_const_nat
  intro j _
  simpa [S, filter_filter] using hc v j

/-- Including the diagonal changes a color degree by at most one. -/
theorem column_bounds {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (hc : Balanced c)
    (z : Fin n) (l : Fin 6) :
    n/6 ≤ (univ.filter fun x => c s(x,z) = l).card ∧
    (univ.filter fun x => c s(x,z) = l).card ≤ n/6+1 := by
  classical
  let S := univ.filter fun x => c s(x,z) = l
  have e : S.erase z = univ.filter (fun x => x ≠ z ∧ c s(z,x) = l) := by
    ext x
    simp [S,Sym2.eq_swap (a := x) (b := z)]
  have cnt : (S.erase z).card = n/6 := by rw [e]; exact hc z l
  change n/6 ≤ S.card ∧ S.card ≤ n/6+1
  by_cases hz : z ∈ S
  · have hh := card_erase_add_one hz
    omega
  · rw [erase_eq_of_notMem hz] at cnt
    omega

/-- A completely balanced host of admissible order has a defect in every proposed cut. -/
theorem exists_defect {n : ℕ} (hn : 7 ≤ n) (hadm : n % 6 = 1)
    {c : Sym2 (Fin n) → Fin 6} (hc : Balanced c)
    (H : Finset (Fin 6)) (hH : H.card = 3) (side : Fin n → Bool) :
    ∃ u v, u ≠ v ∧ ¬ (c s(u,v) ∈ H ↔ side u ≠ side v) := by
  classical
  by_contra! h
  have degree (v : Fin n) :
      (univ.filter (fun w => side v ≠ side w)).card = 3 * (n / 6) := by
    rw [← hH, ← palette_degree hc v H]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    by_cases hw : w = v
    · simp [hw]
    · simpa [hw] using (h v w (Ne.symm hw)).symm
  let u : Fin n := ⟨0, by omega⟩
  have hpos : 0 < (univ.filter (fun w => side u ≠ side w)).card := by
    rw [degree]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have huv : side u ≠ side v := (mem_filter.mp hv).2
  have opp : (univ.filter fun w => side v ≠ side w) =
      (univ.filter fun w => ¬ side u ≠ side w) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, not_not]
    cases hu : side u <;> cases hv : side v <;> cases hw : side w <;> simp_all
  have count := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun w => side u ≠ side w)
  rw [← opp, degree, degree] at count
  simp only [card_univ, Fintype.card_fin] at count
  omega

/-- Splitting on the edges incident to one vertex makes its defect relation
    on every opposite pair exactly triangle parity. -/
theorem anchored_parity (p q r : Bool) : (r != (p != q)) = ((p != r) != q) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem rainbow_of_lists {n : ℕ} (c : Sym2 (Fin n) → Fin 6)
    {u a b v x y : Fin n} {i j k l m t : Fin 6}
    (vertices : ([u,a,b,v,x,y] : List (Fin n)).Nodup)
    (colors : ([i,j,k,l,m,t] : List (Fin 6)).Nodup)
    (e₀ : c s(u,a) = i) (e₁ : c s(a,b) = j) (e₂ : c s(b,v) = k)
    (e₃ : c s(v,x) = l) (e₄ : c s(x,y) = m) (e₅ : c s(y,u) = t) :
    ∃ f : Fin 6 → Fin n, RainbowC6 c f := by
  let f : Fin 6 → Fin n := ![u,a,b,v,x,y]
  let g : Fin 6 → Fin 6 := ![i,j,k,l,m,t]
  have asVertices : (fun o : Fin 6 => ([u,a,b,v,x,y] : List (Fin n)).get o) = f := by
    funext o
    fin_cases o <;> rfl
  have asColors : (fun o : Fin 6 => ([i,j,k,l,m,t] : List (Fin 6)).get o) = g := by
    funext o
    fin_cases o <;> rfl
  have cycle : (fun o : Fin 6 => c s(f o,f (o+1))) = g := by
    funext o
    fin_cases o
    exacts [e₀,e₁,e₂,e₃,e₄,e₅]
  refine ⟨f,?_⟩
  change Function.Injective f ∧ Function.Injective (fun o : Fin 6 => c s(f o,f (o+1)))
  rw [cycle,← asVertices,← asColors]
  exact ⟨vertices.injective_get,colors.injective_get⟩

/-- The asymptotic statement follows once one excludes all sequences of
    counterexamples with orders at least the corresponding sequence index. -/
theorem eventual_of_no_sequence
    (exclude : ∀ (n : ℕ → ℕ) (c : (t : ℕ) → Sym2 (Fin (n t)) → Fin 6),
      (∀ t, t+7 ≤ n t) → (∀ t, n t % 6 = 1) → (∀ t, Balanced (c t)) →
      (∀ t f, ¬ RainbowC6 (c t) f) → False) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, n % 6 = 1 →
      ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → ∃ f : Fin 6 → Fin n, RainbowC6 c f := by
  classical
  by_contra! fail
  have h (t : ℕ) := fail (t+7)
  choose n hn hmod c hbal hfree using h
  exact exclude n c hn hmod hbal hfree

end Erdos811Finite

end


-- Erdos811Moments
section


open Finset

namespace Erdos811Moments

/-- Counting a sampled rectangle by either of its two vertex classes. -/
theorem rectangle_transpose {I V R : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [CommSemiring R] (f g : I → V → V → R) :
    ∑ a : I → V, (∑ z, ∏ i, f i (a i) z) * (∑ w, ∏ i, g i (a i) w) =
    ∑ z, ∑ w, ∏ i, ∑ x, f i x z * g i x w := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]

noncomputable def avg {V : Type*} [Fintype V] (h : V → ℝ) : ℝ :=
  (∑ x, h x) / Fintype.card V

theorem avg_const {V : Type*} [Fintype V] [Nonempty V] (t : ℝ) :
    avg (fun _ : V => t) = t := by
  simp [avg, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem avg_sub {V : Type*} [Fintype V] (u v : V → ℝ) :
    avg (fun x => u x-v x) = avg u - avg v := by
  simp [avg, sum_sub_distrib, sub_div]

theorem avg_const_mul {V : Type*} [Fintype V] (t : ℝ) (u : V → ℝ) :
    avg (fun x => t*u x) = t * avg u := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem abs_avg_le {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ)
    {K : ℝ} (h : ∀ x, |f x| ≤ K) : |avg f| ≤ K := by
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    |∑ x, f x| ≤ ∑ x, |f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : V, K := sum_le_sum (fun x _ => h x)
    _ = K * (Fintype.card V : ℝ) := by simp [mul_comm]

theorem avg_rectangle {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (f g : I → V → V → ℝ) :
    avg (fun a : I → V => (avg fun z => ∏ i, f i (a i) z) *
      (avg fun w => ∏ i, g i (a i) w)) =
    avg (fun z => avg (fun w => ∏ i, avg (fun x => f i x z * g i x w))) := by
  classical
  simp only [avg, div_mul_div_comm, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, ← Finset.sum_div, Fintype.card_fun, Nat.cast_pow]
  rw [rectangle_transpose]
  ring

/-- Polarized inclusion-exclusion for the three different edge colors of
    a three-edge walk. Matrix multiplication need not commute. -/
theorem three_color_walks {R : Type*} [Ring R] (a b c : R) :
    a*b*c + a*c*b + b*a*c + b*c*a + c*a*b + c*b*a =
      (a+b+c)^3 -
       ((a^2+b^2+c^2)*(a+b+c) + (a+b+c)*(a^2+b^2+c^2) +
        a*(a+b+c)*a + b*(a+b+c)*b + c*(a+b+c)*c) +
       2*(a^3+b^3+c^3) := by
  noncomm_ring

/-- The distribution at a fixed pair of columns has all entries equal to
    the target whenever the sum of its entry variances vanishes. -/
theorem zero_sum_squares {I : Type*} [Fintype I] {p : I → ℝ} {t : ℝ}
    (h : ∑ i, (p i - t)^2 = 0) (i : I) : p i = t := by
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j-t))).mp h i (mem_univ i)
  nlinarith

end Erdos811Moments

end


-- Erdos811Walks
section


open Matrix Finset

namespace Erdos811Walks

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem left_bound {A B : Matrix V V ℝ} {d k : ℝ} (hk : 0 ≤ k)
    (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, ∑ j, A i j ≤ d)
    (hb : ∀ i j, B i j ≤ k) (i j : V) : (A*B) i j ≤ d*k := by
  calc
    (A*B) i j ≤ ∑ l, A i l * k := by
      rw [Matrix.mul_apply]
      exact sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hb l j) (ha i l))
    _ = (∑ l, A i l)*k := (sum_mul _ _ _).symm
    _ ≤ d*k := mul_le_mul_of_nonneg_right (hd i) hk

omit [DecidableEq V] in
theorem right_bound {A B : Matrix V V ℝ} {d k : ℝ} (hk : 0 ≤ k)
    (ha : ∀ i j, A i j ≤ k) (hb : ∀ i j, 0 ≤ B i j)
    (hd : ∀ j, ∑ i, B i j ≤ d) (i j : V) : (A*B) i j ≤ k*d := by
  calc
    (A*B) i j ≤ ∑ l, k * B l j := by
      rw [Matrix.mul_apply]
      exact sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (ha i l) (hb l j))
    _ = k*(∑ l, B l j) := (mul_sum _ _ _).symm
    _ ≤ k*d := mul_le_mul_of_nonneg_left (hd j) hk

theorem repeated_color_bounds {A H : Matrix V V ℝ} {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ d)
    (col : ∀ j, ∑ i, A i j ≤ d) (cap : ∀ i j, H i j ≤ 1) (i j : V) :
    (A^2*H) i j ≤ d^2 ∧ (H*A^2) i j ≤ d^2 ∧ (A*H*A) i j ≤ d^2 := by
  have ah (i j : V) : (A*H) i j ≤ d := by
    simpa using left_bound (by norm_num : (0:ℝ) ≤ 1) ha row cap i j
  have ha' (i j : V) : (H*A) i j ≤ d := by
    simpa using right_bound (by norm_num : (0:ℝ) ≤ 1) cap ha col i j
  constructor
  · simpa [pow_two, mul_assoc] using left_bound hd ha row ah i j
  constructor
  · simpa [pow_two, ← mul_assoc] using right_bound hd ha' ha col i j
  · simpa [pow_two, mul_assoc] using left_bound hd ha row ha' i j

def rainbow (a b c : Matrix V V ℝ) :=
  a*b*c + a*c*b + b*a*c + b*c*a + c*a*b + c*b*a

/-- The entrywise lower bound for all six orders of three colors. -/
theorem rainbow_bound {a b c : Matrix V V ℝ} {d : ℝ} (hd : 0 ≤ d)
    (valid : ∀ A ∈ ({a,b,c} : Finset (Matrix V V ℝ)),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j ≤ d) ∧ (∀ j, ∑ i, A i j ≤ d))
    (cap : ∀ i j, (a+b+c) i j ≤ 1) (i j : V) :
    ((a+b+c)^3) i j - 9*d^2 + 2*((a^3+b^3+c^3) i j) ≤ rainbow a b c i j := by
  classical
  have bound (A : Matrix V V ℝ) (h : A ∈ ({a,b,c} : Finset _)) :=
    repeated_color_bounds hd (valid A h).1 (valid A h).2.1 (valid A h).2.2 cap i j
  obtain ⟨a1,a2,a3⟩ := bound a (by simp)
  obtain ⟨b1,b2,b3⟩ := bound b (by simp)
  obtain ⟨c1,c2,c3⟩ := bound c (by simp)
  rw [rainbow, Erdos811Moments.three_color_walks]
  simp only [two_mul, add_mul, mul_add, Matrix.add_apply, Matrix.sub_apply] at *
  linarith

/-- Replacing a bounded adjacency matrix by one missing at most D total
    weight at every vertex costs at most three times D times the order
    in the count of three-edge walks between any prescribed endpoints. -/
theorem power_loss {H J : Matrix V V ℝ} {D : ℝ}
    (hH : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1)
    (hJ : ∀ i j, 0 ≤ J i j ∧ J i j ≤ 1)
    (diff : ∀ i j, H i j ≤ J i j)
    (row : ∀ i, ∑ j, (J-H) i j ≤ D)
    (col : ∀ j, ∑ i, (J-H) i j ≤ D) (i j : V) :
    (J^3) i j - (H^3) i j ≤ 3*D*(Fintype.card V : ℝ) := by
  let K := J-H
  have hK (x y : V) : 0 ≤ K x y := sub_nonneg.mpr (diff x y)
  have nH (x : V) : (∑ y, H x y) ≤ (Fintype.card V : ℝ) := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun y _ => (hH x y).2))
  have nJ (y : V) : (∑ x, J x y) ≤ (Fintype.card V : ℝ) := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun x _ => (hJ x y).2))
  have d₀ : 0 ≤ D := (sum_nonneg (fun x _ => hK i x)).trans (row i)
  have KJ (x y : V) : (K*J) x y ≤ D := by
    simpa using left_bound (by norm_num : (0:ℝ) ≤ 1) hK row (fun a b => (hJ a b).2) x y
  have HK (x y : V) : (H*K) x y ≤ D := by
    simpa using right_bound (by norm_num : (0:ℝ) ≤ 1) (fun a b => (hH a b).2) hK col x y
  have a₁ := right_bound d₀ KJ (fun a b => (hJ a b).1) nJ i j
  have a₂ := right_bound d₀ HK (fun a b => (hJ a b).1) nJ i j
  have a₃ := left_bound d₀ (fun a b => (hH a b).1) nH HK i j
  have expand : J^3-H^3 = (K*J)*J+(H*K)*J+H*(H*K) := by
    dsimp [K]
    noncomm_ring
  have e := congrArg (fun M : Matrix V V ℝ => M i j) expand
  simp only [Matrix.sub_apply, Matrix.add_apply] at e
  nlinarith only [a₁,a₂,a₃,e]

def completeParity (side : V → Bool) (crossing : Bool) : Matrix V V ℝ :=
  fun x y => if side y = (side x ^^ crossing) then 1 else 0

def sideCount (side : V → Bool) (b : Bool) : ℕ :=
  (univ.filter (fun x => side x = b)).card

/-- The square of the full parity graph stays within the original part. -/
theorem completeParity_square (side : V → Bool) (crossing : Bool) (x z : V) :
    ((completeParity side crossing)^2) x z =
      if side x = side z then (sideCount side (side x ^^ crossing) : ℝ) else 0 := by
  have identity (a b d e : Bool) : (b = (a ^^ e) ∧ d = (b ^^ e)) ↔ (a = d ∧ b = (a ^^ e)) := by
    cases a <;> cases b <;> cases d <;> cases e <;> simp
  rw [pow_two,Matrix.mul_apply]
  simp only [completeParity]
  by_cases h : side x = side z
  · rw [if_pos h]
    rw [sideCount,Finset.natCast_card_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : side y = (side x ^^ crossing)
    · have hz := (identity (side x) (side y) (side z) crossing).mpr ⟨h,hy⟩
      simp [hy,hz.2]
    · simp [hy]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y _
    by_cases hy : side y = (side x ^^ crossing)
    · simp [hy,Ne.symm h]
    · simp [hy]

theorem completeParity_cube (side : V → Bool) (crossing : Bool) (x z : V) :
    ((completeParity side crossing)^3) x z =
      if side z = (side x ^^ crossing) then
        (sideCount side (side x ^^ crossing) : ℝ) * (sideCount side (side x) : ℝ) else 0 := by
  rw [pow_succ,Matrix.mul_apply]
  simp_rw [completeParity_square]
  by_cases h : side z = (side x ^^ crossing)
  · have count : (sideCount side (side x) : ℝ) =
        ∑ y : V, if side y = side x then (1:ℝ) else 0 := by
      rw [sideCount,Finset.natCast_card_filter]
    rw [if_pos h,count,Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hy : side x = side y
    · simp [completeParity,hy.symm,h]
    · simp [hy,Ne.symm hy]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y _
    by_cases hy : side x = side y
    · simp [completeParity,hy.symm,h]
    · simp [hy]

end Erdos811Walks

end


-- Erdos811Profile
section


open Filter MeasureTheory Finset
open scoped Topology

namespace Erdos811Profile

/-- The ambient compact cube for the word frequencies of k sampled roots. -/
abbrev Profile (k : ℕ) := (Fin k → Fin 6) → Set.Icc (0 : ℝ) 1

noncomputable def empirical {n k : ℕ} (hn : 0 < n)
    (c : Fin n → Fin n → Fin 6) (a : Fin k → Fin n) : Profile k := by
  classical
  intro q
  let S : Finset (Fin n) := univ.filter (fun z => ∀ j, c (a j) z = q j)
  refine ⟨(S.card : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hcard : S.card ≤ n := by simpa using card_le_univ S
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hp).2
  simpa using (Nat.cast_le.mpr hcard : (S.card : ℝ) ≤ n)

noncomputable def law {n : ℕ} (k : ℕ) (hn : 0 < n)
    (c : Fin n → Fin n → Fin 6) : ProbabilityMeasure (Profile k) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let p := (PMF.uniformOfFintype (Fin k → Fin n)).map (empirical hn c)
  exact ⟨p.toMeasure, inferInstance⟩

theorem integral_law {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (f : Profile k → ℝ) (hf : Measurable f) :
    ∫ p, f p ∂(law k hn c : Measure _) =
      ∑ a : Fin k → Fin n, ((n : ℝ)^k)⁻¹ * f (empirical hn c a) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u := PMF.uniformOfFintype (Fin k → Fin n)
  have hm : Measurable (empirical (k := k) hn c) := measurable_of_finite _
  change ∫ p, f p ∂(u.map (empirical hn c)).toMeasure = _
  rw [← PMF.toMeasure_map _ _ hm, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  simp [u, ENNReal.toReal_inv, smul_eq_mul]

theorem empirical_total {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) : ∑ q, ((empirical hn c a q : Set.Icc (0:ℝ) 1) : ℝ) = 1 := by
  classical
  let word (z : Fin n) (j : Fin k) := c (a j) z
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
    (univ : Finset (Fin k → Fin 6)) word
  simp at h
  simp only [empirical, ← sum_div, ← Nat.cast_sum]
  have eqs (q : Fin k → Fin 6) :
      (univ.filter (fun z => ∀ j, c (a j) z = q j)) = univ.filter (fun z => word z = q) := by
    ext z
    simp [word, funext_iff]
  simp_rw [eqs]
  rw [h]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)

def block {n k : ℕ} (c : Fin n → Fin n → Fin 6) (a : Fin k → Fin n)
    (q : Fin k → Fin 6) : Finset (Fin n) := univ.filter (fun z => ∀ j, c (a j) z = q j)

theorem block_snoc {n k : ℕ} (c : Fin n → Fin n → Fin 6) (a : Fin k → Fin n)
    (q : Fin k → Fin 6) (x : Fin n) (l : Fin 6) :
    block c (Fin.snoc a x) (Fin.snoc q l) = (block c a q).filter (fun z => c x z = l) := by
  ext z
  simp [block, Fin.forall_iff_castSucc, and_comm]

theorem empirical_eq {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) (q : Fin k → Fin 6) :
    (empirical hn c a q : ℝ) = (block c a q).card / (n : ℝ) := rfl

theorem empirical_project {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) (q : Fin k → Fin 6) (x : Fin n) :
    ∑ l : Fin 6, (empirical hn c (Fin.snoc a x) (Fin.snoc q l) : ℝ) = empirical hn c a q := by
  classical
  simp_rw [empirical_eq, block_snoc]
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp

noncomputable def parent {k : ℕ} (p : Profile (k+1)) : Profile k :=
  fun q => ⟨min 1 (∑ l : Fin 6, (p (Fin.snoc q l) : ℝ)),
    le_min zero_le_one (sum_nonneg (fun l _ => (p (Fin.snoc q l)).property.1)),min_le_left _ _⟩

theorem continuous_parent (k : ℕ) : Continuous (parent (k := k)) := by
  unfold parent
  fun_prop [Erdos811Profile.parent]

theorem parent_empirical {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) (x : Fin n) :
    parent (empirical hn c (Fin.snoc a x)) = empirical hn c a := by
  funext q
  apply Subtype.ext
  change min 1 _ = _
  rw [empirical_project, min_eq_right (empirical hn c a q).property.2]

/-- Summing a child's word count over new roots counts the same incidence
    pairs starting at a column of the fixed parent word. -/
theorem child_column_count {n k : ℕ} (c : Fin n → Fin n → Fin 6) (a : Fin k → Fin n)
    (q : Fin k → Fin 6) (l : Fin 6) :
    ∑ x : Fin n, (block c (Fin.snoc a x) (Fin.snoc q l)).card =
    ∑ z ∈ block c a q, (univ.filter (fun x : Fin n => c x z = l)).card := by
  classical
  have h (S : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ z ∈ S, if p z then 1 else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) p S)
  simp_rw [block_snoc,h]
  exact Finset.sum_comm

/-- One subsequence works for every fixed number of sampled roots. In the
    application only k = 2, 3, 4 are needed. -/
theorem common_subsequence (orders : ℕ → ℕ) (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Fin (orders t) → Fin (orders t) → Fin 6) :
    ∃ (μ : (k : ℕ) → ProbabilityMeasure (Profile k)) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ k, Tendsto (fun t => law k (pos (φ t)) (c (φ t))) atTop (𝓝 (μ k)) := by
  classical
  let seq (t : ℕ) (k : ℕ) := law k (pos t) (c t)
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq seq
  exact ⟨μ,φ,hφ,tendsto_pi_nhds.mp hlim⟩

end Erdos811Profile

end


-- Erdos811Rectangle
section


open Finset MeasureTheory
open Erdos811Profile Erdos811Moments

namespace Erdos811Rectangle

theorem empirical_indicator {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) (q : Fin k → Fin 6) :
    (empirical hn c a q : ℝ) =
      avg (fun z => ∏ i, (if c (a i) z = q i then (1:ℝ) else 0)) := by
  classical
  rw [empirical_eq]
  unfold avg block
  rw [Fintype.card_fin, Finset.natCast_card_filter]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ i, c (a i) z = q i
  · simp [h]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    exact if_neg hi

theorem empirical_two {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (z w : Fin n) (i j : Fin 6) :
    (empirical hn c ![z,w] ![i,j] : ℝ) =
      avg (fun x => (if c z x = i then (1:ℝ) else 0)*(if c w x = j then 1 else 0)) := by
  simp [empirical_indicator, Fin.prod_univ_two]
  rfl

theorem avg_pair {n : ℕ} (f : (Fin 2 → Fin n) → ℝ) :
    avg (fun z => avg (fun w => f ![z,w])) = avg f := by
  classical
  simp only [avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← sum_div, div_div]
  rw [pow_two]
  congr 1
  rw [← (finTwoArrowEquiv _).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem empirical_rectangle {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (cs : ∀ x z, c x z = c z x) (q r : Fin k → Fin 6) :
    avg (fun a => (empirical hn c a q : ℝ) * (empirical hn c a r : ℝ)) =
      avg (fun b : Fin 2 → Fin n => ∏ i, (empirical hn c b ![q i,r i] : ℝ)) := by
  conv_lhs => simp only [empirical_indicator]
  rw [avg_rectangle (fun i x z => if c x z = q i then (1:ℝ) else 0)
    (fun i x w => if c x w = r i then (1:ℝ) else 0)]
  have inner (z w : Fin n) (i : Fin k) :
      avg (fun x => (if c x z = q i then (1:ℝ) else 0)*(if c x w = r i then 1 else 0)) =
        (empirical hn c ![z,w] ![q i,r i] : ℝ) := by
    rw [empirical_two]
    congr 1
    funext x
    rw [cs x z, cs x w]
  simp_rw [inner]
  exact avg_pair (fun b : Fin 2 → Fin n => ∏ i, (empirical hn c b ![q i,r i] : ℝ))

end Erdos811Rectangle

end


-- Erdos811Sampling
section


open Finset MeasureTheory
open Erdos811Finite Erdos811Profile OMA.S_erdos_811
open Erdos811Moments

namespace Erdos811Sampling

theorem child_mass_bounds {n k : ℕ} (hn : 0 < n) {c : Sym2 (Fin n) → Fin 6}
    (hc : Balanced c) (a : Fin k → Fin n) (q : Fin k → Fin 6) (l : Fin 6) :
    let C := fun x z => c s(x,z)
    let p : ℝ := empirical hn C a q
    let h := ∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)
    ((n/6 : ℕ) : ℝ)*p ≤ h ∧ h ≤ ((n/6 : ℕ) + 1 : ℝ)*p := by
  classical
  let C (x z : Fin n) := c s(x,z)
  let S := block C a q
  let count (z : Fin n) := (univ.filter (fun x => C x z = l)).card
  have bound (z : Fin n) : n/6 ≤ count z ∧ count z ≤ n/6+1 := column_bounds hc z l
  have lo : S.card * (n/6) ≤ ∑ z ∈ S, count z := by
    simpa using (sum_le_sum (s := S) (fun z _ => (bound z).1))
  have hi : ∑ z ∈ S, count z ≤ S.card * (n/6+1) := by
    simpa using (sum_le_sum (s := S) (fun z _ => (bound z).2))
  have eq : (∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)) =
      ((∑ z ∈ S, count z : ℕ) : ℝ) / n := by
    simp_rw [empirical_eq, ← sum_div, ← Nat.cast_sum]
    rw [child_column_count]
  change _ * (empirical hn C a q : ℝ) ≤ _ ∧ _ ≤ _ * (empirical hn C a q : ℝ)
  rw [eq, empirical_eq]
  change _ * ((S.card : ℝ) / n) ≤ _ ∧ _ ≤ _ * ((S.card : ℝ) / n)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hp,
      div_le_div_iff_of_pos_right hp, mul_comm _ (S.card : ℝ), mul_comm _ (S.card : ℝ)]
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem child_average_error {n k : ℕ} (hn : 0 < n) (modulus : n % 6 = 1)
    {c : Sym2 (Fin n) → Fin 6} (hc : Balanced c)
    (a : Fin k → Fin n) (q : Fin k → Fin 6) (l : Fin 6) :
    let C := fun x z => c s(x,z)
    |(∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ))/n -
      (empirical hn C a q : ℝ)/6| ≤ 1/(n:ℝ) := by
  let C (x z : Fin n) := c s(x,z)
  let p : ℝ := empirical hn C a q
  let h := ∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)
  have pn : 0 ≤ p := (empirical hn C a q).property.1
  have pu : p ≤ 1 := (empirical hn C a q).property.2
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have nn : (n:ℝ) = 6*((n/6 : ℕ):ℝ)+1 := by
    exact_mod_cast (show n = 6*(n/6)+1 by omega)
  obtain ⟨lo,hi⟩ := child_mass_bounds hn hc a q l
  change ((n/6 : ℕ) : ℝ)*p ≤ h at lo
  change h ≤ (((n/6 : ℕ) : ℝ)+1)*p at hi
  change |h/n - p/6| ≤ 1/(n:ℝ)
  have eq : h/n - p/6 = (h - (n:ℝ)*p/6)/n := by field_simp
  rw [eq, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le, nn]
  constructor <;> nlinarith

theorem sum_snoc {k : ℕ} {V : Type*} [Fintype V] (f : (Fin (k+1) → V) → ℝ) :
    ∑ b, f b = ∑ x : V, ∑ a : Fin k → V, f (Fin.snoc a x) := by
  classical
  rw [← (Fin.snocEquiv (n := k) (fun _ => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem avg_snoc {k : ℕ} {V : Type*} [Fintype V] (f : (Fin (k+1) → V) → ℝ) :
    avg f = avg (fun a : Fin k → V => avg (fun x : V => f (Fin.snoc a x))) := by
  classical
  simp only [avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Finset.sum_div]
  rw [sum_snoc, Finset.sum_comm, pow_succ]
  ring

theorem integral_law_avg {n k : ℕ} (hn : 0 < n) (C : Fin n → Fin n → Fin 6)
    (f : Profile k → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂(law k hn C : Measure _)) = avg (fun a => f (empirical hn C a)) := by
  classical
  rw [integral_law hn C f hf]
  simp only [avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Finset.mul_sum,
    div_eq_inv_mul]

theorem integrate_parent {n k : ℕ} (hn : 0 < n) (C : Fin n → Fin n → Fin 6)
    (g : Profile k → ℝ) (hg : Measurable g) :
    (∫ p, g (parent p) ∂(law (k+1) hn C : Measure _)) =
      ∫ p, g p ∂(law k hn C : Measure _) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [integral_law_avg hn C (fun p => g (parent p)) (hg.comp (continuous_parent k).measurable),
    integral_law_avg hn C g hg, avg_snoc]
  simp only [parent_empirical, avg_const]

noncomputable def residual {k : ℕ} (g : Profile k → ℝ) (q : Fin k → Fin 6) (l : Fin 6)
    (p : Profile (k+1)) : ℝ :=
  g (parent p) * ((p (Fin.snoc q l) : ℝ) - (parent p q : ℝ)/6)

theorem continuous_residual {k : ℕ} {g : Profile k → ℝ} (hg : Continuous g)
    (q : Fin k → Fin 6) (l : Fin 6) : Continuous (residual g q l) := by
  unfold residual
  fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual]

theorem integral_child_error {n k : ℕ} (hn : 0 < n) (modulus : n % 6 = 1)
    {c : Sym2 (Fin n) → Fin 6} (hc : Balanced c)
    (g : Profile k → ℝ) (hg : Continuous g) {K : ℝ} (hK : ∀ p, |g p| ≤ K)
    (q : Fin k → Fin 6) (l : Fin 6) :
    |∫ p, residual g q l p ∂(law (k+1) hn (fun x z => c s(x,z)) : Measure _)| ≤ K*(1/n) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let C (x z : Fin n) := c s(x,z)
  change |∫ p, residual g q l p ∂(law (k+1) hn C : Measure _)| ≤ _
  rw [integral_law_avg hn C _ (continuous_residual hg q l).measurable, avg_snoc]
  apply abs_avg_le
  intro a
  simp only [residual, parent_empirical, avg_const_mul, avg_sub, avg_const, abs_mul]
  have err := child_average_error hn modulus hc a q l
  have eq : (∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)) / n =
      avg (fun x : Fin n => (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)) := by
    simp [avg]
  change |(∑ x : Fin n, (empirical hn C (Fin.snoc a x) (Fin.snoc q l) : ℝ)) / n -
    (empirical hn C a q : ℝ)/6| ≤ _ at err
  rw [eq] at err
  exact mul_le_mul (hK _) err (abs_nonneg _) (le_trans (abs_nonneg _) (hK (empirical hn C a)))

end Erdos811Sampling

end


-- Erdos811Weights
section


open MeasureTheory Filter
open Erdos811Profile

namespace Erdos811Weights

theorem compact_integrable {k : ℕ} (μ : Measure (Profile k)) [IsFiniteMeasure μ]
    {f : Profile k → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem le_of_continuous_tests {k : ℕ} {μ ν : Measure (Profile k)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (test : ∀ (g : Profile k → ℝ), Continuous g → (∀ p, 0 ≤ g p) →
      (∫ p, g p ∂μ) ≤ ∫ p, g p ∂ν) : μ ≤ ν := by
  have ltTest (g : BoundedContinuousFunction (Profile k) NNReal) :
      (∫⁻ p, g p ∂μ) ≤ ∫⁻ p, g p ∂ν := by
    have hc : Continuous (fun p => (g p : ℝ)) := NNReal.continuous_coe.comp g.continuous
    rw [lintegral_coe_eq_integral g (compact_integrable μ hc),
      lintegral_coe_eq_integral g (compact_integrable ν hc)]
    exact ENNReal.ofReal_le_ofReal (test _ hc (fun p => (g p).property))
  have closed {F : Set (Profile k)} (hF : IsClosed F) : μ F ≤ ν F :=
    le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν) (fun n => ltTest (hF.apprSeq n))
  apply Measure.le_iff.mpr
  intro B hB
  rw [hB.measure_eq_iSup_isCompact]
  exact iSup_le (fun F => iSup_le (fun hFB => iSup_le (fun hF => (closed hF.isClosed).trans
    (measure_mono hFB))))

/-- Continuous parent tests identify the two weighted measures, hence their
    integrals against arbitrary nonnegative measurable functions agree. -/
theorem weighted_parent {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u : Profile (k+1) → ℝ} {v : Profile k → ℝ}
    (hu : Continuous u) (hv : Continuous v) (u₀ : ∀ x, 0 ≤ u x) (v₀ : ∀ p, 0 ≤ v p)
    (test : ∀ (g : Profile k → ℝ), Continuous g →
      (∫ x, g (parent x) * u x ∂ν) = ∫ p, g p * v p ∂μ) :
    (ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p => ENNReal.ofReal (v p)) := by
  let := isFiniteMeasure_withDensity_ofReal (compact_integrable ν hu).2
  let := isFiniteMeasure_withDensity_ofReal (compact_integrable μ hv).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_parent k).aemeasurable g.continuous.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hv.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (u₀ _), ENNReal.toReal_ofReal (v₀ _), smul_eq_mul,
    mul_comm] using test g g.continuous

theorem weighted_parent_lower {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u : Profile (k+1) → ℝ} {v : Profile k → ℝ}
    (hu : Continuous u) (hv : Continuous v) (u₀ : ∀ x, 0 ≤ u x) (v₀ : ∀ p, 0 ≤ v p)
    (test : ∀ (g : Profile k → ℝ), Continuous g → (∀ p, 0 ≤ g p) →
      (∫ p, g p * v p ∂μ) ≤ ∫ x, g (parent x) * u x ∂ν) :
    μ.withDensity (fun p => ENNReal.ofReal (v p)) ≤
      (ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent := by
  let := isFiniteMeasure_withDensity_ofReal (compact_integrable ν hu).2
  let := isFiniteMeasure_withDensity_ofReal (compact_integrable μ hv).2
  apply le_of_continuous_tests
  intro g hg g₀
  rw [integral_map (continuous_parent k).aemeasurable hg.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul hv.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (u₀ _), ENNReal.toReal_ofReal (v₀ _), smul_eq_mul,
    mul_comm] using test g hg g₀

/-- Every positive-mass parent event on which a word is possible lifts to
    child profiles assigning positive mass to its specified extension. -/
theorem positive_extension_of_le {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    {u : Profile (k+1) → ℝ} {v : Profile k → ℝ} (hu : Measurable u) (hv : Measurable v)
    (domination : μ.withDensity (fun p => ENNReal.ofReal (v p)) ≤
      (ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent)
    {B : Set (Profile k)} (measB : MeasurableSet B) (positive : μ B ≠ 0)
    (v_pos : ∀ p ∈ B, 0 < v p) {typical : Profile (k+1) → Prop}
    (htypical : ∀ᵐ x ∂ν, typical x) :
    ∃ x, parent x ∈ B ∧ 0 < u x ∧ typical x := by
  have preimage : μ.withDensity (fun p => ENNReal.ofReal (v p)) B ≤
      ν.withDensity (fun x => ENNReal.ofReal (u x)) (parent ⁻¹' B) := by
    rw [← Measure.map_apply (continuous_parent k).measurable measB]
    exact Measure.le_iff.mp domination B measB
  have restriction :
      ν ({x | 0 < u x} ∩ parent ⁻¹' B) ≠ 0 := by
    intro h
    have zero := (withDensity_apply_eq_zero hu.ennreal_ofReal).2 (by
      simpa only [ENNReal.ofReal_ne_zero_iff] using h)
    have zero' := le_antisymm (preimage.trans_eq zero) bot_le
    rw [withDensity_apply_eq_zero hv.ennreal_ofReal] at zero'
    apply positive (measure_mono_null (fun p hp => ?_) zero')
    exact ⟨ENNReal.ofReal_ne_zero_iff.mpr (v_pos p hp),hp⟩
  by_contra none
  apply restriction
  have h : ∀ᵐ x ∂ν, x ∉ ({x | 0 < u x} ∩ parent ⁻¹' B) := by
    filter_upwards [htypical] with x hx
    rintro ⟨hp, hparent⟩
    exact none ⟨x,hparent,hp,hx⟩
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h

theorem positive_extension {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    {u : Profile (k+1) → ℝ} {v : Profile k → ℝ} (hu : Measurable u) (hv : Measurable v)
    (calibration : (ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p => ENNReal.ofReal (v p)))
    {B : Set (Profile k)} (measB : MeasurableSet B) (positive : μ B ≠ 0)
    (v_pos : ∀ p ∈ B, 0 < v p) {typical : Profile (k+1) → Prop}
    (htypical : ∀ᵐ x ∂ν, typical x) :
    ∃ x, parent x ∈ B ∧ 0 < u x ∧ typical x :=
  positive_extension_of_le ν μ hu hv (le_of_eq calibration.symm) measB positive v_pos htypical

theorem calibrated_event_integral {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {u : Profile (k+1) → ℝ} {v : Profile k → ℝ}
    (hu : Continuous u) (hv : Continuous v) (u₀ : ∀ x, 0 ≤ u x) (v₀ : ∀ p, 0 ≤ v p)
    (calibration : (ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent =
      μ.withDensity (fun p => ENNReal.ofReal (v p)))
    {B : Set (Profile k)} (hB : MeasurableSet B) :
    (∫ x in parent ⁻¹' B, u x ∂ν) = ∫ p in B, v p ∂μ := by
  have scalar := congrArg (fun M : Measure (Profile k) => M B) calibration
  change ((ν.withDensity (fun x => ENNReal.ofReal (u x))).map parent) B =
    (μ.withDensity (fun p => ENNReal.ofReal (v p))) B at scalar
  rw [Measure.map_apply (continuous_parent k).measurable hB,
    withDensity_apply _ (hB.preimage (continuous_parent k).measurable), withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal
      (compact_integrable (ν.restrict (parent ⁻¹' B)) hu) (Eventually.of_forall u₀),
    ← ofReal_integral_eq_lintegral_ofReal
      (compact_integrable (μ.restrict B) hv) (Eventually.of_forall v₀)] at scalar
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg u₀) (integral_nonneg v₀)).mp scalar

end Erdos811Weights

end


-- Erdos811Limit
section


open Filter MeasureTheory
open scoped Topology
open Erdos811Profile Erdos811Sampling OMA.S_erdos_811
open Erdos811Weights

namespace Erdos811Limit

theorem weak_test {k : ℕ} {μ : ProbabilityMeasure (Profile k)}
    {ν : ℕ → ProbabilityMeasure (Profile k)} (hν : Tendsto ν atTop (𝓝 μ))
    {g : Profile k → ℝ} (hg : Continuous g) :
    Tendsto (fun t => ∫ p, g p ∂(ν t : Measure _)) atTop (𝓝 (∫ p, g p ∂(μ : Measure _))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν)
    (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)

section
variable {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))

include conv in
theorem limit_projection {k : ℕ} {g : Profile k → ℝ} (hg : Continuous g) :
    (∫ p, g (parent p) ∂(μ (k+1) : Measure _)) = ∫ p, g p ∂(μ k : Measure _) := by
  have h₁ := weak_test (conv (k+1)) (hg.comp (continuous_parent k))
  have h₂ := weak_test (conv k) hg
  exact tendsto_nhds_unique (h₁.congr (fun t => integrate_parent (pos t) _ g hg.measurable)) h₂

include conv in
theorem limit_calibration (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1)
    (hc : ∀ t, Balanced (c t)) {k : ℕ} {g : Profile k → ℝ} (hg : Continuous g)
    (q : Fin k → Fin 6) (l : Fin 6) :
    (∫ p, residual g q l p ∂(μ (k+1) : Measure _)) = 0 := by
  let G := BoundedContinuousFunction.mkOfCompact (⟨g,hg⟩ : C(Profile k, ℝ))
  have bound (p : Profile k) : |g p| ≤ ‖G‖ := G.norm_coe_le_norm p
  have lim : Tendsto (fun t => ‖G‖ * (1/(orders t:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖G‖)).mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow)
  apply tendsto_nhds_unique (weak_test (conv (k+1)) (continuous_residual hg q l))
  exact squeeze_zero_norm (fun t => integral_child_error (pos t) (modulus t) (hc t)
    g hg bound q l) lim

include conv in
theorem calibrated_measures (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1)
    (hc : ∀ t, Balanced (c t)) {k : ℕ} (q : Fin k → Fin 6) (l : Fin 6) :
    (((μ (k+1) : Measure _).withDensity
      (fun x => ENNReal.ofReal (x (Fin.snoc q l) : ℝ))).map parent) =
    (μ k : Measure _).withDensity (fun p => ENNReal.ofReal ((p q : ℝ)/6)) := by
  apply weighted_parent _ _ (u := fun x => (x (Fin.snoc q l) : ℝ))
    (v := fun p => (p q : ℝ)/6) (by fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual]) (by fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual])
    (fun x => (x _).property.1) (fun p => div_nonneg (p q).property.1 (by norm_num))
  intro g hg
  have cal := limit_calibration pos c conv grow modulus hc hg q l
  have proj := limit_projection pos c conv (g := fun p => g p *((p q : ℝ)/6)) (by fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual])
  rw [← proj]
  have h₁ : Continuous (fun p : Profile (k+1) => g (parent p) * (p (Fin.snoc q l) : ℝ)) := by
    fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual]
  have h₂ : Continuous (fun p : Profile (k+1) => g (parent p) * ((parent p q : ℝ)/6)) := by
    fun_prop [Erdos811Profile.parent, Erdos811Sampling.residual]
  unfold Erdos811Sampling.residual at cal
  simp_rw [mul_sub] at cal
  rw [integral_sub (compact_integrable _ h₁) (compact_integrable _ h₂)] at cal
  exact sub_eq_zero.mp cal

end
end Erdos811Limit

end


-- Erdos811Marginals
section


open Finset MeasureTheory Filter
open Erdos811Profile Erdos811Rectangle Erdos811Moments Erdos811Limit Erdos811Sampling
open Erdos811Finite Erdos811Weights OMA.S_erdos_811
open scoped Topology

namespace Erdos811Marginals

noncomputable def mass {k : ℕ} (p : Profile k) (condition : (Fin k → Fin 6) → Bool) : ℝ :=
  ∑ w ∈ univ.filter (fun w => condition w), (p w : ℝ)

theorem continuous_mass {k : ℕ} (condition : (Fin k → Fin 6) → Bool) :
    Continuous (fun p => mass p condition) := by
  unfold mass
  fun_prop [Erdos811Marginals.mass, Erdos811Profile.parent, Erdos811Sampling.residual]

theorem mass_nonneg {k : ℕ} (p : Profile k) (condition : (Fin k → Fin 6) → Bool) :
    0 ≤ mass p condition := sum_nonneg (fun w _ => (p w).property.1)

theorem empirical_mass {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (a : Fin k → Fin n) (condition : (Fin k → Fin 6) → Bool) :
    mass (empirical hn c a) condition =
      ((univ : Finset (Fin n)).filter (fun z => condition (fun j => c (a j) z))).card / (n:ℝ) := by
  classical
  let word (z : Fin n) (j : Fin k) := c (a j) z
  let F : Finset (Fin k → Fin 6) := univ.filter (fun w => condition w)
  have blocks (w : Fin k → Fin 6) :
      block c a w = univ.filter (fun z => word z = w) := by
    ext z
    simp [block, word, funext_iff]
  suffices ∑ w ∈ F, (block c a w).card =
      ((univ : Finset (Fin n)).filter (fun z => condition (word z))).card by
    simp only [mass, empirical_eq, ← sum_div, ← Nat.cast_sum]
    exact congrArg (fun l : ℕ => (l:ℝ) / n) this
  simp_rw [blocks]
  simpa [F] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) F word

noncomputable def transition {k : ℕ} (p : Profile k) (a b : Fin k) (u v : Fin 6) : ℝ :=
  mass p (fun w => decide (w a = u ∧ w b = v))

theorem continuous_transition {k : ℕ} (a b : Fin k) (u v : Fin 6) :
    Continuous (fun p => transition p a b u v) := continuous_mass _

theorem transition_nonneg {k : ℕ} (p : Profile k) (a b : Fin k) (u v : Fin 6) :
    0 ≤ transition p a b u v := mass_nonneg _ _

theorem finite_transition {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (xs : Fin k → Fin n) (a b : Fin k) (u v : Fin 6) :
    transition (empirical hn c xs) a b u v =
      avg (fun z => if c (xs a) z = u ∧ c (xs b) z = v then (1:ℝ) else 0) := by
  simp only [transition, empirical_mass, decide_eq_true_eq, avg, Fintype.card_fin]
  rw [Finset.natCast_card_filter]

theorem sum_transitions {k : ℕ} (p : Profile k) (a b : Fin k) (u : Fin 6) :
    ∑ v, transition p a b u v = mass p (fun w => decide (w a = u)) := by
  classical
  simp only [transition, mass, Finset.sum_filter, decide_eq_true_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : w a = u <;> simp [h, eq_comm]

theorem transition_swap {k : ℕ} (p : Profile k) (a b : Fin k) (u v : Fin 6) :
    transition p a b u v = transition p b a v u := by
  unfold transition
  congr 1
  funext w
  simp only [and_comm]

theorem pair_word {p : Profile 2} (u v : Fin 6) : transition p 0 1 u v = p ![u,v] := by
  unfold transition mass
  rw [show univ.filter (fun w : Fin 2 → Fin 6 => decide (w 0 = u ∧ w 1 = v) = true) = {![u,v]} by
    ext w
    simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq,mem_singleton]
    constructor
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl,rfl⟩]
  exact sum_singleton _ _

/-- The transitions between any two roots form a doubly stochastic
    coupling after multiplying each cell by six. -/
theorem stochastic_transition {k : ℕ} (p : Profile k)
    (balance : ∀ a u, mass p (fun w => decide (w a = u)) = 1/6) (a b : Fin k) :
    (fun u v => 6*transition p a b u v : Matrix (Fin 6) (Fin 6) ℝ) ∈
      doublyStochastic ℝ (Fin 6) := by
  refine mem_doublyStochastic_iff_sum.2 ⟨?_, ?_, ?_⟩
  · exact fun u v => mul_nonneg (by norm_num) (transition_nonneg p a b u v)
  · intro u
    simp [← mul_sum,sum_transitions,balance]
  · intro v
    simp_rw [transition_swap p a b]
    simp [← mul_sum,sum_transitions,balance]

theorem finite_singleton_error {n k : ℕ} (hn : 0 < n) (modulus : n % 6 = 1)
    {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c) (a : Fin k → Fin n)
    (r : Fin k) (u : Fin 6) :
    |mass (empirical hn (fun x z => c s(x,z)) a) (fun w => decide (w r = u)) - 1/6| ≤ 1/n := by
  simp only [empirical_mass, decide_eq_true_eq]
  let s := (univ : Finset (Fin n)).filter (fun z => c s(a r,z) = u)
  have symm (z : Fin n) : c s(a r,z) = c s(z,a r) := by rw [Sym2.eq_swap]
  obtain ⟨lo,hi⟩ : n/6 ≤ s.card ∧ s.card ≤ n/6+1 := by
    simp only [s,symm]
    exact column_bounds balanced (a r) u
  change |(s.card:ℝ)/n - 1/6| ≤ 1/n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have realLo : ((n/6 : ℕ) : ℝ) ≤ s.card := by exact_mod_cast lo
  have realHi : (s.card:ℝ) ≤ ((n/6 : ℕ) : ℝ)+1 := by exact_mod_cast hi
  have num : (n:ℝ) = 6*((n/6 : ℕ):ℝ)+1 := by
    exact_mod_cast (show n = 6*(n/6)+1 by omega)
  have eq : (s.card:ℝ)/n - 1/6 = ((s.card:ℝ) - (n:ℝ)/6)/n := by field_simp
  rw [eq, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp,abs_le,num]
  constructor <;> linarith

theorem balanced_limit {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6) {k : ℕ}
    {μ : ProbabilityMeasure (Profile k)}
    (conv : Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 μ))
    (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1)
    (hc : ∀ t, Balanced (c t)) (r : Fin k) (u : Fin 6) :
    ∀ᵐ p ∂(μ : Measure _), mass p (fun w => decide (w r = u)) = 1/6 := by
  let f (p : Profile k) := |mass p (fun w => decide (w r = u)) - 1/6|
  have cont : Continuous f := by
    unfold f
    fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Profile.parent, Erdos811Sampling.residual]
  have exactlim := weak_test conv cont
  have zero : Tendsto (fun t => ∫ p, f p ∂(law k (pos t) (fun x z => c t s(x,z)) : Measure _))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t => 1/(orders t:ℝ))
      (fun t => integral_nonneg (fun p => abs_nonneg _)) (fun t => ?_) ?_
    · let : Nonempty (Fin (orders t)) := ⟨⟨0,pos t⟩⟩
      rw [integral_law_avg (pos t) _ f cont.measurable]
      exact le_trans (le_abs_self _) (abs_avg_le _ (fun a => by
        simpa only [f, abs_abs] using finite_singleton_error (pos t) (modulus t) (hc t) a r u))
    · exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow
  have integral_zero := tendsto_nhds_unique exactlim zero
  have ae_zero := (integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _)
    (compact_integrable _ cont)).mp integral_zero
  filter_upwards [ae_zero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp hp)

end Erdos811Marginals

end


-- Erdos811ParityApprox
section


open Finset Erdos811Moments

namespace Erdos811ParityApprox

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

private theorem avg_mono {V : Type*} [Fintype V] {f g : V → ℝ}
    (h : ∀ v, f v ≤ g v) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun v _ => h v)) (Nat.cast_nonneg _)

private theorem avg_add {V : Type*} [Fintype V] (f g : V → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

private theorem avg_swap {V : Type*} [Fintype V] (f : V → V → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

private theorem exists_at_most_avg {V : Type*} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ x, f x ≤ avg f := by
  by_contra! h
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have strict : (∑ _x : V, avg f) < ∑ x, f x := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact sum_lt_sum (fun x _ => (h x).le) ⟨v,mem_univ _,h v⟩
  have total : (∑ _x : V, avg f) = ∑ x, f x := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    unfold avg
    field_simp
  rw [total] at strict
  exact (lt_irrefl _) strict

private theorem mismatch_bound (c r₀ r₁ s₀ s₁ : Bool) :
    bit ((r₀ ^^ s₀) != (r₁ ^^ s₁)) ≤
      bit (c != (r₀ ^^ s₁)) + bit (c != (r₁ ^^ s₀)) := by
  cases c <;> cases r₀ <;> cases r₁ <;> cases s₀ <;> cases s₁ <;> norm_num [bit]

private theorem correction_bound (c r s₀ s₁ b : Bool) :
    bit (c != (s₀ ^^ s₁ ^^ b)) ≤
      bit (c != (r ^^ s₁)) + bit ((r ^^ s₀) != b) := by
  cases c <;> cases r <;> cases s₀ <;> cases s₁ <;> cases b <;> norm_num [bit]

noncomputable def error {V : Type*} [Fintype V] (A : V → V → Bool) (r s : V → Bool) : ℝ :=
  avg (fun x => avg (fun y => bit (A x y != (r x ^^ s y))))

/-- Anchoring the labels at a vertex converts its odd triangle count
    exactly to the number of defective pairs under those labels. -/
theorem cut_of_few_odd {V : Type*} [Fintype V] [Nonempty V] (A : V → V → Bool) :
    ∃ v : V, error A (A v) (A v) ≤
      avg (fun v => avg (fun x => avg (fun y => bit (A v x ^^ A x y ^^ A v y)))) := by
  have identity (a b c : Bool) : (b != (a ^^ c)) = (a ^^ b ^^ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  unfold error
  simp_rw [identity]
  exact exists_at_most_avg _

/-- In a symmetric two-shore coloring, nearly separated row and column
    labels give a symmetric parity cut of no more than triple the error,
    allowing a global sign to accommodate either palette convention. -/
theorem symmetric_approximation {V : Type*} [Fintype V] [Nonempty V]
    (A : V → V → Bool) (hA : ∀ x y, A x y = A y x) (r s : V → Bool) :
    ∃ b : Bool,
      avg (fun x => avg (fun y => bit (A x y != (s x ^^ s y ^^ b)))) ≤ 3*error A r s := by
  let d (x : V) := r x ^^ s x
  let p := avg (fun x => bit (d x))
  have B (a b : Bool) : bit (a != b) = bit a*(1-bit b) + (1-bit a)*bit b := by
    cases a <;> cases b <;> norm_num [bit]
  have ep : avg (fun x => avg (fun y => bit (d x != d y))) = 2*p*(1-p) := by
    have inner (x : V) : avg (fun y => bit (d x != d y)) =
        (1-p)*bit (d x) + p*(1-bit (d x)) := by
      simp only [B, avg_add,avg_const_mul,avg_sub,avg_const]
      change bit (d x)*(1-p) + (1-bit (d x))*p = _
      ring
    simp_rw [inner,avg_add,avg_const_mul,avg_sub,avg_const]
    change (1-p)*p + p*(1-p) = _
    ring
  have eBound : 2*p*(1-p) ≤ 2*error A r s := by
    rw [← ep]
    calc
      _ ≤ avg (fun x => avg (fun y => bit (A x y != (r x ^^ s y)) +
          bit (A x y != (r y ^^ s x)))) := by
        apply avg_mono
        intro x
        apply avg_mono
        intro y
        exact mismatch_bound _ _ _ _ _
      _ = _ := by
        simp only [avg_add]
        have second : avg (fun x => avg (fun y => bit (A x y != (r y ^^ s x)))) =
            error A r s := by
          rw [avg_swap (fun x y => bit (A x y != (r y ^^ s x)))]
          unfold error
          congr 1
          funext y
          congr 1
          funext x
          rw [hA x y]
        rw [second]
        change error A r s + error A r s = _
        ring
  have p0 : 0 ≤ p := by
    unfold p avg
    exact div_nonneg (sum_nonneg (fun _ _ => bit_nonneg _)) (Nat.cast_nonneg _)
  have p1 : p ≤ 1 := by
    rw [← avg_const (V := V) 1]
    apply avg_mono
    intro x
    cases d x <;> norm_num [bit]
  have correct (b : Bool) :
      avg (fun x => avg (fun y => bit (A x y != (s x ^^ s y ^^ b)))) ≤
        error A r s + avg (fun x => bit (d x != b)) := by
    unfold error
    rw [← avg_add]
    apply avg_mono
    intro x
    rw [← avg_const (V := V) (bit (d x != b)), ← avg_add]
    apply avg_mono
    intro y
    exact correction_bound _ _ _ _ _
  by_cases small : p ≤ 1/2
  · refine ⟨false,(correct false).trans ?_⟩
    have eq : avg (fun x => bit (d x != false)) = p := by
      simp [p]
    rw [eq]
    nlinarith [mul_nonneg p0 (show 0 ≤ 1-2*p by linarith)]
  · refine ⟨true,(correct true).trans ?_⟩
    have eq : avg (fun x => bit (d x != true)) = 1-p := by
      have point (x : V) : bit (d x != true) = 1 - bit (d x) := by
        cases d x <;> norm_num [bit]
      simp only [point,avg_sub,avg_const,p]
    rw [eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (show 0 ≤ 2*p-1 by linarith)]

end Erdos811ParityApprox

end


-- Erdos811LimitLower
section


open Finset Filter MeasureTheory
open Erdos811Limit Erdos811Profile Erdos811Sampling Erdos811Weights Erdos811Moments
open scoped Topology

namespace Erdos811LimitLower

/-- A uniform lower bound on extension frequency survives taking a common
    weak limit, as domination of measures on parent profiles. -/
theorem lower_extension {k : ℕ} {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Fin (orders t) → Fin (orders t) → Fin 6)
    {ν : ProbabilityMeasure (Profile (k+1))} {μ : ProbabilityMeasure (Profile k)}
    (convChild : Tendsto (fun t => law (k+1) (pos t) (c t)) atTop (𝓝 ν))
    (convParent : Tendsto (fun t => law k (pos t) (c t)) atTop (𝓝 μ))
    {u : Profile (k+1) → ℝ} (hu : Continuous u) (u₀ : ∀ x, 0 ≤ u x)
    {ε : ℝ} (eps₀ : 0 ≤ ε)
    (uniform : ∀ᶠ t in atTop, ∀ a : Fin k → Fin (orders t),
      ε ≤ avg (fun b => u (empirical (pos t) (c t) (Fin.snoc a b)))) :
    (μ : Measure (Profile k)).withDensity (fun _ => ENNReal.ofReal ε) ≤
      ((ν : Measure (Profile (k+1))).withDensity (fun x => ENNReal.ofReal (u x))).map parent := by
  apply weighted_parent_lower _ _ hu continuous_const u₀ (fun _ => eps₀)
  intro g hg g₀
  apply le_of_tendsto_of_tendsto (weak_test convParent (hg.mul continuous_const))
    (weak_test convChild ((hg.comp (continuous_parent k)).mul hu))
  filter_upwards [uniform] with t h
  change (∫ p, g p*ε ∂(law k (pos t) (c t) : Measure (Profile k))) ≤
      ∫ p, g (parent p)*u p ∂(law (k+1) (pos t) (c t) : Measure (Profile (k+1)))
  rw [integral_law_avg (pos t) _ (fun p => g p*ε) (hg.measurable.mul measurable_const),
      integral_law_avg (pos t) _ (fun p => g (parent p)*u p)
        ((hg.measurable.comp (continuous_parent k).measurable).mul hu.measurable),
      avg_snoc]
  simp only [parent_empirical,avg_const_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun a _ =>
    mul_le_mul_of_nonneg_left (h a) (g₀ _))) (Nat.cast_nonneg _)

theorem parent_support {k : ℕ} (p : Profile (k+1)) (q : Fin k → Fin 6) :
    0 < (parent p q : ℝ) ↔ ∃ i : Fin 6, 0 < (p (Fin.snoc q i) : ℝ) := by
  change 0 < min 1 (∑ i : Fin 6, (p (Fin.snoc q i) : ℝ)) ↔ _
  rw [lt_min_iff]
  simp only [zero_lt_one,true_and]
  simpa only [mem_univ,true_and] using (sum_pos_iff_of_nonneg
    (s := (univ : Finset (Fin 6))) (fun i _ => (p (Fin.snoc q i)).property.1))

end Erdos811LimitLower

end


-- Erdos811Mixed
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Marginals Erdos811Moments Erdos811ParityApprox

namespace Erdos811Mixed

def palette (H : Finset (Fin 6)) (i : Fin 6) : Bool := decide (i ∈ H)

noncomputable def agrees {k : ℕ} (p : Profile k) (H : Finset (Fin 6)) (a b : Fin k) : ℝ :=
  mass p (fun q => palette H (q a) == palette H (q b))

noncomputable def differs {k : ℕ} (p : Profile k) (H : Finset (Fin 6)) (a b : Fin k) : ℝ :=
  mass p (fun q => palette H (q a) != palette H (q b))

noncomputable def mixed {k : ℕ} (p : Profile k) (H : Finset (Fin 6)) (a b : Fin k) : ℝ :=
  min (agrees p H a b) (differs p H a b)

theorem continuous_mixed {k : ℕ} (H : Finset (Fin 6)) (a b : Fin k) :
    Continuous (fun p => mixed p H a b) := by
  unfold mixed agrees differs
  fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811Sampling.residual]

theorem mixed_nonneg {k : ℕ} (p : Profile k) (H : Finset (Fin 6)) (a b : Fin k) :
    0 ≤ mixed p H a b :=
  le_min (mass_nonneg _ _) (mass_nonneg _ _)

/-- Selecting the best of the two row labels gives exactly the mean
    minimum of the agreement and disagreement probabilities. -/
theorem mixed_lower_finite {k n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (cs : ∀ x y, c x y = c y x) (a : Fin k → Fin n)
    (H : Finset (Fin 6)) (r : Fin k) {δ : ℝ}
    (distance : ∀ s : Fin n → Bool, ∀ e : Bool,
      δ ≤ avg (fun x => avg (fun y => bit (palette H (c x y) != (s x ^^ s y ^^ e))))) :
    δ/3 ≤ avg (fun b => mixed (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A (x y : Fin n) := palette H (c x y)
  let ref (y : Fin n) := A (a r) y
  let err (x : Fin n) (b : Bool) := avg (fun y => bit (A x y != (b ^^ ref y)))
  let row (x : Fin n) : Bool := decide (err x true < err x false)
  have optimal (x : Fin n) : err x (row x) = min (err x true) (err x false) := by
    by_cases h : err x true < err x false
    · simp [row,h,min_eq_left h.le]
    · simp [row,h,min_eq_right (le_of_not_gt h)]
  have trueSide (b : Fin n) :
      agrees (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k) = err b true := by
    have identity (P Q : Bool) :
        (if (P == Q) then (1:ℝ) else 0) = bit (Q != (true ^^ P)) := by
      cases P <;> cases Q <;> rfl
    unfold agrees err
    rw [empirical_mass, Finset.natCast_card_filter]
    simp only [avg,Fintype.card_fin,Fin.snoc_castSucc,Fin.snoc_last,identity,A,ref]
  have falseSide (b : Fin n) :
      differs (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k) = err b false := by
    have identity (P Q : Bool) :
        (if (P != Q) then (1:ℝ) else 0) = bit (Q != (false ^^ P)) := by
      cases P <;> cases Q <;> rfl
    unfold differs err
    rw [empirical_mass, Finset.natCast_card_filter]
    simp only [avg,Fintype.card_fin,Fin.snoc_castSucc,Fin.snoc_last,identity,A,ref]
  obtain ⟨e, bound⟩ := symmetric_approximation A (fun x y => by rw [show A x y = A y x by
    unfold A; rw [cs x y]]) row ref
  have eq : error A row ref = avg (fun b =>
      mixed (empirical hn c (Fin.snoc a b)) H r.castSucc (Fin.last k)) := by
    unfold error
    congr 1
    funext b
    change err b (row b) = _
    rw [optimal,mixed,trueSide,falseSide]
  have low := (distance ref e).trans bound
  rw [eq] at low
  linarith

end Erdos811Mixed

end


-- Erdos811Core
section


open Finset Matrix
open OMA.S_erdos_811
open Erdos811Moments Erdos811ParityApprox Erdos811Mixed

namespace Erdos811Core

def defects {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (H : Finset (Fin 6))
    (side : Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => w ≠ v ∧ ¬ (c s(v,w) ∈ H ↔ side w ≠ side v))

def neighbors {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (v : Fin n) (i : Fin 6) : Finset (Fin n) :=
  univ.filter (fun w => w ≠ v ∧ c s(v,w) = i)

def correctNeighbors {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (H : Finset (Fin 6))
    (side : Fin n → Bool) (S : Finset (Fin n)) (v : Fin n) (i : Fin 6) : Finset (Fin n) :=
  neighbors c v i ∩ (S \ defects c H side v)

theorem core_color_degree {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (S : Finset (Fin n)) (v : Fin n) (i : Fin 6) :
    (correctNeighbors c H side S v i).card ≤ n/6 ∧
      n/6 ≤ (correctNeighbors c H side S v i).card + (defects c H side v).card + Sᶜ.card := by
  let N := neighbors c v i
  let G := correctNeighbors c H side S v i
  let D := defects c H side v
  have hN : N.card = n/6 := balanced v i
  have sub : G ⊆ N := inter_subset_left
  have loss : N \ G ⊆ D ∪ Sᶜ := by
    intro w hw
    change w ∈ N \ (N ∩ (S \ D)) at hw
    simp only [mem_sdiff,mem_inter,mem_union,mem_compl] at hw ⊢
    tauto
  have loss_card := (card_le_card loss).trans (card_union_le D Sᶜ)
  have partition : (N \ G).card + G.card = N.card := card_sdiff_add_card_eq_card sub
  have upper := card_le_card sub
  change G.card ≤ n/6 ∧ n/6 ≤ G.card + D.card + Sᶜ.card
  omega

theorem correctNeighbor_side {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (H : Finset (Fin 6))
    (side : Fin n → Bool) (S : Finset (Fin n)) (v : Fin n) (i : Fin 6)
    {w : Fin n} (hw : w ∈ correctNeighbors c H side S v i) :
    (i ∈ H ↔ side w ≠ side v) := by
  obtain ⟨neighbor,good⟩ := mem_inter.mp hw
  obtain ⟨_,notDefect⟩ := mem_sdiff.mp good
  obtain ⟨distinct,hue⟩ := (mem_filter.mp neighbor).2
  simp only [defects,mem_filter,mem_univ,true_and] at notDefect
  exact hue ▸ (show c s(v,w) ∈ H ↔ side w ≠ side v by tauto)

theorem core_sides_close {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c)
    (H : Finset (Fin 6)) (hH : H.card = 3) (side : Fin n → Bool) (v : Fin n) :
    let width := (univ.filter (fun w => side w ≠ side v)).card
    width ≤ 3*(n/6) + (defects c H side v).card ∧ 3*(n/6) ≤ width + (defects c H side v).card := by
  let P := (univ : Finset (Fin n)).filter (fun w => w ≠ v ∧ c s(v,w) ∈ H)
  let Q := (univ : Finset (Fin n)).filter (fun w => side w ≠ side v)
  let D := defects c H side v
  have hp : P.card = 3*(n/6) := by rw [← hH]; exact Erdos811Finite.palette_degree balanced v H
  have difference₁ : P \ Q ⊆ D := by
    intro w hw
    simp only [P,Q,D,defects,mem_sdiff,mem_filter,mem_univ,true_and] at hw ⊢
    tauto
  have difference₂ : Q \ P ⊆ D := by
    intro w hw
    simp only [P,Q,D,defects,mem_sdiff,mem_filter,mem_univ,true_and] at hw ⊢
    have identity : w ≠ v := fun h => hw.1 (congrArg side h)
    tauto
  have gain := card_le_card difference₁
  have loss := card_le_card difference₂
  have distribute (A B : Finset (Fin n)) : A \ (A ∩ B) = A \ B := by
    ext w
    simp only [mem_sdiff,mem_inter]
    tauto
  have pSplit : (P \ Q).card + (P∩Q).card = P.card := by
    rw [← distribute P Q]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have qSplit : (Q \ P).card + (P∩Q).card = Q.card := by
    rw [inter_comm P Q]
    rw [← distribute Q P]
    exact card_sdiff_add_card_eq_card inter_subset_left
  change Q.card ≤ 3*(n/6)+D.card ∧ 3*(n/6) ≤ Q.card+D.card
  omega

def core {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (H : Finset (Fin 6))
    (side : Fin n → Bool) (D : ℕ) : Finset (Fin n) :=
  univ.filter (fun x => (defects c H side x).card ≤ D)

theorem core_discard_bound {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (H : Finset (Fin 6))
    (side : Fin n → Bool) (D : ℕ) :
    (D+1)*(core c H side D)ᶜ.card ≤ ∑ x, (defects c H side x).card := by
  calc
    (D+1)*(core c H side D)ᶜ.card =
        ∑ _x ∈ (core c H side D)ᶜ, (D+1) := by simp [mul_comm]
    _ ≤ ∑ x ∈ (core c H side D)ᶜ, (defects c H side x).card := by
      apply sum_le_sum
      intro x hx
      simp only [mem_compl,core,mem_filter,mem_univ,true_and,not_le] at hx
      omega
    _ ≤ ∑ x, (defects c H side x).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem defect_total_bound {n : ℕ} (hn : 0 < n) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) :
    (∑ x, ((defects c H side x).card : ℝ)) ≤
      error (fun x y => palette H (c s(x,y))) side side * (n:ℝ)^2 := by
  have point (x y : Fin n) :
      (if y ≠ x ∧ ¬ (c s(x,y) ∈ H ↔ side y ≠ side x) then (1:ℝ) else 0) ≤
        bit (palette H (c s(x,y)) != (side x ^^ side y)) := by
    by_cases h : c s(x,y) ∈ H
    all_goals
      cases hs : side x <;> cases ht : side y <;>
        simp [bit,palette,h,hs,ht] <;> split <;> norm_num
  have ev : error (fun x y => palette H (c s(x,y))) side side * (n:ℝ)^2 =
      ∑ x, ∑ y, bit (palette H (c s(x,y)) != (side x ^^ side y)) := by
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [error,avg,Fintype.card_fin, ← sum_div]
    field_simp
  rw [ev]
  apply sum_le_sum
  intro x _
  rw [defects,Finset.natCast_card_filter]
  exact sum_le_sum (fun y _ => point x y)

/-- A set with many edges per vertex has a large neighborhood when each
    vertex on the other shore can receive only a limited number of edges. -/
theorem large_neighborhood {U V : Type*} [DecidableEq U] [DecidableEq V]
    (S : Finset U) (T : Finset V) (r : U → V → Prop) [DecidableRel r]
    {lo hi : ℕ} (row : ∀ x ∈ S, lo ≤ (T.filter (fun y => r x y)).card)
    (col : ∀ y ∈ T, (S.filter (fun x => r x y)).card ≤ hi) :
    S.card*lo ≤ (T.filter (fun y => ∃ x ∈ S, r x y)).card*hi := by
  classical
  have count : (∑ x ∈ S, (T.filter (fun y => r x y)).card) =
      ∑ y ∈ T, (S.filter (fun x => r x y)).card := by
    have l (x : U) : (T.filter (r x)).card = ∑ y ∈ T, if r x y then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) (r x) T)
    have rgt (y : V) : (S.filter (fun x => r x y)).card = ∑ x ∈ S, if r x y then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) (fun x => r x y) S)
    simp_rw [l,rgt]
    exact sum_comm
  have restrict : (∑ y ∈ T, (S.filter (fun x => r x y)).card) =
      ∑ y ∈ T.filter (fun y => ∃ x ∈ S, r x y), (S.filter (fun x => r x y)).card := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hNot
    have empty : S.filter (fun x => r x y) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      obtain ⟨hxS,hxy⟩ := mem_filter.mp hx
      exact hNot (mem_filter.mpr ⟨hy,⟨x,hxS,hxy⟩⟩)
    simp [empty]
  calc
    S.card*lo = ∑ _x ∈ S, lo := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, (T.filter (fun y => r x y)).card := sum_le_sum row
    _ = ∑ y ∈ T.filter (fun y => ∃ x ∈ S, r x y), (S.filter (fun x => r x y)).card :=
      count.trans restrict
    _ ≤ ∑ _y ∈ T.filter (fun y => ∃ x ∈ S, r x y), hi :=
      sum_le_sum (fun y hy => col y (mem_filter.mp hy).1)
    _ = _ := by simp [mul_comm]

end Erdos811Core

end


-- Erdos811DenseWalks
section


open Finset

namespace Erdos811DenseWalks

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Discarding low-degree vertices on each shore gives a lower bound for
    weighted three-edge walks joined by a central edge. -/
theorem three_walk_density (A : V → W → ℝ) (hA : ∀ i j, 0 ≤ A i j) {t : ℝ}
    (ht : 0 ≤ t) :
    let r : V → ℝ := fun i => ∑ j, A i j
    let s : W → ℝ := fun j => ∑ i, A i j
    t^2 * ((∑ i, r i) - ((Fintype.card V : ℝ) + (Fintype.card W : ℝ))*t) ≤
      ∑ i, ∑ j, r i * A i j * s j := by
  classical
  dsimp only
  let r : V → ℝ := fun i => ∑ j, A i j
  let s : W → ℝ := fun j => ∑ i, A i j
  change t^2 * ((∑ i, r i) - ((Fintype.card V : ℝ) + (Fintype.card W : ℝ))*t) ≤
      ∑ i, ∑ j, r i * A i j * s j
  have hr (i : V) : 0 ≤ r i := sum_nonneg (fun j _ => hA i j)
  have hs (j : W) : 0 ≤ s j := sum_nonneg (fun i _ => hA i j)
  let rowLow (i : V) (j : W) := if r i < t then A i j else 0
  let colLow (i : V) (j : W) := if s j < t then A i j else 0
  have point (i : V) (j : W) :
      t^2 * A i j ≤ r i * A i j * s j + t^2*rowLow i j + t^2*colLow i j := by
    by_cases hri : r i < t <;> by_cases hsj : s j < t
    all_goals simp only [rowLow,colLow,hri,hsj,if_true,if_false,mul_zero,add_zero]
    · nlinarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j),mul_nonneg (sq_nonneg t) (hA i j)]
    · linarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j)]
    · linarith [mul_nonneg (mul_nonneg (hr i) (hA i j)) (hs j)]
    · have h := mul_le_mul (le_of_not_gt hri) (le_of_not_gt hsj) ht (hr i)
      nlinarith [mul_le_mul_of_nonneg_right h (hA i j)]
  have lr (i : V) : (∑ j, rowLow i j) ≤ t := by
    by_cases h : r i < t
    · simpa [rowLow,h,r] using h.le
    · simp [rowLow,h,ht]
  have ls (j : W) : (∑ i, colLow i j) ≤ t := by
    by_cases h : s j < t
    · simpa [colLow,h,s] using h.le
    · simp [colLow,h,ht]
  have hrSum : (∑ i, ∑ j, rowLow i j) ≤ (Fintype.card V : ℝ)*t := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun i _ => lr i))
  have hsSum : (∑ i, ∑ j, colLow i j) ≤ (Fintype.card W : ℝ)*t := by
    rw [sum_comm]
    simpa using (sum_le_sum (s := (univ : Finset W)) (fun j _ => ls j))
  have sumBound := sum_le_sum (s := (univ : Finset V))
    (fun i _ => sum_le_sum (s := (univ : Finset W)) (fun j _ => point i j))
  simp only [sum_add_distrib,← mul_sum] at sumBound
  change t^2 * (∑ i, r i) ≤ _ at sumBound
  nlinarith only [sumBound,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hrSum),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsSum)]

theorem three_walk_count (A : V → W → ℝ) :
    (∑ x, ∑ y, ∑ u, ∑ v, A x u * A v u * A v y) =
      ∑ v, ∑ u, (∑ y, A v y) * A v u * (∑ x, A x u) := by
  let reverse : V × (W × (W × V)) ≃ V × (W × (W × V)) :=
    { toFun := fun ⟨a,b,c,d⟩ => ⟨d,c,b,a⟩
      invFun := fun ⟨a,b,c,d⟩ => ⟨d,c,b,a⟩
      left_inv := fun ⟨_,_,_,_⟩ => rfl
      right_inv := fun ⟨_,_,_,_⟩ => rfl }
  let G (s : V × (W × (W × V))) := A s.1 s.2.2.1 *
    A s.2.2.2 s.2.2.1 * A s.2.2.2 s.2.1
  have h := (reverse.sum_comp G).symm
  simp only [G,reverse,Fintype.sum_prod_type,Equiv.coe_fn_mk] at h
  rw [h]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem three_walk_density_endpoints (A : V → W → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * ((∑ i, ∑ j, A i j) - ((Fintype.card V : ℝ) + (Fintype.card W : ℝ))*t) ≤
      ∑ x, ∑ y, ∑ u, ∑ v, A x u * A v u * A v y := by
  rw [three_walk_count]
  exact three_walk_density A hA ht

theorem matrix_cube_count [DecidableEq V] (A : Matrix V V ℝ) (x y : V) :
    (A^3) x y = ∑ u, ∑ v, A x u * A u v * A v y := by
  rw [pow_succ,pow_two,Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  exact sum_comm

theorem dense_mono_walks [DecidableEq V] (A : Matrix V V ℝ)
    (symmetric : ∀ x y, A x y = A y x) (nonnegative : ∀ x y, 0 ≤ A x y)
    (S T : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * ((∑ i ∈ S, ∑ j ∈ T, A i j) - ((S.card : ℝ)+(T.card : ℝ))*t) ≤
      ∑ x ∈ S, ∑ y ∈ T, (A^3) x y := by
  have density := three_walk_density_endpoints
    (fun (x : S) (y : T) => A x y) (fun x y => nonnegative x y) ht
  have subtypeSum (U : Finset V) (f : V → ℝ) :
      (∑ x : U, f x) = ∑ x ∈ U, f x := by
    rw [Finset.univ_eq_attach,Finset.sum_attach]
  have doubleSum (U Z : Finset V) (f : V → V → ℝ) :
      (∑ u : U, ∑ z : Z, f u z) = ∑ u ∈ U, ∑ z ∈ Z, f u z := by
    calc
      _ = ∑ u : U, ∑ z ∈ Z, f u z := sum_congr rfl (fun u _ => subtypeSum Z (f u))
      _ = _ := subtypeSum U (fun u => ∑ z ∈ Z, f u z)
  have restricted (x y : V) :
      (∑ u : T, ∑ v : S, A x u * A v u * A v y) =
      ∑ u ∈ T, ∑ v ∈ S, A x u * A v u * A v y :=
    doubleSum T S (fun u v => A x u * A v u * A v y)
  simp only [Fintype.card_coe] at density
  rw [doubleSum S T (fun x y => A x y)] at density
  simp_rw [restricted] at density
  rw [doubleSum S T (fun x y => ∑ u ∈ T, ∑ v ∈ S, A x u * A v u * A v y)] at density
  refine density.trans ?_
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [matrix_cube_count]
  have same :
      (∑ u ∈ T, ∑ v ∈ S, A x u * A v u * A v y) =
      ∑ u ∈ T, ∑ v ∈ S, A x u * A u v * A v y := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [symmetric v u]
  rw [same]
  calc
    _ ≤ ∑ u ∈ T, ∑ v, A x u * A u v * A v y := by
      apply sum_le_sum
      intro u _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
        mul_nonneg (mul_nonneg (nonnegative x u) (nonnegative u v)) (nonnegative v y))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ =>
      sum_nonneg (fun v _ => mul_nonneg (mul_nonneg (nonnegative x u) (nonnegative u v)) (nonnegative v y)))

end Erdos811DenseWalks

end


-- Erdos811WalkAvoidance
section


open Finset Matrix Erdos811Walks

namespace Erdos811WalkAvoidance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most two times the forbidden set size times the order pairs of
    internal vertices meet a forbidden vertex, for fixed endpoints. -/
theorem walk_bound (A B C : Matrix V V ℝ) (F : Finset V) (x y : V)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (absent : ∀ u ∉ F, ∀ v ∉ F, ¬ (0 < A x u ∧ 0 < B u v ∧ 0 < C v y)) :
    (A*B*C) x y ≤ 2*(F.card : ℝ)*(Fintype.card V : ℝ) := by
  let bad (z : V) : ℝ := if z ∈ F then 1 else 0
  have bad_count : ∑ z, bad z = F.card := by
    simp [bad]
  have point (u v : V) : A x u * B u v * C v y ≤ bad u + bad v := by
    have cap : A x u * B u v * C v y ≤ 1 := by
      have h := mul_le_mul (hA x u).2 (hB u v).2 (hB u v).1 (by norm_num : (0:ℝ) ≤ 1)
      simpa using mul_le_mul h (hC v y).2 (hC v y).1 (by norm_num : (0:ℝ) ≤ 1*1)
    by_cases hU : u ∈ F <;> by_cases hV : v ∈ F
    · norm_num [bad,hU,hV]; linarith
    · simpa [bad,hU,hV] using cap
    · simpa [bad,hU,hV] using cap
    · have zero : A x u * B u v * C v y ≤ 0 := by
        by_contra! pos
        obtain ⟨ab,c⟩ := mul_ne_zero_iff.mp pos.ne'
        obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ab
        exact absent u hU v hV ⟨lt_of_le_of_ne (hA x u).1 a.symm,
          lt_of_le_of_ne (hB u v).1 b.symm,lt_of_le_of_ne (hC v y).1 c.symm⟩
      simpa [bad,hU,hV] using zero
  have sum_bound : (∑ u, ∑ v, A x u * B u v * C v y) ≤ ∑ u, ∑ v, (bad u + bad v) :=
    sum_le_sum (fun u _ => sum_le_sum (fun v _ => point u v))
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_bound.trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,bad_count,
    ← Finset.mul_sum]
  ring

def hasWalk (A B C : Matrix V V ℝ) (F : Finset V) (x y : V) : Prop :=
  ∃ u ∉ F, ∃ v ∉ F, 0 < A x u ∧ 0 < B u v ∧ 0 < C v y

/-- A sufficiently large distinct-color walk count supplies a walk in
    some order of the three colors whose internal vertices avoid F. -/
theorem rainbow_avoids (A B C : Matrix V V ℝ) (F : Finset V) (x y : V)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (positive : 12*(F.card : ℝ)*(Fintype.card V : ℝ) < rainbow A B C x y) :
    hasWalk A B C F x y ∨ hasWalk A C B F x y ∨ hasWalk B A C F x y ∨
      hasWalk B C A F x y ∨ hasWalk C A B F x y ∨ hasWalk C B A F x y := by
  by_contra! no
  obtain ⟨abc,acb,bac,bca,cab,cba⟩ := no
  have out (M N P : Matrix V V ℝ)
      (m : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (n : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1)
      (p : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) (h : ¬ hasWalk M N P F x y) :=
    walk_bound M N P F x y m n p (fun u hu v hv hpositive => h ⟨u,hu,v,hv,hpositive⟩)
  simp only [rainbow,Matrix.add_apply] at positive
  linarith only [positive,out A B C hA hB hC abc,out A C B hA hC hB acb,
    out B A C hB hA hC bac,out B C A hB hC hA bca,
    out C A B hC hA hB cab,out C B A hC hB hA cba]

end Erdos811WalkAvoidance

end


-- Erdos811DenseRainbow
section


open Finset Matrix Erdos811DenseWalks Erdos811Walks

namespace Erdos811DenseRainbow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A dense monochromatic bipartite submatrix offsets the worst-case
    repeated-color correction in the count of rainbow three-step walks. -/
theorem aggregate_rainbow (A B C : Matrix V V ℝ) {d t loss : ℝ} (hd : 0 ≤ d)
    (ht : 0 ≤ t) (S T : Finset V)
    (valid : ∀ M ∈ ({A,B,C} : Finset (Matrix V V ℝ)),
      (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j ≤ d) ∧ (∀ j, ∑ i, M i j ≤ d))
    (cap : ∀ i j, (A+B+C) i j ≤ 1) (symmetricA : ∀ x y, A x y = A y x)
    (walks : ∀ x ∈ S, ∀ y ∈ T, 9*d^2-loss ≤ ((A+B+C)^3) x y) :
    2*t^2*((∑ x ∈ S, ∑ y ∈ T, A x y) - ((S.card : ℝ)+(T.card : ℝ))*t) -
      loss*(S.card : ℝ)*(T.card : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ T, rainbow A B C x y := by
  classical
  have nonnegCube {M : Matrix V V ℝ} (h : ∀ i j, 0 ≤ M i j) (x y : V) : 0 ≤ (M^3) x y := by
    rw [matrix_cube_count]
    exact sum_nonneg (fun u _ => sum_nonneg (fun v _ => mul_nonneg (mul_nonneg (h x u) (h u v)) (h v y)))
  have lower (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) :
      2*(A^3) x y-loss ≤ rainbow A B C x y := by
    have bound := rainbow_bound hd valid cap x y
    have b₀ := nonnegCube (M := B) (valid B (by simp)).1 x y
    have c₀ := nonnegCube (M := C) (valid C (by simp)).1 x y
    simp only [Matrix.add_apply] at bound
    linarith [walks x hx y hy]
  have sumLower : (∑ x ∈ S, ∑ y ∈ T, (2*(A^3) x y-loss)) ≤ ∑ x ∈ S, ∑ y ∈ T, rainbow A B C x y :=
    sum_le_sum (fun x hx => sum_le_sum (fun y hy => lower x hx y hy))
  have density := dense_mono_walks A symmetricA (valid A (by simp)).1 S T ht
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at sumLower
  nlinarith only [sumLower,density]

omit [DecidableEq V] in
/-- A lower bound on the sum of walk counts remains useful when each
    right endpoint rules out a bounded number of left endpoints. -/
theorem exists_allowed_endpoints (S T : Finset V) (forbidden : V → Finset V)
    (count : V → V → ℝ) {maxCount threshold : ℝ} (hMax : 0 ≤ maxCount) (hThreshold : 0 ≤ threshold)
    (K : ℕ) (size : ∀ y ∈ T, (forbidden y).card ≤ K) (cap : ∀ x y, count x y ≤ maxCount)
    (many : (T.card : ℝ)*((S.card : ℝ)*threshold+(K : ℝ)*maxCount) <
      ∑ x ∈ S, ∑ y ∈ T, count x y) :
    ∃ x ∈ S, ∃ y ∈ T, x ∉ forbidden y ∧ threshold < count x y := by
  classical
  by_contra! all
  have one (y : V) (hy : y ∈ T) :
      (∑ x ∈ S, count x y) ≤ (S.card : ℝ)*threshold+(K : ℝ)*maxCount := by
    have point (x : V) (hx : x ∈ S) :
        count x y ≤ threshold + (if x ∈ forbidden y then maxCount else 0) := by
      by_cases h : x ∈ forbidden y
      · simp only [h,if_true]
        linarith [cap x y]
      · simpa [h] using all x hx y hy h
    have card : ((S ∩ forbidden y).card : ℝ) ≤ K := by
      exact_mod_cast (card_le_card inter_subset_right).trans (size y hy)
    calc
      _ ≤ ∑ x ∈ S, (threshold + (if x ∈ forbidden y then maxCount else 0)) :=
        sum_le_sum point
      _ = (S.card : ℝ)*threshold + ((S ∩ forbidden y).card : ℝ)*maxCount := by
        simp [sum_add_distrib,nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right card hMax) _
  rw [sum_comm] at many
  have e : (∑ y ∈ T, ∑ x ∈ S, count x y) ≤
      ∑ _y ∈ T, ((S.card : ℝ)*threshold+(K : ℝ)*maxCount) := sum_le_sum one
  simp only [sum_const,nsmul_eq_mul] at e
  exact (not_lt_of_ge e) many

end Erdos811DenseRainbow

end


-- Erdos811CoreMatrices
section


open Finset Matrix Erdos811Core Erdos811Walks
open OMA.S_erdos_811

namespace Erdos811CoreMatrices

def colorsIn (H : Finset (Fin 6)) (crossing : Bool) : Finset (Fin 6) :=
  if crossing then H else Hᶜ

theorem colorsIn_card (H : Finset (Fin 6)) (hH : H.card = 3) (crossing : Bool) :
    (colorsIn H crossing).card = 3 := by
  cases crossing <;> simp [colorsIn,hH,Finset.card_compl]

def adjacency {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (crossing : Bool) (hue : Fin 6) : Matrix S S ℝ :=
  fun x y => if (x : Fin n) ≠ y ∧ c s(x,y) = hue ∧ side y = (side x ^^ crossing)
    then 1 else 0

theorem adjacency_symm {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (crossing : Bool) (hue : Fin 6) (x y : S) :
    adjacency S c side crossing hue x y = adjacency S c side crossing hue y x := by
  have flip (a b k : Bool) : (a = (b ^^ k)) ↔ (b = (a ^^ k)) := by
    cases a <;> cases b <;> cases k <;> decide
  unfold adjacency
  rw [show c s(↑x,↑y) = c s(↑y,↑x) from congrArg c Sym2.eq_swap]
  simp only [ne_comm (a := (x : Fin n)) (b := (y : Fin n)),flip (side y) (side x) crossing]

theorem adjacency_bounds {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (crossing : Bool) (hue : Fin 6) (x y : S) :
    0 ≤ adjacency S c side crossing hue x y ∧ adjacency S c side crossing hue x y ≤ 1 := by
  unfold adjacency
  split <;> norm_num

theorem adjacency_degree {n : ℕ} (S : Finset (Fin n)) {c : Sym2 (Fin n) → Fin 6}
    (balanced : Balanced c) (side : Fin n → Bool) (crossing : Bool) (hue : Fin 6) (x : S) :
    (∑ y, adjacency S c side crossing hue x y) ≤ ((n/6 : ℕ) : ℝ) := by
  change ∑ y : S, (if (x : Fin n) ≠ y ∧ c s(x,y) = hue ∧ side y = (side x ^^ crossing)
    then (1:ℝ) else 0) ≤ _
  let f (y : Fin n) : ℝ :=
    if (x : Fin n) ≠ y ∧ c s(x,y) = hue ∧ side y = (side x ^^ crossing) then 1 else 0
  change (∑ y : S, f y) ≤ _
  rw [Finset.univ_eq_attach,Finset.sum_attach S f]
  have cap (y : Fin n) :
      (if (x : Fin n) ≠ y ∧ c s(x,y) = hue ∧ side y = (side x ^^ crossing) then (1:ℝ) else 0) ≤
        (if y ≠ (x : Fin n) ∧ c s(x,y) = hue then (1:ℝ) else 0) := by
    by_cases h : y ≠ (x : Fin n) ∧ c s(x,y) = hue
    · rw [if_pos h]
      split <;> norm_num
    · have not : ¬((x : Fin n) ≠ y ∧ c s(x,y) = hue ∧ side y = (side x ^^ crossing)) :=
        fun p => h ⟨p.1.symm,p.2.1⟩
      simp [h,not]
  calc
    _ ≤ ∑ y ∈ S, if y ≠ (x : Fin n) ∧ c s(x,y) = hue then (1:ℝ) else 0 :=
      sum_le_sum (fun y _ => cap y)
    _ ≤ ∑ y, if y ≠ (x : Fin n) ∧ c s(x,y) = hue then (1:ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => by split <;> norm_num)
    _ = _ := by rw [← Finset.natCast_card_filter,balanced x hue]

noncomputable def paletteMatrix {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (crossing : Bool) : Matrix S S ℝ :=
  ∑ hue ∈ colorsIn H crossing, adjacency S c side crossing hue

theorem paletteMatrix_apply {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (crossing : Bool) (x y : S) :
    paletteMatrix S c H side crossing x y =
      if (x : Fin n) ≠ y ∧ c s(x,y) ∈ colorsIn H crossing ∧ side y = (side x ^^ crossing)
      then 1 else 0 := by
  simp only [paletteMatrix,Matrix.sum_apply,adjacency]
  by_cases dist : (x : Fin n) ≠ y <;> by_cases par : side y = (side x ^^ crossing)
  all_goals simp [dist,par,eq_comm]

theorem matrix_defect_entries {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (crossing : Bool) (x y : S) :
    (completeParity (fun v : S => side v) crossing - paletteMatrix S c H side crossing) x y ≤
      if (y : Fin n) ∈ insert (x : Fin n) (defects c H side x) then 1 else 0 := by
  rw [Matrix.sub_apply,paletteMatrix_apply,completeParity]
  by_cases distance : (x : Fin n) = y
  · simp [distance]
    split <;> norm_num
  have reverse : (y : Fin n) ≠ x := Ne.symm distance
  simp only [mem_insert,reverse,false_or]
  by_cases defect : (y : Fin n) ∈ defects c H side x
  · simp only [defect,if_true]
    split <;> split <;> norm_num
  · have hs : c s(x,y) ∈ H ↔ side y ≠ side x := by
      simp [defects,reverse] at defect
      exact defect
    have implication : side y = (side x ^^ crossing) → c s(x,y) ∈ colorsIn H crossing := by
      intro parity
      cases h₀ : side x <;> cases h₁ : side y <;> cases crossing <;>
        simp [h₀,h₁,colorsIn] at parity hs ⊢ <;> tauto
    by_cases par : side y = (side x ^^ crossing)
    · have ne : x ≠ y := fun h => distance (congrArg Subtype.val h)
      simp [defect,par,implication par,ne]
    · simp [defect,par]

theorem core_cube_bound {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (crossing : Bool)
    {D a : ℕ} (good : ∀ x : S, (defects c H side x).card ≤ D)
    (sideSize : ∀ b, a ≤ sideCount (fun x : S => side x) b)
    (x y : S) (endpoints : side y = (side x ^^ crossing)) :
    (a:ℝ)^2 - 3*((D:ℝ)+1)*(S.card:ℝ) ≤ (paletteMatrix S c H side crossing ^ 3) x y := by
  classical
  let full := completeParity (fun v : S => side v) crossing
  let adj := paletteMatrix S c H side crossing
  have hfull (u v : S) : 0 ≤ full u v ∧ full u v ≤ 1 := by
    unfold full completeParity
    split <;> norm_num
  have hadj (u v : S) : 0 ≤ adj u v ∧ adj u v ≤ 1 := by
    unfold adj
    rw [paletteMatrix_apply]
    split <;> norm_num
  have contained (u v : S) : adj u v ≤ full u v := by
    unfold adj full completeParity
    rw [paletteMatrix_apply]
    by_cases h : side v = (side u ^^ crossing)
    · simp only [h,if_true]
      split <;> norm_num
    · simp [h]
  have row (u : S) : (∑ v, (full-adj) u v) ≤ (D:ℝ)+1 := by
    let extra := insert (u : Fin n) (defects c H side u)
    have sub : extra.card ≤ D+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (good u) 1)
    calc
      _ ≤ ∑ v : S, if (v : Fin n) ∈ extra then (1:ℝ) else 0 :=
        sum_le_sum (fun v _ => matrix_defect_entries S c H side crossing u v)
      _ = ∑ v ∈ S, if v ∈ extra then (1:ℝ) else 0 := by
        let f (v : Fin n) : ℝ := if v ∈ extra then 1 else 0
        change (∑ v : S, f v) = ∑ v ∈ S, f v
        rw [Finset.univ_eq_attach,Finset.sum_attach S f]
      _ ≤ ∑ v, if v ∈ extra then (1:ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by split <;> norm_num)
      _ = (extra.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast sub
  have sym (u v : S) : (full-adj) u v = (full-adj) v u := by
    have full_eq : full u v = full v u := by
      unfold full completeParity
      have flip (p q b : Bool) : (q = (p ^^ b)) ↔ (p = (q ^^ b)) := by
        cases p <;> cases q <;> cases b <;> decide
      by_cases h : side v = (side u ^^ crossing)
      · rw [if_pos h,if_pos ((flip _ _ _).mp h)]
      · have h' := mt (flip (side u) (side v) crossing).mpr h
        rw [if_neg h,if_neg h']
    have adj_eq : adj u v = adj v u := by
      simp only [adj,paletteMatrix,Matrix.sum_apply]
      exact sum_congr rfl (fun hue _ => adjacency_symm S c side crossing hue u v)
    rw [Matrix.sub_apply,Matrix.sub_apply,full_eq,adj_eq]
  have col (v : S) : (∑ u, (full-adj) u v) ≤ (D:ℝ)+1 := by
    simp_rw [sym _ v]
    exact row v
  have count := power_loss hadj hfull contained row col x y
  change (a:ℝ)^2 - 3*((D:ℝ)+1)*(S.card:ℝ) ≤ (adj^3) x y
  have fullCube : (a:ℝ)^2 ≤ (full^3) x y := by
    change _ ≤ (completeParity (fun v : S => side v) crossing ^ 3) x y
    rw [completeParity_cube,if_pos endpoints,pow_two]
    exact mul_le_mul (by exact_mod_cast sideSize (side x ^^ crossing))
      (by exact_mod_cast sideSize (side x)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_coe] at count
  linarith

theorem core_edge_bound {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (crossing : Bool)
    {D : ℕ} (good : ∀ x : S, (defects c H side x).card ≤ D)
    (A B : Finset S) (ends : ∀ x ∈ A, ∀ y ∈ B, side y = (side x ^^ crossing)) :
    (A.card:ℝ)*((B.card:ℝ)-((D:ℝ)+1)) ≤
      ∑ x ∈ A, ∑ y ∈ B, paletteMatrix S c H side crossing x y := by
  classical
  have row (x : S) (hx : x ∈ A) :
      (B.card:ℝ)-((D:ℝ)+1) ≤ ∑ y ∈ B, paletteMatrix S c H side crossing x y := by
    let extra := insert (x : Fin n) (defects c H side x)
    let bad (v : Fin n) : ℝ := if v ∈ extra then 1 else 0
    have cardBound : extra.card ≤ D+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (good x) 1)
    have sub (v : S) (hv : v ∈ B) :
        1-paletteMatrix S c H side crossing x v ≤ bad v := by
      have h := matrix_defect_entries S c H side crossing x v
      simpa only [Matrix.sub_apply,completeParity,ends x hx v hv,if_true] using h
    have budget : (∑ v ∈ B, bad v) ≤ (D:ℝ)+1 := by
      calc
        _ ≤ ∑ v : S, bad v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by
            dsimp [bad]
            split <;> norm_num)
        _ = ∑ v ∈ S, bad v := by rw [Finset.univ_eq_attach,Finset.sum_attach S bad]
        _ ≤ ∑ v, bad v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by
            dsimp [bad]
            split <;> norm_num)
        _ = (extra.card:ℝ) := by simp [bad]
        _ ≤ _ := by exact_mod_cast cardBound
    have deficit := (sum_le_sum sub).trans budget
    simpa only [sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,sub_le_iff_le_add,
      sub_le_iff_le_add',add_comm] using deficit
  simpa only [Finset.sum_const,nsmul_eq_mul] using sum_le_sum row

end Erdos811CoreMatrices

end


-- Erdos811PathEstimate
section


open Finset Matrix Erdos811Walks Erdos811DenseWalks Erdos811DenseRainbow

namespace Erdos811PathEstimate

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rainbow_upper (A B C : Matrix V V ℝ)
    (bounds : ∀ M ∈ ({A,B,C} : Finset (Matrix V V ℝ)), ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1)
    (x y : V) : rainbow A B C x y ≤ 6*(Fintype.card V : ℝ)^2 := by
  have one (M N P : Matrix V V ℝ) (hm : M ∈ ({A,B,C} : Finset _))
      (hn : N ∈ ({A,B,C} : Finset _)) (hp : P ∈ ({A,B,C} : Finset _)) :
      (M*N*P) x y ≤ (Fintype.card V : ℝ)^2 := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _u : V, ∑ _v : V, (1:ℝ) := by
        refine sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))
        have e := mul_le_mul (bounds M hm x u).2 (bounds N hn u v).2
          (bounds N hn u v).1 (by norm_num : (0:ℝ) ≤ 1)
        simpa only [mul_one] using mul_le_mul e (bounds P hp v y).2
          (bounds P hp v y).1 (by norm_num : (0:ℝ) ≤ 1*1)
      _ = _ := by simp [pow_two,nsmul_eq_mul]
  simp only [rainbow,Matrix.add_apply]
  linarith only [one A B C (by simp) (by simp) (by simp),
    one A C B (by simp) (by simp) (by simp),one B A C (by simp) (by simp) (by simp),
    one B C A (by simp) (by simp) (by simp),one C A B (by simp) (by simp) (by simp),
    one C B A (by simp) (by simp) (by simp)]

/-- The density loss and the forbidden vertices are absorbed by the
    monochromatic correction when the two endpoint sets are linear-sized. -/
theorem paths (A B C : Matrix V V ℝ) {d a loss threshold : ℝ}
    (hd : 0 ≤ d) (ha : 0 < a) (hThreshold : 0 ≤ threshold)
    (S T : Finset V) (sizeS : a ≤ S.card) (sizeT : a ≤ T.card)
    (valid : ∀ M ∈ ({A,B,C} : Finset (Matrix V V ℝ)),
      (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) ∧ (∀ i, ∑ j, M i j ≤ d) ∧
      (∀ j, ∑ i, M i j ≤ d))
    (cap : ∀ i j, (A+B+C) i j ≤ 1)
    (symmetricA : ∀ x y, A x y = A y x)
    (density : (S.card : ℝ)*(T.card : ℝ)/6 ≤ ∑ x ∈ S, ∑ y ∈ T, A x y)
    (walks : ∀ x ∈ S, ∀ y ∈ T, 9*d^2-loss ≤ ((A+B+C)^3) x y)
    (lossSmall : loss ≤ a^2 / 10000)
    (forbidden : V → Finset V) (K : ℕ) (bound : ∀ y ∈ T, (forbidden y).card ≤ K)
    (long : a*threshold+(K:ℝ)*(6*(Fintype.card V : ℝ)^2) < a*(a^2/200000)) :
    ∃ x ∈ S, ∃ y ∈ T, x ∉ forbidden y ∧ threshold < rainbow A B C x y := by
  have sPos : (0:ℝ) < S.card := ha.trans_le sizeS
  have tPos : (0:ℝ) < T.card := ha.trans_le sizeT
  have lower := aggregate_rainbow A B C hd (show 0 ≤ a/48 by positivity) S T
    (fun M hM => ⟨fun x y => ((valid M hM).1 x y).1,(valid M hM).2⟩)
    cap symmetricA walks
  have sizes : ((S.card : ℝ)+(T.card : ℝ))*(a/48) ≤ (S.card : ℝ)*(T.card : ℝ)/24 := by
    nlinarith only [mul_le_mul_of_nonneg_right sizeS tPos.le,
      mul_le_mul_of_nonneg_right sizeT sPos.le]
  have mono : (S.card : ℝ)*(T.card : ℝ)/8 ≤
      (∑ x ∈ S, ∑ y ∈ T, A x y) - ((S.card : ℝ)+(T.card : ℝ))*(a/48) := by
    linarith only [sizes,density]
  have gain : (a^2/200000)*(S.card : ℝ)*(T.card : ℝ) ≤
      ∑ x ∈ S, ∑ y ∈ T, rainbow A B C x y := by
    have hMono := mul_le_mul_of_nonneg_left mono (show 0 ≤ 2*(a/48)^2 by positivity)
    have hLoss := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lossSmall sPos.le) tPos.le
    have hProduct : 0 ≤ a^2*(S.card : ℝ)*(T.card : ℝ) := by positivity
    nlinarith only [lower,hMono,hLoss,hProduct]
  have gainPos : 0 < a^2/200000-threshold := by
    by_contra! bad
    have mulBad := mul_le_mul_of_nonneg_left (show a^2/200000 ≤ threshold by linarith) ha.le
    have nonneg : 0 ≤ (K:ℝ)*(6*(Fintype.card V : ℝ)^2) := by positivity
    linarith only [long,mulBad,nonneg]
  have endpointStrict : (S.card : ℝ)*threshold+(K:ℝ)*(6*(Fintype.card V : ℝ)^2) <
      (S.card : ℝ)*(a^2/200000) := by
    have scaled := mul_le_mul_of_nonneg_right sizeS gainPos.le
    linarith only [long,scaled]
  refine exists_allowed_endpoints S T forbidden (rainbow A B C) (by positivity)
    hThreshold K bound (rainbow_upper A B C (fun M hM => (valid M hM).1)) ?_
  have e := mul_lt_mul_of_pos_left endpointStrict tPos
  linarith only [gain,e]

end Erdos811PathEstimate

end


-- Erdos811CorePath
section


open Finset Matrix Erdos811Core Erdos811CoreMatrices Erdos811Walks
open Erdos811PathEstimate Erdos811WalkAvoidance OMA.S_erdos_811

namespace Erdos811CorePath

theorem dense_triple {U : Type*} [DecidableEq U] (P : Finset U) (hP : P.card = 3)
    (f : U → ℝ) {mass : ℝ} (hMass : 3*mass ≤ ∑ i ∈ P, f i) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ P = {i,j,k} ∧ mass ≤ f i := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hP
  have total : 3*mass ≤ f i+f j+f k := by
    simpa [sum_insert,show i ∉ ({j,k} : Finset U) by simp [hij,hik],
      show j ∉ ({k} : Finset U) by simpa using hjk,add_assoc] using hMass
  by_cases hi : mass ≤ f i
  · exact ⟨i,j,k,hij,hik,hjk,rfl,hi⟩
  by_cases hj : mass ≤ f j
  · exact ⟨j,i,k,hij.symm,hjk,hik,by ext x; simp; tauto,hj⟩
  · exact ⟨k,i,j,hik.symm,hjk.symm,hij,by ext x; simp; tauto,by linarith⟩

theorem adjacency_positive {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (crossing : Bool) (i : Fin 6) (x y : S)
    (h : 0 < adjacency S c side crossing i x y) :
    (x : Fin n) ≠ y ∧ c s(↑x,↑y) = i := by
  unfold adjacency at h
  split at h
  next h₁ => exact ⟨h₁.1,h₁.2.1⟩
  next => norm_num at h

/-- The two endpoint choices and both internal vertices can avoid the
    specified obstructions while using all three palette colors. -/
theorem core_rainbow_path {n : ℕ} (S : Finset (Fin n)) {c : Sym2 (Fin n) → Fin 6}
    (balanced : Balanced c) (H : Finset (Fin 6)) (hH : H.card = 3) (side : Fin n → Bool)
    (crossing : Bool) {D shore : ℕ} (good : ∀ x : S, (defects c H side x).card ≤ D)
    (sideSize : ∀ b, shore ≤ sideCount (fun x : S => side x) b)
    (A B : Finset S) (ends : ∀ x ∈ A, ∀ y ∈ B, side y = (side x ^^ crossing))
    {a : ℝ} (ha : 0 < a) (sizeA : a ≤ A.card) (sizeB : a ≤ B.card)
    (sparse : 2*((D:ℝ)+1) ≤ a)
    (lossSmall : 9*((n/6 : ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ) ≤ a^2/10000)
    (blocked internals : S → Finset S) (K L : ℕ)
    (blockCount : ∀ y ∈ B, (blocked y).card ≤ K)
    (intCount : ∀ y ∈ B, (internals y).card ≤ L)
    (long : a*(12*((L:ℝ)+2)*(S.card:ℝ))+(K:ℝ)*(6*(S.card:ℝ)^2) < a*(a^2/200000)) :
    ∃ x ∈ A, ∃ y ∈ B, x ∉ blocked y ∧
      ∃ u ∉ internals y, ∃ v ∉ internals y, u ≠ x ∧ v ≠ x ∧ u ≠ y ∧ v ≠ y ∧ u ≠ v ∧
        ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          i ∈ colorsIn H crossing ∧ j ∈ colorsIn H crossing ∧ k ∈ colorsIn H crossing ∧
          c s(↑x,↑u) = i ∧ c s(↑u,↑v) = j ∧ c s(↑v,↑y) = k := by
  classical
  let P := colorsIn H crossing
  let M := adjacency S c side crossing
  let W (i : Fin 6) := ∑ x ∈ A, ∑ y ∈ B, M i x y
  have mass : (A.card:ℝ)*(B.card:ℝ)/2 ≤ ∑ i ∈ P, W i := by
    have lower := core_edge_bound S c H side crossing good A B ends
    have massEq :
        (∑ x ∈ A, ∑ y ∈ B, paletteMatrix S c H side crossing x y) =
          ∑ i ∈ P, W i := by
      simp only [P,W,M,paletteMatrix,Matrix.sum_apply]
      calc
        _ = ∑ x ∈ A, ∑ i ∈ colorsIn H crossing, ∑ y ∈ B, M i x y :=
          sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    rw [massEq] at lower
    have small : (B.card:ℝ)/2 ≤ (B.card:ℝ)-((D:ℝ)+1) := by linarith only [sparse,sizeB]
    nlinarith only [lower,mul_le_mul_of_nonneg_left small
      (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]
  obtain ⟨i,j,k,hij,hik,hjk,paletteEq,density⟩ :=
    dense_triple P (colorsIn_card _ hH _) W
      (mass := (A.card:ℝ)*(B.card:ℝ)/6) (by linarith only [mass])
  have hue (t : Fin 6) (ht : t = i ∨ t = j ∨ t = k) : t ∈ P := by
    rw [paletteEq]
    simpa using ht
  have matrixEq : paletteMatrix S c H side crossing = M i + M j + M k := by
    change ∑ t ∈ P, M t = _
    rw [paletteEq]
    simp [sum_insert,show i ∉ ({j,k} : Finset (Fin 6)) by simp [hij,hik],
      show j ∉ ({k} : Finset (Fin 6)) by simpa using hjk,add_assoc]
  have valid : ∀ Q ∈ ({M i,M j,M k} : Finset (Matrix S S ℝ)),
      (∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1) ∧ (∀ x, ∑ y, Q x y ≤ ((n/6:ℕ):ℝ)) ∧
        (∀ y, ∑ x, Q x y ≤ ((n/6:ℕ):ℝ)) := by
    have one (t : Fin 6) : (∀ x y, 0 ≤ M t x y ∧ M t x y ≤ 1) ∧
        (∀ x, ∑ y, M t x y ≤ ((n/6:ℕ):ℝ)) ∧ (∀ y, ∑ x, M t x y ≤ ((n/6:ℕ):ℝ)) := by
      refine ⟨adjacency_bounds S c side crossing t,adjacency_degree S balanced side crossing t,
        fun y => ?_⟩
      calc
        _ = ∑ x, M t y x := sum_congr rfl (fun x _ => adjacency_symm S c side crossing t x y)
        _ ≤ _ := adjacency_degree S balanced side crossing t y
    intro Q hQ
    simp only [mem_insert,mem_singleton] at hQ
    rcases hQ with h | h | h <;> rw [h] <;> exact one _
  have upper (x y : S) : (M i+M j+M k) x y ≤ 1 := by
    rw [← matrixEq,paletteMatrix_apply]
    split <;> norm_num
  have cubes (x : S) (hx : x ∈ A) (y : S) (hy : y ∈ B) :
      9*((n/6:ℕ):ℝ)^2-(9*((n/6:ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ)) ≤
        ((M i+M j+M k)^3) x y := by
    rw [← matrixEq]
    linarith only [core_cube_bound S c H side crossing good sideSize x y (ends x hx y hy)]
  obtain ⟨x,hx,y,hy,available,count⟩ := paths (M i) (M j) (M k)
    (Nat.cast_nonneg _) ha (threshold := 12*((L:ℝ)+2)*(S.card:ℝ)) (by positivity)
    A B sizeA sizeB valid upper (adjacency_symm S c side crossing i)
    density cubes lossSmall blocked K blockCount (by simpa only [Fintype.card_coe] using long)
  let F := insert x (insert y (internals y))
  have cards : F.card ≤ L+2 := by
    have t := card_insert_le x (insert y (internals y))
    have w := card_insert_le y (internals y)
    have r := intCount y hy
    dsimp [F]
    omega
  have possible : 12*(F.card:ℝ)*(Fintype.card S:ℝ) < rainbow (M i) (M j) (M k) x y := by
    rw [Fintype.card_coe]
    have bound : (F.card:ℝ) ≤ (L:ℝ)+2 := by exact_mod_cast cards
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bound (by norm_num)) (Nat.cast_nonneg _)) count
  obtain walk := rainbow_avoids (M i) (M j) (M k) F x y
    (adjacency_bounds S c side crossing i) (adjacency_bounds S c side crossing j)
    (adjacency_bounds S c side crossing k) possible
  refine ⟨x,hx,y,hy,available,?_⟩
  have finish (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
      (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (w : hasWalk (M p) (M q) (M r) F x y) :
      ∃ u ∉ internals y, ∃ v ∉ internals y, u ≠ x ∧ v ≠ x ∧ u ≠ y ∧ v ≠ y ∧ u ≠ v ∧
        ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ∈ P ∧ j ∈ P ∧ k ∈ P ∧
          c s(↑x,↑u) = i ∧ c s(↑u,↑v) = j ∧ c s(↑v,↑y) = k := by
    obtain ⟨u,hu,v,hv,e₁,e₂,e₃⟩ := w
    have a₁ := adjacency_positive S c side crossing p x u e₁
    have a₂ := adjacency_positive S c side crossing q u v e₂
    have a₃ := adjacency_positive S c side crossing r v y e₃
    simp only [F,mem_insert,not_or] at hu hv
    exact ⟨u,hu.2.2,v,hv.2.2,hu.1,hv.1,hu.2.1,hv.2.1,
      fun he => a₂.1 (congrArg Subtype.val he),p,q,r,hpq,hpr,hqr,hp,hq,hr,a₁.2,a₂.2,a₃.2⟩
  rcases walk with h | h | h | h | h | h
  · exact finish i j k hij hik hjk (hue i (by simp)) (hue j (by simp)) (hue k (by simp)) h
  · exact finish i k j hik hij hjk.symm (hue i (by simp)) (hue k (by simp)) (hue j (by simp)) h
  · exact finish j i k hij.symm hjk hik (hue j (by simp)) (hue i (by simp)) (hue k (by simp)) h
  · exact finish j k i hjk hij.symm hik.symm (hue j (by simp)) (hue k (by simp)) (hue i (by simp)) h
  · exact finish k i j hik.symm hjk.symm hij (hue k (by simp)) (hue i (by simp)) (hue j (by simp)) h
  · exact finish k j i hjk.symm hik.symm hij.symm (hue k (by simp)) (hue j (by simp)) (hue i (by simp)) h

end Erdos811CorePath

end


-- Erdos811CoreShores
section


open Finset Erdos811Core Erdos811CoreMatrices Erdos811Walks OMA.S_erdos_811

namespace Erdos811CoreShores

theorem subtype_card {U : Type*} [DecidableEq U] (S T : Finset U) :
    (T.subtype (· ∈ S)).card = (T ∩ S).card := by
  rw [Finset.card_subtype]
  exact congrArg Finset.card (by ext x; simp)

theorem loses_at_most_complement {U : Type*} [Fintype U] [DecidableEq U]
    (S T : Finset U) : T.card ≤ (T ∩ S).card + Sᶜ.card := by
  have cover : T \ (T ∩ S) ⊆ Sᶜ := by
    intro x hx
    simp only [mem_sdiff,mem_inter,mem_compl] at hx ⊢
    tauto
  have split := card_sdiff_add_card_eq_card (s := T ∩ S) (t := T) inter_subset_left
  have cap := card_le_card cover
  omega

theorem bool_shores {U : Type*} [Fintype U] (side : U → Bool) :
    sideCount side false + sideCount side true = Fintype.card U := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset U)) (fun u => side u = false)
  simpa [sideCount] using h

theorem sideCount_subtype {n : ℕ} (S : Finset (Fin n)) (side : Fin n → Bool) (b : Bool) :
    sideCount side b ≤ sideCount (fun v : S => side v) b + Sᶜ.card := by
  let T := (univ : Finset (Fin n)).filter (fun v => side v = b)
  have h : T.subtype (· ∈ S) = (univ : Finset S).filter (fun v : S => side v = b) := by
    ext v
    simp [T]
  change T.card ≤ ((univ : Finset S).filter (fun v : S => side v = b)).card + Sᶜ.card
  rw [← h,subtype_card]
  exact loses_at_most_complement S T

theorem shore_bounds {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c)
    (adm : n % 6 = 1) (H : Finset (Fin 6)) (hH : H.card = 3) (side : Fin n → Bool)
    (v : Fin n) {D : ℕ} (good : (defects c H side v).card ≤ D) (b : Bool) :
    3*(n/6) ≤ sideCount side b + D ∧ sideCount side b ≤ 3*(n/6)+D+1 := by
  have close := core_sides_close balanced H hH side v
  have total := bool_shores side
  rw [Fintype.card_fin] at total
  cases w : side v <;> cases b
  all_goals
    simp [w] at close
    simp only [sideCount] at total ⊢
    omega

def shoreNeighbors {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (v : Fin n) (i : Fin 6) (b : Bool) : Finset S :=
  ((neighbors c v i).filter (fun u => side u = b)).subtype (· ∈ S)

theorem mem_shoreNeighbors {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (v : Fin n) (i : Fin 6) (b : Bool) (u : S) :
    u ∈ shoreNeighbors S c side v i b ↔ (u : Fin n) ≠ v ∧ c s(v,↑u) = i ∧ side u = b := by
  simp [shoreNeighbors,neighbors,and_assoc]

theorem shoreNeighbor_partition {n : ℕ} (S : Finset (Fin n)) {c : Sym2 (Fin n) → Fin 6}
    (balanced : Balanced c) (side : Fin n → Bool) (v : Fin n) (i : Fin 6) :
    n/6 ≤ (shoreNeighbors S c side v i false).card +
      (shoreNeighbors S c side v i true).card + Sᶜ.card := by
  have loss := loses_at_most_complement S (neighbors c v i)
  rw [show (neighbors c v i).card = n/6 from balanced v i, ← subtype_card] at loss
  have hsplit := card_filter_add_card_filter_not
    (s := (neighbors c v i).subtype (· ∈ S)) (fun u => side (u : Fin n) = false)
  have hFalse : (shoreNeighbors S c side v i false) =
      ((neighbors c v i).subtype (· ∈ S)).filter (fun u : S => side u = false) := by
    ext u
    simp [shoreNeighbors]
  have hTrue : (shoreNeighbors S c side v i true) =
      ((neighbors c v i).subtype (· ∈ S)).filter (fun u : S => ¬ side u = false) := by
    ext u
    simp [shoreNeighbors]
  rw [hFalse,hTrue,hsplit]
  exact loss

theorem correct_on_shore {n : ℕ} (S : Finset (Fin n)) {c : Sym2 (Fin n) → Fin 6}
    (balanced : Balanced c) (H : Finset (Fin 6)) (side : Fin n → Bool) (v : Fin n)
    (i : Fin 6) (b : Bool) (proper : b = (side v ^^ decide (i ∈ H))) :
    n/6 ≤ (shoreNeighbors S c side v i b).card + (defects c H side v).card + Sᶜ.card := by
  have base := (core_color_degree balanced H side S v i).2
  have fits : correctNeighbors c H side S v i ⊆
      ((neighbors c v i).filter (fun w => side w = b)) ∩ S := by
    intro w hw
    obtain ⟨neighbor,good⟩ := mem_inter.mp hw
    have h := correctNeighbor_side c H side S v i hw
    have whereAt : side w = b := by
      by_cases m : i ∈ H <;> cases sv : side v <;> cases sw : side w <;>
        simp_all
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨neighbor,whereAt⟩,(mem_sdiff.mp good).1⟩
  have cap := card_le_card fits
  rw [← subtype_card] at cap
  change _ ≤ (shoreNeighbors S c side v i b).card at cap
  omega

end Erdos811CoreShores

end


-- Erdos811CycleJoin
section


open Finset OMA.S_erdos_811 Erdos811CoreMatrices

namespace Erdos811CycleJoin

theorem otherPalette {H : Finset (Fin 6)} {i : Fin 6} (crossing : Bool) :
    i ∈ colorsIn H (!crossing) ↔ i ∉ colorsIn H crossing := by
  cases crossing <;> simp [colorsIn]

theorem colorList {P : Finset (Fin 6)} {p q r i j k : Fin 6}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hi : i ∉ P) (hj : j ∉ P) (hk : k ∉ P)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ([p,q,r,i,j,k] : List (Fin 6)).Nodup := by
  have opposite {a b : Fin 6} (ha : a ∈ P) (hb : b ∉ P) : a ≠ b :=
    fun h => hb (h ▸ ha)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or,not_false_eq_true]
  exact ⟨⟨hpq,hpr,opposite hp hi,opposite hp hj,opposite hp hk⟩,
    ⟨hqr,opposite hq hi,opposite hq hj,opposite hq hk⟩,
    ⟨opposite hr hi,opposite hr hj,opposite hr hk⟩,⟨hij,hik⟩,hjk⟩

/-- Join a given three-edge path to a palette path on the same endpoints.
    The two paths use complementary sets of three colors. -/
theorem join {n : ℕ} {c : Sym2 (Fin n) → Fin 6} {P : Finset (Fin 6)}
    {y a b x u v : Fin n} {p q r i j k : Fin 6}
    (distinct : ([y,a,b,x,u,v] : List (Fin n)).Nodup)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
    (hi : i ∉ P) (hj : j ∉ P) (hk : k ∉ P)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (e₁ : c s(y,a) = p) (e₂ : c s(a,b) = q) (e₃ : c s(b,x) = r)
    (e₄ : c s(x,u) = i) (e₅ : c s(u,v) = j) (e₆ : c s(v,y) = k) :
    ∃ f, RainbowC6 c f :=
  Erdos811Finite.rainbow_of_lists c distinct
    (colorList hp hq hr hi hj hk hpq hpr hqr hij hik hjk) e₁ e₂ e₃ e₄ e₅ e₆

theorem ofDifferentShore {b : Bool} {x y : Bool} (hx : x = b) (hy : y = !b) :
    y = (x ^^ true) := by
  cases b <;> simp_all

end Erdos811CycleJoin

end


-- Erdos811CloseHost
section


open Finset Erdos811Core Erdos811CoreMatrices Erdos811CorePath Erdos811CoreShores Erdos811CycleJoin
open Erdos811Walks OMA.S_erdos_811

namespace Erdos811CloseHost

structure Bounds {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (H : Finset (Fin 6)) (side : Fin n → Bool) (D shore : ℕ) (a : ℝ) : Prop where
  balanced : Balanced c
  hH : H.card = 3
  good : ∀ x : S, (defects c H side x).card ≤ D
  sideSize : ∀ b, shore ≤ sideCount (fun x : S => side x) b
  positive : 0 < a
  sparse : 2*((D:ℝ)+1) ≤ a
  loss : 9*((n/6 : ℕ):ℝ)^2-(shore:ℝ)^2+3*((D:ℝ)+1)*(S.card:ℝ) ≤ a^2/10000
  long : a*(12*((2:ℝ)+2)*(S.card:ℝ))+(2:ℝ)*(6*(S.card:ℝ)^2) < a*(a^2/200000)

def marked {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Finset S :=
  ({a,b} : Finset (Fin n)).subtype (· ∈ S)

theorem mem_marked {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (x : S) :
    x ∈ marked S a b ↔ (x : Fin n) = a ∨ (x : Fin n) = b := by
  simp [marked]

theorem marked_card {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    (marked S a b).card ≤ 2 := by
  rw [marked,subtype_card]
  exact (card_le_card inter_subset_left).trans ((card_insert_le _ _).trans (by simp))

theorem extend_neighbors {n : ℕ} (S : Finset (Fin n)) {c : Sym2 (Fin n) → Fin 6}
    (balanced : Balanced c) (H : Finset (Fin 6)) (side : Fin n → Bool)
    {D : ℕ} (good : ∀ x : S, (defects c H side x).card ≤ D)
    (positive : 0 < n/6) (ample : 4*(D+Sᶜ.card) ≤ n/6) (B : Finset S)
    (t : Fin 6) (b : Bool) (uniform : ∀ x ∈ B, side x = b) (excluded : Fin n)
    (m : ℕ) (hMin : 4 ≤ m) (hB : m ≤ B.card) :
    ∃ T : Finset S, (m:ℝ)/2 ≤ T.card ∧
      ∀ y ∈ T, (y : Fin n) ≠ excluded ∧ side y = (b ^^ decide (t ∈ H)) ∧
        ∃ x ∈ B, x ≠ y ∧ c s(↑x,↑y) = t := by
  classical
  let r (x y : S) := (y : Fin n) ≠ x ∧ c s(↑x,↑y) = t ∧
    side y = (b ^^ decide (t ∈ H))
  let T := (univ : Finset S).filter (fun y => ∃ x ∈ B, r x y)
  let Q : Finset S := T.filter (fun y : S => (y : Fin n) ≠ excluded)
  let d := n/6
  have row (x : S) (hx : x ∈ B) :
      d-(D+Sᶜ.card) ≤ ((univ : Finset S).filter (r x)).card := by
    have eq : ((univ : Finset S).filter (r x)) =
        shoreNeighbors S c side x t (b ^^ decide (t ∈ H)) := by
      ext y
      simp [r,mem_shoreNeighbors]
    rw [eq]
    have lower := correct_on_shore S balanced H side x t (b ^^ decide (t ∈ H)) (by rw [uniform x hx])
    have cap := good x
    dsimp [d]
    omega
  have col (y : S) (_ : y ∈ (univ : Finset S)) : (B.filter (fun x => r x y)).card ≤ d := by
    have sub : B.filter (fun x => r x y) ⊆ (neighbors c y t).subtype (· ∈ S) := by
      intro x hx
      simp only [mem_filter,r] at hx
      rw [mem_subtype]
      simp [neighbors,hx.2.1.symm,← Sym2.eq_swap (a := (x : Fin n)) (b := y),hx.2.2.1]
    have cap := card_le_card sub
    rw [subtype_card] at cap
    exact cap.trans ((card_le_card inter_subset_left).trans (balanced y t).le)
  have edge := large_neighborhood B univ r row col
  change B.card*(d-(D+Sᶜ.card)) ≤ T.card*d at edge
  have lost : T.card ≤ Q.card+1 := by
    have hsum := card_filter_add_card_filter_not (s := T) (fun y : S => (y : Fin n) ≠ excluded)
    have one : (T.filter (fun y : S => ¬ (y : Fin n) ≠ excluded)).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      apply Subtype.ext
      exact (not_not.mp (mem_filter.mp hy).2).trans (not_not.mp (mem_filter.mp hz).2).symm
    change Q.card + _ = T.card at hsum
    omega
  have enough : (3*(m:ℝ))/4 ≤ T.card := by
    have hd : d-(D+Sᶜ.card)+ (D+Sᶜ.card) = d := Nat.sub_add_cancel (by omega)
    have hdpos : (0:ℝ) < d := by exact_mod_cast positive
    have castd : ((d-(D+Sᶜ.card):ℕ):ℝ) = (d:ℝ)-((D:ℝ)+Sᶜ.card) := by
      have hc : ((d-(D+Sᶜ.card):ℕ):ℝ)+((D:ℝ)+Sᶜ.card) = d := by exact_mod_cast hd
      linarith only [hc]
    have e₁ : (B.card:ℝ)*((d:ℝ)-((D:ℝ)+Sᶜ.card)) ≤ (T.card:ℝ)*d := by
      rw [← castd]
      exact_mod_cast (show B.card*(d-(D+Sᶜ.card)) ≤ T.card*d from edge)
    have e₂ : 4*((D:ℝ)+Sᶜ.card) ≤ d := by exact_mod_cast ample
    have e₃ : (m:ℝ) ≤ B.card := by exact_mod_cast hB
    apply (mul_le_mul_iff_of_pos_right hdpos).mp
    have lb1 := mul_le_mul_of_nonneg_right e₃ (show 0 ≤ ((d:ℝ)-((D:ℝ)+Sᶜ.card)) by linarith)
    have lb2 := mul_le_mul_of_nonneg_left (show 3*(d:ℝ)/4 ≤ (d:ℝ)-((D:ℝ)+Sᶜ.card) by linarith)
      (Nat.cast_nonneg m)
    nlinarith only [e₁,lb1,lb2]
  refine ⟨Q,?_,?_⟩
  · have e₁ : (T.card:ℝ) ≤ (Q.card:ℝ)+1 := by exact_mod_cast lost
    have e₂ : (4:ℝ) ≤ m := by exact_mod_cast hMin
    linarith only [e₁,e₂,enough]
  · intro y hy
    obtain ⟨ht,hne⟩ := mem_filter.mp hy
    obtain ⟨x,hx,hxy,he,hside⟩ := (mem_filter.mp ht).2
    exact ⟨hne,hside,x,hx,fun hh => hxy (congrArg Subtype.val hh.symm),he⟩

end Erdos811CloseHost

end


-- Erdos811CloseCycles
section


open Finset Erdos811Core Erdos811CoreMatrices Erdos811CorePath Erdos811CoreShores Erdos811CycleJoin
open Erdos811Walks Erdos811CloseHost OMA.S_erdos_811

namespace Erdos811CloseCycles

theorem paletteBool {H : Finset (Fin 6)} {i : Fin 6} {crossing : Bool}
    (h : i ∈ colorsIn H crossing) : decide (i ∈ H) = crossing := by
  cases crossing <;> simp_all [colorsIn]

theorem noOpposite {n : ℕ} {c : Sym2 (Fin n) → Fin 6}
    (H : Finset (Fin 6)) (side : Fin n → Bool) (S : Finset (Fin n)) {D shore m : ℕ}
    (host : Bounds S c H side D shore ((m:ℝ)/2))
    (positive : 0 < n/6) (ample : 4*(D+Sᶜ.card) ≤ n/6) (hMin : 4 ≤ m)
    (free : ∀ f, ¬ RainbowC6 c f) (w : Fin n) (b crossing : Bool) {i j : Fin 6}
    (hi : i ∈ colorsIn H crossing) (hj : j ∈ colorsIn H crossing) (hij : i ≠ j)
    (hA : m ≤ (shoreNeighbors S c side w i b).card)
    (hB : m ≤ (shoreNeighbors S c side w j (!b)).card) : False := by
  classical
  let P := colorsIn H crossing
  have rem : (P \ {i,j}).card = 1 := by
    have sub : ({i,j} : Finset (Fin 6)) ⊆ P := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset sub,colorsIn_card _ host.hH]
    simp [hij]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (P \ {i,j}).card by omega)
  obtain ⟨hkP,hkN⟩ := mem_sdiff.mp hk
  simp only [mem_insert,mem_singleton,not_or] at hkN
  let A := shoreNeighbors S c side w i b
  let B := shoreNeighbors S c side w j (!b)
  have hAshore (x : S) (hx : x ∈ A) := ((mem_shoreNeighbors S c side w i b x).mp hx).2.2
  have hBshore (x : S) (hx : x ∈ B) := ((mem_shoreNeighbors S c side w j (!b) x).mp hx).2.2
  obtain ⟨T,sizeT,hT⟩ := extend_neighbors S host.balanced H side host.good positive ample B k (!b)
    hBshore w m hMin hB
  choose z hzB hzY hzE using (fun y : T => (hT y y.property).2.2)
  let z' (y : S) : S := if hy : y ∈ T then z ⟨y,hy⟩ else y
  have getZ (y : S) (hy : y ∈ T) : z' y ∈ B ∧ z' y ≠ y ∧ c s((z' y : Fin n),↑y) = k := by
    simp only [z',dif_pos hy]
    exact ⟨hzB ⟨y,hy⟩,hzY ⟨y,hy⟩,hzE ⟨y,hy⟩⟩
  have endpoints (x : S) (hx : x ∈ A) (y : S) (hy : y ∈ T) : side y = (side x ^^ !crossing) := by
    rw [hAshore x hx,(hT y hy).2.1,paletteBool hkP]
    cases b <;> cases crossing <;> rfl
  have sizeA : (m:ℝ)/2 ≤ A.card := by
    have h : (m:ℝ) ≤ A.card := by exact_mod_cast hA
    linarith only [h,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨x,hx,y,hy,hBlock,u,hu,v,hv,huX,hvX,huY,hvY,huv,p,q,r,hpq,hpr,hqr,hp,hq,hr,e₁,e₂,e₃⟩ :=
    core_rainbow_path S host.balanced H host.hH side (!crossing) host.good host.sideSize
      A T endpoints host.positive sizeA sizeT host.sparse host.loss
      (fun y => marked S y (z' y)) (fun y => marked S w (z' y)) 2 2
      (fun _ _ => marked_card _ _ _) (fun _ _ => marked_card _ _ _) host.long
  obtain ⟨hxw,hxi,_⟩ := (mem_shoreNeighbors S c side w i b x).mp hx
  obtain ⟨hzB,hzy,hzE⟩ := getZ y hy
  obtain ⟨hzw,hzj,_⟩ := (mem_shoreNeighbors S c side w j (!b) (z' y)).mp hzB
  have hyw := (hT y hy).1
  simp only [mem_marked,not_or] at hBlock hu hv
  have native {a b : S} (h : a ≠ b) : (a : Fin n) ≠ b := fun he => h (Subtype.ext he)
  have distinct : ([(y:Fin n),(z' y:Fin n),w,(x:Fin n),(u:Fin n),(v:Fin n)] :
      List (Fin n)).Nodup := by
    have a₁ := native hzy
    have a₂ := native huX
    have a₃ := native hvX
    have a₄ := native huY
    have a₅ := native hvY
    have a₆ := native huv
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    grind
  have flip {a b : Fin n} {t : Fin 6} (h : c s(a,b) = t) : c s(b,a) = t := by
    rwa [Sym2.eq_swap]
  obtain ⟨f,hf⟩ := join distinct hkP hj hi ((otherPalette _).1 hp) ((otherPalette _).1 hq)
    ((otherPalette _).1 hr) hkN.2 hkN.1 hij.symm hpq hpr hqr (flip hzE) (flip hzj) hxi e₁ e₂ e₃
  exact free f hf

theorem otherTwo {U : Type*} [DecidableEq U] (P : Finset U) (hP : P.card = 3) {k : U}
    (hk : k ∈ P) : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have count : (P.erase k).card = 2 := by
    have e := card_erase_add_one hk
    omega
  obtain ⟨i,j,hij,eq⟩ := card_eq_two.mp count
  have hi : i ∈ P.erase k := by simp [eq]
  have hj : j ∈ P.erase k := by simp [eq]
  rw [mem_erase] at hi hj
  exact ⟨i,hi.2,j,hj.2,hij,hi.1,hj.1⟩

theorem rainbow_from_defect {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (H : Finset (Fin 6))
    (side : Fin n → Bool) {D shore : ℕ} {a : ℝ}
    (host : Bounds (univ : Finset (Fin n)) c H side D shore a)
    (large : a+(D:ℝ) ≤ ((n/6:ℕ):ℝ)) {w z : Fin n} (wz : w ≠ z)
    (defect : ¬(c s(w,z) ∈ H ↔ side w ≠ side z)) : ∃ f, RainbowC6 c f := by
  classical
  let S : Finset (Fin n) := univ
  let k := c s(w,z)
  let crossing := decide (k ∈ H)
  let P := colorsIn H crossing
  have hk : k ∈ P := by
    by_cases h : k ∈ H <;> simp [P,crossing,colorsIn,h]
  obtain ⟨i,hi,j,hj,hij,hik,hjk⟩ := otherTwo P (colorsIn_card _ host.hH _) hk
  let A := shoreNeighbors S c side z i (side z ^^ crossing)
  let B := shoreNeighbors S c side w j (side w ^^ crossing)
  have properA := correct_on_shore S host.balanced H side z i (side z ^^ crossing)
    (by rw [paletteBool hi])
  have properB := correct_on_shore S host.balanced H side w j (side w ^^ crossing)
    (by rw [paletteBool hj])
  change n/6 ≤ A.card + (defects c H side z).card + Sᶜ.card at properA
  change n/6 ≤ B.card + (defects c H side w).card + Sᶜ.card at properB
  have countA : a ≤ A.card := by
    have hD : (defects c H side z).card ≤ D := host.good ⟨z,by simp⟩
    have e : ((n/6 : ℕ):ℝ) ≤ (A.card:ℝ)+(D:ℝ) := by
      have eq : Sᶜ.card = 0 := by simp [S]
      exact_mod_cast (show n/6 ≤ A.card+D by omega)
    linarith only [large,e]
  have countB : a ≤ B.card := by
    have hD : (defects c H side w).card ≤ D := host.good ⟨w,by simp⟩
    have e : ((n/6 : ℕ):ℝ) ≤ (B.card:ℝ)+(D:ℝ) := by
      have eq : Sᶜ.card = 0 := by simp [S]
      exact_mod_cast (show n/6 ≤ B.card+D by omega)
    linarith only [large,e]
  have ends (x : S) (hx : x ∈ A) (y : S) (hy : y ∈ B) : side y = (side x ^^ !crossing) := by
    rw [((mem_shoreNeighbors S c side w j _ y).mp hy).2.2,
      ((mem_shoreNeighbors S c side z i _ x).mp hx).2.2]
    change ¬ (k ∈ H ↔ side w ≠ side z) at defect
    cases hw : side w <;> cases hz : side z <;> by_cases h : k ∈ H <;>
      simp_all [crossing]
  obtain ⟨x,hx,y,hy,hBlock,u,hu,v,hv,huX,hvX,huY,hvY,huv,p,q,r,hpq,hpr,hqr,hp,hq,hr,e₁,e₂,e₃⟩ :=
    core_rainbow_path S host.balanced H host.hH side (!crossing) host.good host.sideSize
      A B ends host.positive countA countB host.sparse host.loss
      (fun y => marked S y y) (fun _ => marked S w z) 2 2
      (fun _ _ => marked_card _ _ _) (fun _ _ => marked_card _ _ _) host.long
  obtain ⟨hxz,hxi,_⟩ := (mem_shoreNeighbors S c side z i _ x).mp hx
  obtain ⟨hyw,hyj,_⟩ := (mem_shoreNeighbors S c side w j _ y).mp hy
  have hxw : (x : Fin n) ≠ w := by
    intro h
    apply hik
    rw [h,Sym2.eq_swap] at hxi
    exact hxi.symm
  have hyz : (y : Fin n) ≠ z := by
    intro h
    apply hjk
    rwa [h,eq_comm] at hyj
  simp only [mem_marked,not_or] at hBlock hu hv
  have native {a b : S} (h : a ≠ b) : (a : Fin n) ≠ b := fun he => h (Subtype.ext he)
  have distinct : ([(y:Fin n),w,z,(x:Fin n),(u:Fin n),(v:Fin n)] : List (Fin n)).Nodup := by
    have a₁ := native huX
    have a₂ := native hvX
    have a₃ := native huY
    have a₄ := native hvY
    have a₅ := native huv
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    grind
  have flip : c s((y:Fin n),w) = j := by rwa [Sym2.eq_swap]
  exact join distinct hj hk hi ((otherPalette _).1 hp) ((otherPalette _).1 hq)
    ((otherPalette _).1 hr) hjk hij.symm hik.symm hpq hpr hqr flip rfl hxi e₁ e₂ e₃

end Erdos811CloseCycles

end


-- Erdos811CloseNumbers
section


namespace Erdos811CloseNumbers

theorem long_enough {a d s : ℝ} (hd : (10:ℝ)^44 ≤ d)
    (hs : 0 ≤ s) (size : s ≤ 7*d) (low : d/(10:ℝ)^11 ≤ a) (high : a ≤ d) :
    a*(12*((2:ℝ)+2)*s)+(2:ℝ)*(6*s^2) < a*(a^2/200000) := by
  have dpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have bpos : 0 < d/(10:ℝ)^11 := by positivity
  have apos : 0 < a := bpos.trans_le low
  have left₁ : a*s ≤ a*(7*d) := mul_le_mul_of_nonneg_left size apos.le
  have left₂ : a*(7*d) ≤ d*(7*d) := mul_le_mul_of_nonneg_right high (by positivity)
  have left₃ : s^2 ≤ (7*d)^2 := pow_le_pow_left₀ hs size 2
  have right : (d/(10:ℝ)^11)^3 ≤ a^3 := pow_le_pow_left₀ bpos.le low 3
  have coeff : (200000*925*(10:ℝ)^33) < d := lt_of_lt_of_le (by norm_num) hd
  have strong := mul_lt_mul_of_pos_right coeff (show 0 < d^2 by positivity)
  norm_num at right strong
  nlinarith only [left₁,left₂,left₃,right,strong]

theorem loss_enough {d s D shore a M B : ℝ} (d0 : 0 ≤ d) (s0 : 0 ≤ s)
    (size : s ≤ 7*d) (_hD : 0 ≤ D) (M0 : 0 < M) (B0 : 0 < B)
    (defect : D+1 ≤ d/M) (shores : 3*d-shore ≤ d/M)
    (low : d/B ≤ a) (budget : 27/M ≤ 1/(10000*B^2)) :
    9*d^2-shore^2+3*(D+1)*s ≤ a^2/10000 := by
  have e₁ := mul_le_mul_of_nonneg_left shores (show 0 ≤ 6*d by positivity)
  have e₂ := mul_le_mul_of_nonneg_right defect s0
  have e₃ := mul_le_mul_of_nonneg_left size (show 0 ≤ d/M by positivity)
  have est : 9*d^2-shore^2+3*(D+1)*s ≤ 27*d^2/M := by
    have hsquare : 0 ≤ (3*d-shore)^2 := sq_nonneg _
    rw [show 27*d^2/M = 27*d*(d/M) by ring]
    nlinarith only [e₁,e₂,e₃,hsquare]
  have coeff := mul_le_mul_of_nonneg_right budget (sq_nonneg d)
  have e₄ := pow_le_pow_left₀ (show 0 ≤ d/B by positivity) low 2
  have r₁ : (27/M)*d^2 = 27*d^2/M := by ring
  have r₂ : (1/(10000*B^2))*d^2 = (d/B)^2/10000 := by ring
  rw [r₁,r₂] at coeff
  linarith only [est,coeff,e₄]

theorem core_not_too_small {n D C : ℕ} (hd : 0 < n/6)
    (Ddef : D = (n/6)/10^32) (nSize : n ≤ 7*(n/6))
    (total : ((D+1:ℕ):ℝ)*(C:ℝ) ≤ (1/(10:ℝ)^68)*(n:ℝ)^2) : C ≤ D := by
  by_contra! large
  let d := n/6
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have nBound : (n:ℝ) ≤ 7*(d:ℝ) := by exact_mod_cast nSize
  have nSquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) nBound 2
  have DBound : (d:ℝ) < (10:ℝ)^32*((D:ℝ)+1) := by
    have natBound : d < (10:ℕ)^32*(D+1) := by omega
    exact_mod_cast natBound
  have DR : (d:ℝ)/(10:ℝ)^32 < (D:ℝ)+1 := (div_lt_iff₀ (by positivity)).2 (by simpa [mul_comm] using DBound)
  have e := pow_lt_pow_left₀ DR (show 0 ≤ (d:ℝ)/(10:ℝ)^32 by positivity) (by decide : 2 ≠ 0)
  have cr : (D:ℝ)+1 ≤ C := by exact_mod_cast large
  have lower := mul_le_mul_of_nonneg_left cr (show 0 ≤ (D:ℝ)+1 by positivity)
  push_cast at total
  norm_num at e total
  nlinarith only [e,lower,total,nSquare,sq_nonneg (d:ℝ)]

end Erdos811CloseNumbers

end


-- Erdos811Relabel
section


open Finset Erdos811Core Erdos811CoreMatrices Erdos811CoreShores Erdos811Walks
open OMA.S_erdos_811

namespace Erdos811Relabel

theorem common_side {U : Type*} [DecidableEq U] (P : Finset U) (hP : P.card = 3)
    (N : U → Bool → ℕ) (m : ℕ) (enough : ∀ i ∈ P, ∃ b, m ≤ N i b)
    (same : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ b, m ≤ N i b → m ≤ N j (!b) → False) :
    ∃ b, ∀ i ∈ P, m ≤ N i b ∧ N i (!b) < m := by
  classical
  obtain ⟨i,j,k,hij,_,_,rfl⟩ := card_eq_three.mp hP
  have hi : i ∈ ({i,j,k} : Finset U) := by simp
  have hj : j ∈ ({i,j,k} : Finset U) := by simp
  obtain ⟨b,hb⟩ := enough i hi
  have agree (l : U) (hl : l ∈ ({i,j,k} : Finset U)) (ne : l ≠ i) :
      m ≤ N l b ∧ N l (!b) < m := by
    have other : N l (!b) < m :=
      lt_of_not_ge (same i hi l hl ne.symm b hb)
    obtain ⟨c,hc⟩ := enough l hl
    have eq : c = b := by
      cases b <;> cases c <;> simp_all <;> omega
    exact ⟨eq ▸ hc,other⟩
  have hjb := (agree j hj hij.symm).1
  refine ⟨b,fun l hl => ?_⟩
  by_cases h : l = i
  · subst l
    exact ⟨hb,lt_of_not_ge (same j hj i hi hij.symm b hjb)⟩
  · exact agree l hl h

theorem summed_shore {n : ℕ} (S : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 6)
    (side : Fin n → Bool) (u : Fin n) (b : Bool) :
    ∑ i, (shoreNeighbors S c side u i b).card ≤ sideCount side b := by
  classical
  let T := (univ : Finset S).filter (fun w : S => (w : Fin n) ≠ u ∧ side w = b)
  let hue (w : S) := c s(u,↑w)
  have eq (i : Fin 6) : shoreNeighbors S c side u i b = T.filter (fun w => hue w = i) := by
    ext w
    simp only [mem_shoreNeighbors,mem_filter,T,mem_univ,true_and,hue]
    tauto
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter T univ hue]
  simp only [mem_univ,filter_true]
  let W := (univ : Finset (Fin n)).filter (fun w => side w = b)
  have sub : T ⊆ W.subtype (· ∈ S) := by
    intro w hw
    simp [T,W] at hw ⊢
    exact hw.2
  calc
    _ ≤ (W.subtype (· ∈ S)).card := card_le_card sub
    _ = (W∩S).card := subtype_card _ _
    _ ≤ _ := card_le_card inter_subset_left

/-- Large same-palette neighborhoods determine one side per vertex.
    The two palettes determine opposite shores, and existing core labels agree. -/
theorem relabel {n : ℕ} {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c) (S : Finset (Fin n))
    (H : Finset (Fin 6)) (hH : H.card = 3) (side : Fin n → Bool) {D m : ℕ}
    (good : ∀ x : S, (defects c H side x).card ≤ D)
    (width : ∀ b, sideCount side b ≤ 3*(n/6)+D+1)
    (ample : 2*m+Sᶜ.card ≤ n/6)
    (coreAmple : m+D+Sᶜ.card ≤ n/6)
    (split : 3*(n/6)+D+1 < 6*(n/6-(Sᶜ.card+m)))
    (same : ∀ (u : Fin n) (e : Bool), ∀ i ∈ colorsIn H e, ∀ j ∈ colorsIn H e,
      i ≠ j → ∀ b, m ≤ (shoreNeighbors S c side u i b).card →
        m ≤ (shoreNeighbors S c side u j (!b)).card → False) :
    ∃ side' : Fin n → Bool, (∀ x : S, side' x = side x) ∧
      ∀ u, (defects c H side' u).card ≤ 6*m+Sᶜ.card := by
  classical
  let N (u : Fin n) (i : Fin 6) (b : Bool) := (shoreNeighbors S c side u i b).card
  have any (u : Fin n) (i : Fin 6) : ∃ b, m ≤ N u i b := by
    have h := shoreNeighbor_partition S balanced side u i
    by_contra! no
    have f := no false
    have t := no true
    change n/6 ≤ N u i false + N u i true + Sᶜ.card at h
    omega
  have sides (u : Fin n) (e : Bool) : ∃ b, ∀ i ∈ colorsIn H e, m ≤ N u i b ∧ N u i (!b) < m :=
    common_side _ (colorsIn_card H hH e) (N u) m (fun i _ => any u i) (same u e)
  choose s hs using sides
  have other (u : Fin n) : s u true = !(s u false) := by
    have ne : s u true ≠ s u false := by
      intro eq
      let b := s u false
      have wrong (i : Fin 6) : N u i (!b) < m := by
        by_cases hi : i ∈ H
        · have h := (hs u true i (by simp [colorsIn,hi])).2
          rwa [eq] at h
        · exact (hs u false i (by simp [colorsIn,hi])).2
      have large (i : Fin 6) : n/6-(Sᶜ.card+m) ≤ N u i b := by
        have partition := shoreNeighbor_partition S balanced side u i
        have w := wrong i
        change n/6 ≤ N u i false + N u i true + Sᶜ.card at partition
        cases h : b <;> simp only [h,Bool.not_false,Bool.not_true] at w ⊢ <;> omega
      have mass : 6*(n/6-(Sᶜ.card+m)) ≤ ∑ i : Fin 6, N u i b := by
        simpa only [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using
          (sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ => large i))
      have cap := summed_shore S c side u b
      have w := width b
      change (∑ i, N u i b) ≤ sideCount side b at cap
      omega
    cases h₁ : s u false <;> cases h₂ : s u true <;> simp_all
  let side' (u : Fin n) := s u false
  have agree (u : S) : side' u = side u := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (colorsIn H false).card by rw [colorsIn_card _ hH]; decide)
    have proper : side (u : Fin n) = (side u ^^ decide (i ∈ H)) := by
      have h : i ∉ H := by simpa [colorsIn] using hi
      simp [h]
    have big := correct_on_shore S balanced H side u i (side u) proper
    have cap := good u
    have wrong := (hs u false i hi).2
    change n/6 ≤ N u i (side u) + (defects c H side u).card + Sᶜ.card at big
    change s u false = side u
    cases h₁ : s u false <;> cases h₂ : side (u : Fin n) <;>
      simp only [h₁,h₂,Bool.not_false,Bool.not_true] at wrong big ⊢ <;> omega
  refine ⟨side',agree,?_⟩
  intro u
  let unwanted (i : Fin 6) :=
    (shoreNeighbors S c side u i (!(s u (decide (i ∈ H))))).map (Function.Embedding.subtype (· ∈ S))
  have wrong (i : Fin 6) : (unwanted i).card ≤ m := by
    have reports : i ∈ colorsIn H (decide (i ∈ H)) := by
      by_cases hi : i ∈ H <;> simp [colorsIn,hi]
    simpa only [unwanted,card_map] using (hs u _ i reports).2.le
  have cover : defects c H side' u ⊆ Sᶜ ∪ (univ.biUnion unwanted) := by
    intro v hv
    by_cases inS : v ∈ S
    · let i := c s(u,v)
      have sideEq := agree ⟨v,inS⟩
      obtain ⟨ne,notFit⟩ := (mem_filter.mp hv).2
      have notOld : side v = !(s u (decide (i ∈ H))) := by
        change ¬ (i ∈ H ↔ side' v ≠ side' u) at notFit
        change side' v = side v at sideEq
        rw [sideEq] at notFit
        by_cases hi : i ∈ H
        · cases a : s u false <;> cases b : side v <;>
            simp_all [side',hi,other u]
        · cases a : s u false <;> cases b : side v <;>
            simp_all [side',hi]
      have mem : (⟨v,inS⟩ : S) ∈ shoreNeighbors S c side u i (!(s u (decide (i ∈ H)))) :=
        (mem_shoreNeighbors S c side u i _ _).2 ⟨ne,rfl,notOld⟩
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨_,mem,rfl⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_compl.mpr inS))
  have sums : (univ.biUnion unwanted).card ≤ 6*m := by
    refine card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] using
      (sum_le_sum (s := (univ : Finset (Fin 6))) (fun i _ => wrong i))
  have bound := (card_le_card cover).trans (card_union_le _ _)
  omega

end Erdos811Relabel

end


-- Erdos811LawSystem
section


open Finset Erdos811Moments Erdos811Mixed Erdos811ParityApprox OMA.S_erdos_811

namespace Erdos811LawSystem

def farFromCuts {n : ℕ} (δ : ℝ) (c : Sym2 (Fin n) → Fin 6) : Prop :=
  ∀ H : Finset (Fin 6), H.card = 3 → ∀ s : Fin n → Bool, ∀ e : Bool,
    δ ≤ avg (fun x => avg (fun y => bit (palette H (c s(x,y)) != (s x ^^ s y ^^ e))))

end Erdos811LawSystem

end


-- Erdos811Assembly
section


open OMA.S_erdos_811 Erdos811LawSystem

namespace Erdos811Assembly

def RobustClosing : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, n % 6 = 1 →
    ∀ c : Sym2 (Fin n) → Fin 6, Balanced c → (∀ f, ¬ RainbowC6 c f) → farFromCuts δ c

end Erdos811Assembly

end


-- Erdos811RobustClosing
section


open Finset Erdos811Core Erdos811CoreShores Erdos811CloseCycles Erdos811CloseHost
open Erdos811CloseNumbers Erdos811Walks Erdos811LawSystem Erdos811Relabel
open Erdos811ParityApprox Erdos811Mixed Erdos811Moments OMA.S_erdos_811

namespace Erdos811RobustClosing

noncomputable def tolerance : ℝ := 1/(10:ℝ)^68

theorem cut_forces_rainbow {n : ℕ} (largeN : 6*10^44+1 ≤ n) (adm : n % 6 = 1)
    {c : Sym2 (Fin n) → Fin 6} (balanced : Balanced c) (H : Finset (Fin 6))
    (hH : H.card = 3) (side : Fin n → Bool)
    (close : error (fun x y => palette H (c s(x,y))) side side ≤ tolerance) :
    ∃ f, RainbowC6 c f := by
  classical
  by_contra! free
  let d := n/6
  let D := d/10^32
  let m := d/10^10
  let S := core c H side D
  let C := Sᶜ.card
  let shore := 3*d-(D+C)
  let a : ℝ := (m:ℝ)/2
  have big : 10^44 ≤ d := by dsimp [d]; omega
  have bigR : (10:ℝ)^44 ≤ d := by exact_mod_cast big
  have pos : 0 < n/6 := by change 0 < d; omega
  have nSize : n ≤ 7*d := by dsimp [d]; omega
  have size (T : Finset (Fin n)) : T.card ≤ 7*d :=
    (by simpa using card_le_card (subset_univ T) : T.card ≤ n).trans nSize
  have sizeR (T : Finset (Fin n)) : (T.card:ℝ) ≤ 7*(d:ℝ) := by exact_mod_cast size T
  have total : ((D+1:ℕ):ℝ)*(C:ℝ) ≤ tolerance*(n:ℝ)^2 := by
    have cardSum := core_discard_bound c H side D
    have e : ((D+1:ℕ):ℝ)*(C:ℝ) ≤ ∑ x, ((defects c H side x).card:ℝ) := by exact_mod_cast cardSum
    have count := defect_total_bound (show 0 < n by omega) c H side
    exact e.trans (count.trans (mul_le_mul_of_nonneg_right close (sq_nonneg _)))
  have cSmall : C ≤ D := core_not_too_small pos rfl nSize total
  have natD : 10^30*(D+1) ≤ d := by dsimp [D]; omega
  have natC : 10^30*(D+C) ≤ d := by dsimp [D] at cSmall ⊢; omega
  have dSmall : (D:ℝ)+1 ≤ (d:ℝ)/(10:ℝ)^30 := by
    have h : (10:ℝ)^30*((D:ℝ)+1) ≤ d := by exact_mod_cast natD
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have sumSmall : ((D:ℝ)+C) ≤ (d:ℝ)/(10:ℝ)^30 := by
    have h : (10:ℝ)^30*((D:ℝ)+C) ≤ d := by exact_mod_cast natC
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have lowA : (d:ℝ)/(10:ℝ)^11 ≤ a := by
    have h : d ≤ 50000000000*m := by dsimp [m]; omega
    have h' : (d:ℝ) ≤ 50000000000*(m:ℝ) := by exact_mod_cast h
    norm_num [a]
    linarith only [h']
  have highA : a ≤ (d:ℝ) := by
    have h : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by dsimp [m]; omega)
    dsimp [a]
    linarith only [h,Nat.cast_nonneg (α := ℝ) m]
  have dpos : (0:ℝ) < d := by exact_mod_cast pos
  have aPos : 0 < a := (show 0 < (d:ℝ)/(10:ℝ)^11 by positivity).trans_le lowA
  have hMin : 4 ≤ m := by dsimp [m]; omega
  have enough : S.Nonempty := by
    by_contra! h
    have eq : C = n := by simp [C,h]
    dsimp [d,D] at cSmall
    omega
  obtain ⟨x,hx⟩ := enough
  have good (y : S) : (defects c H side y).card ≤ D := (mem_filter.mp y.property).2
  have bounded (b : Bool) := shore_bounds balanced adm H hH side x (good ⟨x,hx⟩) b
  have lower (b : Bool) : shore ≤ sideCount (fun v : S => side v) b := by
    have one := (bounded b).1
    have two := sideCount_subtype S side b
    change 3*d ≤ sideCount side b+D at one
    change sideCount side b ≤ sideCount (fun v : S => side v) b+C at two
    dsimp [shore]
    omega
  have lowerR : 3*(d:ℝ)-(shore:ℝ) ≤ (d:ℝ)/(10:ℝ)^30 := by
    have b : shore+(D+C) = 3*d := Nat.sub_add_cancel (by omega)
    have br : (shore:ℝ)+((D:ℝ)+C) = 3*(d:ℝ) := by exact_mod_cast b
    linarith only [sumSmall,br]
  have sparse : 2*((D:ℝ)+1) ≤ a := by
    norm_num at dSmall lowA
    linarith only [dSmall,lowA,dpos]
  have host : Bounds S c H side D shore a :=
    ⟨balanced,hH,good,lower,aPos,sparse,
      loss_enough dpos.le (Nat.cast_nonneg _) (sizeR S) (Nat.cast_nonneg _)
        (M := (10:ℝ)^30) (B := (10:ℝ)^11) (by positivity) (by positivity)
        dSmall lowerR lowA (by norm_num),
      long_enough bigR (Nat.cast_nonneg _) (sizeR S) lowA highA⟩
  have ample : 4*(D+C) ≤ d := by omega
  have common : 2*m+C ≤ d := by dsimp [m]; omega
  have coreCommon : m+D+C ≤ d := by dsimp [m]; omega
  have split : 3*d+D+1 < 6*(d-(C+m)) := by dsimp [m]; omega
  obtain ⟨side',keep,tiny⟩ :=
    relabel balanced S H hH side good (fun b => (bounded b).2)
      common coreCommon split
      (fun u e i hi j hj hij b ha hb => noOpposite H side S host pos ample hMin free u b e hi hj hij ha hb)
  let D' := 6*m+C
  let shore' := 3*d-D'
  let a' := (d:ℝ)/2
  have uniform (v : (univ : Finset (Fin n))) : (defects c H side' v).card ≤ D' := tiny v
  have width' (b : Bool) : shore' ≤ sideCount (fun v : (univ : Finset (Fin n)) => side' v) b := by
    have one := (shore_bounds balanced adm H hH side' x (tiny x) b).1
    have two := sideCount_subtype (univ : Finset (Fin n)) side' b
    simp only [compl_univ,card_empty,add_zero] at two
    change 3*d ≤ sideCount side' b+D' at one
    dsimp [shore']
    omega
  have nD' : 10^8*(D'+1) ≤ d := by dsimp [D',m]; omega
  have D'R : (D':ℝ)+1 ≤ (d:ℝ)/(10:ℝ)^8 := by
    have h : (10:ℝ)^8*((D':ℝ)+1) ≤ d := by exact_mod_cast nD'
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have shore'R : 3*(d:ℝ)-(shore':ℝ) ≤ (d:ℝ)/(10:ℝ)^8 := by
    have eq : shore'+D' = 3*d := Nat.sub_add_cancel (by omega)
    have cEq : (shore':ℝ)+(D':ℝ) = 3*(d:ℝ) := by exact_mod_cast eq
    linarith only [D'R,cEq]
  have a'low : (d:ℝ)/(10:ℝ)^11 ≤ a' := by norm_num [a']; linarith only [dpos]
  have a'high : a' ≤ d := by dsimp [a']; linarith only [dpos]
  have a'sparse : 2*((D':ℝ)+1) ≤ a' := by norm_num at D'R; dsimp [a']; linarith only [D'R,dpos]
  have host' : Bounds (univ : Finset (Fin n)) c H side' D' shore' a' :=
    ⟨balanced,hH,uniform,width',by dsimp [a']; positivity,a'sparse,
      loss_enough dpos.le (Nat.cast_nonneg _) (sizeR _) (Nat.cast_nonneg _)
        (M := (10:ℝ)^8) (B := 2) (by positivity) (by positivity)
        D'R shore'R (le_refl a') (by norm_num),
      long_enough bigR (Nat.cast_nonneg _) (sizeR _) a'low a'high⟩
  have largeFinal : a'+(D':ℝ) ≤ ((n/6:ℕ):ℝ) := by
    change a'+(D':ℝ) ≤ (d:ℝ)
    norm_num at D'R
    dsimp [a']
    linarith only [D'R,dpos]
  obtain ⟨u,v,huv,defect⟩ := Erdos811Finite.exists_defect (show 7 ≤ n by omega) adm balanced H hH side'
  obtain ⟨f,hf⟩ := rainbow_from_defect H side' host' largeFinal huv (by simpa [ne_comm] using defect)
  exact free f hf

theorem robust_closing : Erdos811Assembly.RobustClosing := by
  refine ⟨tolerance,by unfold tolerance; positivity,6*10^44+1,?_⟩
  intro n hn adm c balanced free H hH side sign
  have complement : (Hᶜ : Finset (Fin 6)).card = 3 := by simp [Finset.card_compl,hH]
  by_contra! close
  cases sign
  · simp only [Bool.xor_false] at close
    obtain ⟨f,hf⟩ := cut_forces_rainbow hn adm balanced H hH side close.le
    exact free f hf
  · have point (x y : Fin n) :
        bit (palette Hᶜ (c s(x,y)) != (side x ^^ side y)) =
          bit (palette H (c s(x,y)) != (side x ^^ side y ^^ true)) := by
      by_cases mem : c s(x,y) ∈ H <;> cases a : side x <;> cases b : side y <;>
        simp [palette,mem]
    have near : error (fun x y => palette Hᶜ (c s(x,y))) side side ≤ tolerance := by
      unfold error
      simp only [point]
      exact close.le
    obtain ⟨f,hf⟩ := cut_forces_rainbow hn adm balanced Hᶜ complement side near
    exact free f hf

end Erdos811RobustClosing

end


-- Erdos811ParityClosing
section


theorem Erdos811ParityClosing.proof : OMA.R_erdos_811_R1_H2_R1.H1 := by
  obtain ⟨δ,hδ,N,hN⟩ := Erdos811RobustClosing.robust_closing
  refine ⟨δ,hδ,N,fun n hn mod c balanced free H hH side flip => ?_⟩
  have h := hN n hn mod c balanced free H hH side flip
  simpa [Erdos811Moments.avg,Erdos811Mixed.palette,Erdos811ParityApprox.bit] using h


end

theorem OMA.solution : OMA.R_erdos_811_R1_H2_R1.H1 := Erdos811ParityClosing.proof

