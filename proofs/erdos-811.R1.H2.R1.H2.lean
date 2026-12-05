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


-- Erdos811ExtensionSupport
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Weights Erdos811LimitLower Erdos811Mixed
open Erdos811Marginals Erdos811Sampling

namespace Erdos811ExtensionSupport

abbrev Word (k : ℕ) := Fin k → Fin 6

noncomputable def occupied {k : ℕ} (p : Profile k) : Finset (Word k) :=
  univ.filter (fun q => 0 < (p q : ℝ))

theorem mem_occupied {k : ℕ} {p : Profile k} {q : Word k} :
    q ∈ occupied p ↔ 0 < (p q : ℝ) := by simp [occupied]

theorem measurable_occupied {k : ℕ} (S : Finset (Word k)) :
    MeasurableSet {p : Profile k | occupied p = S} := by
  simp only [Finset.ext_iff,Set.ofPred_forall,mem_occupied]
  apply MeasurableSet.iInter
  intro q
  have cell : MeasurableSet {p : Profile k | 0 < (p q : ℝ)} :=
    measurableSet_lt measurable_const (by fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811Sampling.residual])
  by_cases h : q ∈ S
  · simpa only [h,iff_true] using cell
  · simpa only [h,iff_false,Set.compl_ofPred] using cell.compl

theorem occupied_parent {k : ℕ} (p : Profile (k+1)) (q : Word k) :
    q ∈ occupied (parent p) ↔ ∃ i, Fin.snoc q i ∈ occupied p := by
  simp only [mem_occupied]
  exact parent_support p q

theorem parent_coordinate {k : ℕ} (p : Profile (k+1))
    (total : (∑ w, (p w : ℝ)) = 1) (q : Word k) :
    (parent p q : ℝ) = ∑ l : Fin 6, (p (Fin.snoc q l) : ℝ) := by
  have upper : (∑ l : Fin 6, (p (Fin.snoc q l) : ℝ)) ≤ 1 := by
    rw [sum_snoc,sum_comm] at total
    exact (single_le_sum
      (fun w _ => sum_nonneg (fun l _ => (p (Fin.snoc w l)).property.1))
      (mem_univ q)).trans_eq total
  change min 1 _ = _
  exact min_eq_right upper

theorem parent_word_mass {k : ℕ} (p : Profile (k+1))
    (total : (∑ w, (p w : ℝ)) = 1) (condition : Word k → Bool) :
    mass (parent p) condition = mass p (fun w => condition (fun i => w i.castSucc)) := by
  simp only [mass,Finset.sum_filter,parent_coordinate p total]
  rw [sum_snoc,sum_comm (s := (univ : Finset (Fin 6))) (t := (univ : Finset (Word k)))]
  apply sum_congr rfl
  intro q _
  simp only [Fin.snoc_castSucc]
  by_cases h : condition q
  · simp [h]
  · simp [h]

theorem parent_transition {k : ℕ} (p : Profile (k+1))
    (total : (∑ w, (p w : ℝ)) = 1) (a b : Fin k) (u v : Fin 6) :
    transition (parent p) a b u v = transition p a.castSucc b.castSucc u v :=
  parent_word_mass p total _

/-- Each extension color has a witness over any positive-mass event
    with a prescribed positive root word. Witnesses can additionally be
    required to satisfy all almost-sure constraints on child profiles. -/
theorem foot_witness {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    {B : Set (Profile k)} (hB : MeasurableSet B) (positive : μ B ≠ 0)
    {q : Word k} (support : ∀ p ∈ B, q ∈ occupied p) (l : Fin 6)
    (calibration :
      (ν.withDensity (fun x => ENNReal.ofReal (x (Fin.snoc q l) : ℝ))).map parent =
        μ.withDensity (fun p => ENNReal.ofReal ((p q : ℝ)/6)))
    {typical : Profile (k+1) → Prop} (htypical : ∀ᵐ x ∂ν, typical x) :
    ∃ x, parent x ∈ B ∧ Fin.snoc q l ∈ occupied x ∧ typical x := by
  simp only [mem_occupied] at support ⊢
  exact positive_extension ν μ (u := fun x => (x (Fin.snoc q l) : ℝ))
    (v := fun p => (p q : ℝ)/6) (by fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811Sampling.residual]) (by fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811Sampling.residual]) calibration hB positive
    (fun p hp => div_pos (support p hp) (by norm_num)) htypical

/-- The positive lower bound on mixed membership supplies a witness
    over each positive-mass event of parent profiles. -/
theorem mixed_witness {k : ℕ} (ν : Measure (Profile (k+1))) (μ : Measure (Profile k))
    {B : Set (Profile k)} (hB : MeasurableSet B) (positive : μ B ≠ 0)
    (H : Finset (Fin 6)) (a b : Fin (k+1)) {δ : ℝ} (hδ : 0 < δ)
    (domination : μ.withDensity (fun _ => ENNReal.ofReal δ) ≤
      (ν.withDensity (fun p => ENNReal.ofReal (mixed p H a b))).map parent)
    {typical : Profile (k+1) → Prop} (htypical : ∀ᵐ x ∂ν, typical x) :
    ∃ x, parent x ∈ B ∧ 0 < agrees x H a b ∧ 0 < differs x H a b ∧ typical x := by
  obtain ⟨x,hx,hm,ht⟩ := positive_extension_of_le ν μ
    (u := fun p => mixed p H a b) (v := fun _ => δ) (by fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811Sampling.residual]) measurable_const
    domination hB positive (fun _ _ => hδ) htypical
  obtain ⟨ag,df⟩ := lt_min_iff.mp hm
  exact ⟨x,hx,ag,df,ht⟩

end Erdos811ExtensionSupport

end


-- Erdos811RootPermutations
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Limit Erdos811Weights Erdos811Sampling Erdos811Moments
open scoped Topology

namespace Erdos811RootPermutations

def rename {k : ℕ} (σ : Equiv.Perm (Fin k)) (p : Profile k) : Profile k :=
  fun w => p (w ∘ σ.symm)

theorem continuous_rename {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Continuous (rename σ) := by
  unfold rename
  fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]

theorem rename_empirical {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin n) :
    rename σ (empirical hn c a) = empirical hn c (a ∘ σ) := by
  funext w
  apply Subtype.ext
  change ↑(empirical hn c a (w ∘ σ.symm)) = (empirical hn c (a ∘ σ) w : ℝ)
  rw [empirical_eq,empirical_eq]
  have eq : block c a (w ∘ σ.symm) = block c (a ∘ σ) w := by
    ext z
    simp only [block,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · intro h i
      simpa using h (σ i)
    · intro h i
      simpa using h (σ.symm i)
  rw [eq]

theorem empirical_invariant {n k : ℕ} (hn : 0 < n) (c : Fin n → Fin n → Fin 6)
    (σ : Equiv.Perm (Fin k)) (g : Profile k → ℝ) (hg : Measurable g) :
    (∫ p, g (rename σ p) ∂(law k hn c : Measure (Profile k))) =
      ∫ p, g p ∂(law k hn c : Measure (Profile k)) := by
  rw [integral_law_avg hn c (fun p => g (rename σ p)) (hg.comp (continuous_rename σ).measurable),
    integral_law_avg hn c g hg]
  simp only [rename_empirical,avg]
  congr 1
  let reindex : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
    { toFun := fun a => a ∘ σ
      invFun := fun a => a ∘ σ.symm
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact reindex.sum_comp (fun a => g (empirical hn c a))

theorem invariant_limit {k : ℕ} {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Fin (orders t) → Fin (orders t) → Fin 6)
    {μ : ProbabilityMeasure (Profile k)}
    (conv : Tendsto (fun t => law k (pos t) (c t)) atTop (𝓝 μ)) (σ : Equiv.Perm (Fin k)) :
    (μ : Measure (Profile k)).map (rename σ) = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_rename σ).aemeasurable g.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique ((weak_test conv (g.continuous.comp (continuous_rename σ))).congr ?_)
    (weak_test conv g.continuous)
  intro t
  exact empirical_invariant (pos t) (c t) σ g g.continuous.measurable

theorem parent_law {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))
    (k : ℕ) :
    (μ (k+1) : Measure (Profile (k+1))).map parent = (μ k : Measure (Profile k)) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map (continuous_parent k).aemeasurable g.continuous.aestronglyMeasurable]
  exact limit_projection pos c conv g.continuous

theorem total_limit {k : ℕ} {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Fin (orders t) → Fin (orders t) → Fin 6)
    {μ : ProbabilityMeasure (Profile k)}
    (conv : Tendsto (fun t => law k (pos t) (c t)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (Profile k)), (∑ w, (p w : ℝ)) = 1 := by
  let test (p : Profile k) := |(∑ w, (p w : ℝ)) - 1|
  have ht : Continuous test := by unfold test; fun_prop [Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have lim := weak_test conv ht
  have zero : (∫ p, test p ∂(μ : Measure (Profile k))) = 0 := by
    apply tendsto_nhds_unique lim
    apply Tendsto.congr _ (tendsto_const_nhds (x := (0 : ℝ)))
    intro t
    rw [integral_law_avg (pos t) (c t) test ht.measurable]
    simp [test,empirical_total,avg]
  have ae_zero := (integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _) (compact_integrable _ ht)).mp zero
  filter_upwards [ae_zero] with p hp
  exact sub_eq_zero.mp (abs_eq_zero.mp hp)

end Erdos811RootPermutations

end


-- Erdos811Collisions
section


open Finset Erdos811Moments

namespace Erdos811Collisions

theorem equal_pair_count {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {i j : Fin (k+1)} (hij : i ≠ j) :
    ((univ : Finset (Fin (k+1) → V)).filter (fun f => f i = f j)).card ≤
      (Fintype.card V)^k := by
  let S := (univ : Finset (Fin (k+1) → V)).filter (fun f => f i = f j)
  let restrict : (Fin (k+1) → V) → (Fin k → V) := fun f l => f (j.succAbove l)
  have inj : Set.InjOn restrict (↑S : Set (Fin (k+1) → V)) := by
    intro f hf g hg heq
    have hfi : f i = f j := (mem_filter.mp hf).2
    have hgi : g i = g j := (mem_filter.mp hg).2
    have other : ∀ a : Fin k, f (j.succAbove a) = g (j.succAbove a) := congrFun heq
    have i_eq : f i = g i := by
      obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hij
      rw [← ha]
      exact other a
    funext a
    refine Fin.succAboveCases j ?_ other a
    exact hfi.symm.trans (i_eq.trans hgi)
  calc
    S.card = (S.image restrict).card := (card_image_of_injOn inj).symm
    _ ≤ Fintype.card (Fin k → V) := card_le_univ _
    _ = (Fintype.card V)^k := by simp

/-- Any `[0,1]` event which can occur only on a noninjective six-tuple
    has probability at most `36 / n` when sampled with replacement. -/
theorem avg_noninjective {n : ℕ} (hn : 0 < n) (f : (Fin 6 → Fin n) → ℝ)
    (cap : ∀ a, f a ≤ 1) (vanish : ∀ a, Function.Injective a → f a = 0) :
    avg f ≤ 36/(n:ℝ) := by
  classical
  let term (a : Fin 6 → Fin n) (pair : Fin 6 × Fin 6) : ℝ :=
    if pair.1 ≠ pair.2 ∧ a pair.1 = a pair.2 then 1 else 0
  have nonnegTerm (a : Fin 6 → Fin n) (pair : Fin 6 × Fin 6) :
      0 ≤ term a pair := by
    unfold term
    split <;> norm_num
  have point (a : Fin 6 → Fin n) : f a ≤ ∑ pair, term a pair := by
    by_cases ha : Function.Injective a
    · rw [vanish a ha]
      exact sum_nonneg (fun p _ => nonnegTerm a p)
    · unfold Function.Injective at ha
      push Not at ha
      obtain ⟨i,j,h,hij⟩ := ha
      exact (cap a).trans (by
        simpa [term, hij, h] using
          single_le_sum (f := term a) (fun p _ => nonnegTerm a p) (mem_univ (i,j)))
  have term_bound (p : Fin 6 × Fin 6) : (∑ a, term a p) ≤ (n:ℝ)^5 := by
    by_cases h : p.1 = p.2
    · have h0 : ∀ a, term a p = 0 := fun _ => by simp [term,h]
      simp [h0]
    · unfold term
      simp only [h, ne_eq, not_false_eq_true, true_and]
      rw [← Finset.natCast_card_filter]
      exact_mod_cast (show _ ≤ n^5 by simpa using (equal_pair_count (V := Fin n) h))
  have total : (∑ a, f a) ≤ 36 * (n:ℝ)^5 := by
    calc
      ∑ a, f a ≤ ∑ a, ∑ p, term a p := sum_le_sum (fun a _ => point a)
      _ = ∑ p, ∑ a, term a p := sum_comm
      _ ≤ ∑ _ : Fin 6 × Fin 6, (n:ℝ)^5 := sum_le_sum (fun p _ => term_bound p)
      _ = 36 * (n:ℝ)^5 := by norm_num
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [div_le_iff₀ (pow_pos hp _)]
  suffices (36/(n:ℝ)) * (n:ℝ)^6 = 36 * (n:ℝ)^5 by rwa [this]
  field_simp

end Erdos811Collisions

end


-- Erdos811CycleSampling
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811Moments Erdos811Marginals
open Erdos811Collisions Erdos811Limit Erdos811Weights OMA.S_erdos_811
open scoped Topology

namespace Erdos811CycleSampling

private theorem avg_binary {V W : Type*} [Fintype V] [Fintype W]
    (f : V × W → ℝ) : avg (fun v => avg (fun w => f (v,w))) = avg f := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, Fintype.sum_prod_type]
  rw [mul_comm (Fintype.card W : ℝ)]

private theorem avg_reindex {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (f : W → ℝ) : avg (f ∘ e) = avg f := by
  simp only [avg, Function.comp_apply, Equiv.sum_comp e f, Fintype.card_congr e]

private theorem prod_avg {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (f : I → V → ℝ) : (∏ i, avg (f i)) = avg (fun a : I → V => ∏ i, f i (a i)) := by
  classical
  simp only [avg, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib, Finset.prod_const,
    card_univ, Fintype.prod_sum]

def rootIndex (i : Fin 3) : Fin 6 := ⟨2*i.val, by omega⟩
def colIndex (i : Fin 3) : Fin 6 := ⟨2*i.val+1, by omega⟩

noncomputable def interleave (V : Type*) : ((Fin 3 → V) × (Fin 3 → V)) ≃ (Fin 6 → V) where
  toFun ar := ![ar.1 0, ar.2 0, ar.1 1, ar.2 1, ar.1 2, ar.2 2]
  invFun f := (fun i => f (rootIndex i), fun i => f (colIndex i))
  left_inv ar := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

noncomputable def tripleProduct (p : Profile 3) (g : Fin 6 → Fin 6) : ℝ :=
  ∏ i : Fin 3, transition p i (i+1) (g (rootIndex i)) (g (colIndex i))

theorem continuous_tripleProduct (g : Fin 6 → Fin 6) :
    Continuous (fun p => tripleProduct p g) := by
  unfold tripleProduct
  fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]

theorem tripleProduct_nonneg (p : Profile 3) (g : Fin 6 → Fin 6) :
    0 ≤ tripleProduct p g := prod_nonneg (fun _ _ => transition_nonneg _ _ _ _ _)

noncomputable def cycleEvent {n : ℕ} (c : Sym2 (Fin n) → Fin 6) (g : Fin 6 → Fin 6)
    (f : Fin 6 → Fin n) : ℝ :=
  if ∀ j, c s(f j,f (j+1)) = g j then 1 else 0

theorem sample_cycle {n : ℕ} (hn : 0 < n) (c : Sym2 (Fin n) → Fin 6) (g : Fin 6 → Fin 6) :
    avg (fun a => tripleProduct (empirical hn (fun x y => c s(x,y)) a) g) =
      avg (cycleEvent c g) := by
  classical
  unfold tripleProduct
  simp_rw [finite_transition, prod_avg]
  rw [← avg_reindex (interleave (Fin n)) (cycleEvent c g), ← avg_binary]
  congr 1
  funext a
  congr 1
  funext b
  simp only [Fin.prod_univ_three, cycleEvent, Fin.forall_fin_succ, Fin.forall_fin_zero,
    Function.comp_apply]
  change
    (if c s(a 0,b 0) = g 0 ∧ c s(a 1,b 0) = g 1 then (1:ℝ) else 0) *
    (if c s(a 1,b 1) = g 2 ∧ c s(a 2,b 1) = g 3 then 1 else 0) *
    (if c s(a 2,b 2) = g 4 ∧ c s(a 0,b 2) = g 5 then 1 else 0) =
    (if c s(a 0,b 0) = g 0 ∧ c s(b 0,a 1) = g 1 ∧
        c s(a 1,b 1) = g 2 ∧ c s(b 1,a 2) = g 3 ∧
        c s(a 2,b 2) = g 4 ∧ c s(b 2,a 0) = g 5 ∧ True then 1 else 0)
  rw [Sym2.eq_swap (a := b 0), Sym2.eq_swap (a := b 1), Sym2.eq_swap (a := b 2)]
  split_ifs <;> simp_all

theorem no_rainbow_product {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : ProbabilityMeasure (Profile 3)}
    (conv : Tendsto (fun t => law 3 (pos t) (fun x z => c t s(x,z))) atTop (𝓝 μ))
    (grow : Tendsto orders atTop atTop) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    {g : Fin 6 → Fin 6} (hg : Function.Injective g) :
    ∀ᵐ p ∂(μ : Measure _), tripleProduct p g = 0 := by
  have cont := continuous_tripleProduct g
  have eq := weak_test conv cont
  have zero : Tendsto
      (fun t => ∫ p, tripleProduct p g ∂(law 3 (pos t) (fun x z => c t s(x,z)) : Measure _))
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t => 36/(orders t:ℝ))
      (fun t => integral_nonneg (fun p => tripleProduct_nonneg p g)) (fun t => ?_) ?_
    · rw [integral_law_avg (pos t) _ _ cont.measurable, sample_cycle]
      apply avg_noninjective (pos t)
      · intro a
        unfold cycleEvent
        split <;> norm_num
      · intro a ha
        unfold cycleEvent
        rw [if_neg]
        intro h
        apply free t a
        refine ⟨ha, ?_⟩
        intro i j hEq
        exact hg (by rw [← h i, ← h j]; exact hEq)
    · simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (36:ℝ))).mul
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp grow)
  exact (integral_eq_zero_iff_of_nonneg (fun p => tripleProduct_nonneg p g)
    (compact_integrable _ cont)).mp (tendsto_nhds_unique eq zero)

end Erdos811CycleSampling

end


-- Erdos811LimitRectangle
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811Rectangle Erdos811Limit Erdos811Weights
open scoped Topology

namespace Erdos811LimitRectangle

theorem transpose_moments {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6) {k : ℕ}
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))
    (q r : Fin k → Fin 6) :
    (∫ p, (p q : ℝ) * (p r : ℝ) ∂(μ k : Measure (Profile k))) =
      ∫ p, ∏ i, (p ![q i,r i] : ℝ) ∂(μ 2 : Measure (Profile 2)) := by
  let f (p : Profile k) := (p q : ℝ) * (p r : ℝ)
  let g (p : Profile 2) := ∏ i, (p ![q i,r i] : ℝ)
  have hf : Continuous f := by unfold f; fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have hg : Continuous g := by unfold g; fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  apply tendsto_nhds_unique ((weak_test (conv k) hf).congr ?_) (weak_test (conv 2) hg)
  intro t
  rw [integral_law_avg (pos t) _ f hf.measurable, integral_law_avg (pos t) _ g hg.measurable]
  exact empirical_rectangle (pos t) _ (fun x z => by rw [Sym2.eq_swap]) q r

/-- A pair of words with a forbidden transition pattern on the dual shore
    cannot both occur in a typical profile. -/
theorem incompatible_columns {k : ℕ} (ν : ProbabilityMeasure (Profile k))
    (μ : ProbabilityMeasure (Profile 2)) (q r : Fin k → Fin 6)
    (transpose : (∫ p, (p q : ℝ) * (p r : ℝ) ∂(ν : Measure (Profile k))) =
      ∫ p, ∏ i, (p ![q i,r i] : ℝ) ∂(μ : Measure (Profile 2)))
    (forbidden : ∀ᵐ p ∂(μ : Measure (Profile 2)), ∃ i, (p ![q i,r i] : ℝ) = 0) :
    ∀ᵐ p ∂(ν : Measure (Profile k)), ¬ (0 < (p q : ℝ) ∧ 0 < (p r : ℝ)) := by
  have hne : ∀ᵐ p ∂(μ : Measure (Profile 2)), (∏ i, (p ![q i,r i] : ℝ)) = 0 := by
    filter_upwards [forbidden] with p hp
    obtain ⟨i,hi⟩ := hp
    exact Finset.prod_eq_zero (mem_univ i) hi
  have h₀ : (∫ p, (p q : ℝ) * (p r : ℝ) ∂(ν : Measure (Profile k))) = 0 := by
    rw [transpose]
    simpa using (integral_congr_ae hne)
  have hf : Continuous (fun p : Profile k => (p q : ℝ) * (p r : ℝ)) := by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have h := (integral_eq_zero_iff_of_nonneg
    (fun p => mul_nonneg (p q).property.1 (p r).property.1)
    (compact_integrable (ν : Measure (Profile k)) hf)).mp h₀
  filter_upwards [h] with p hp hpos
  exact (mul_pos hpos.1 hpos.2).ne' hp

end Erdos811LimitRectangle

end


-- Erdos811Variance
section


open Finset MeasureTheory Filter

namespace Erdos811Variance

/-- The centered rectangle-transposition identity turns a vanishing trace
    into joint vanishing of all pair coordinates. -/
theorem flat_of_trace {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : I → I → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun p => X i j p ^ 2) μ)
    (hj : ∀ i j, Integrable (fun p => X i i p * X j j p) μ)
    (rect : ∀ i j, (∫ p, X i j p ^ 2 ∂μ) = ∫ p, X i i p * X j j p ∂μ)
    (trace : ∀ᵐ p ∂μ, ∑ i, X i i p = 0) :
    ∀ᵐ p ∂μ, ∀ i j, X i j p = 0 := by
  classical
  have total : (∑ i, ∑ j, ∫ p, X i j p ^ 2 ∂μ) = 0 := by
    simp_rw [rect]
    have eq : (∫ p, (∑ i, X i i p) * (∑ j, X j j p) ∂μ) =
        ∑ i, ∑ j, ∫ p, X i i p * X j j p ∂μ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hj i j))]
      exact sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hj i j))
    rw [← eq]
    trans ∫ _ : Ω, (0:ℝ) ∂μ
    · apply integral_congr_ae
      filter_upwards [trace] with p hp
      simp [hp]
    · simp
  have nn (i j : I) : 0 ≤ ∫ p, X i j p ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  refine ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ?_))
  have row := (sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (fun l _ => nn k l))).mp total i (mem_univ i)
  have h := (sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp row j (mem_univ j)
  have a := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (X i j p)) (hi i j)).mp h
  filter_upwards [a] with p hp
  change X i j p ^ 2 = 0 at hp
  nlinarith

end Erdos811Variance

end


-- Erdos811LimitTrace
section


open Finset Filter MeasureTheory
open Erdos811Limit Erdos811LimitRectangle Erdos811Profile Erdos811Weights
open Erdos811Marginals Erdos811Variance OMA.S_erdos_811
open scoped Topology

namespace Erdos811LimitTrace

variable {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))
    (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1)
    (hc : ∀ t, Balanced (c t))

include conv grow modulus hc in
theorem first_moment (i j : Fin 6) :
    (∫ p, (p ![i,j] : ℝ) ∂(μ 2 : Measure (Profile 2))) = 1/36 := by
  let q : Fin 1 → Fin 6 := fun _ => i
  have word : Fin.snoc q j = ![i,j] := by
    funext t
    fin_cases t <;> rfl
  have calibration := limit_calibration pos c conv grow modulus hc
    (g := fun _ : Profile 1 => (1:ℝ)) continuous_const q j
  simp only [Erdos811Sampling.residual,one_mul,word] at calibration
  have leafCon : Continuous (fun p : Profile 2 => (p ![i,j] : ℝ)) := by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have parentCon : Continuous (fun p : Profile 2 => ((parent p q : ℝ)/6)) := by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  rw [integral_sub (compact_integrable _ leafCon) (compact_integrable _ parentCon)] at calibration
  have outcome := sub_eq_zero.mp calibration
  rw [outcome, limit_projection pos c conv (g := fun p : Profile 1 => (p q : ℝ)/6) (by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual])]
  have bal := balanced_limit pos c (conv 1) grow modulus hc 0 i
  have eq (p : Profile 1) : mass p (fun w => decide (w 0 = i)) = p q := by
    unfold mass
    rw [show (univ.filter (fun w : Fin 1 → Fin 6 => decide (w 0 = i) = true)) = {q} by
      ext w
      simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq,mem_singleton]
      constructor
      · intro h
        funext t
        fin_cases t
        exact h
      · rintro rfl
        rfl, sum_singleton]
  have aEq : ∀ᵐ p ∂(μ 1 : Measure (Profile 1)), (p q : ℝ)/6 = 1/36 := by
    filter_upwards [bal] with p hp
    rw [eq] at hp
    rw [hp]
    norm_num
  rw [integral_congr_ae aEq, integral_const]
  simp

noncomputable def centered (i j : Fin 6) (p : Profile 2) : ℝ := (p ![i,j] : ℝ) - 1/36

theorem continuous_centered (i j : Fin 6) : Continuous (centered i j) := by
  unfold centered
  fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811LimitTrace.centered, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]

include conv grow modulus hc in
theorem centered_transpose (i j : Fin 6) :
    (∫ p, centered i j p ^ 2 ∂(μ 2 : Measure (Profile 2))) =
      ∫ p, centered i i p * centered j j p ∂(μ 2 : Measure (Profile 2)) := by
  let M : Measure (Profile 2) := μ 2
  let f (a b : Fin 6) (p : Profile 2) : ℝ := (p ![a,b] : ℝ)
  have C (a b : Fin 6) : Continuous (f a b) := by unfold f; fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811LimitTrace.centered, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have one (a b : Fin 6) : (∫ p, f a b p ∂M) = 1/36 :=
    first_moment pos c conv grow modulus hc a b
  have core := transpose_moments pos c conv ![i,j] ![i,j]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at core
  change (∫ p, f i j p * f i j p ∂M) = ∫ p, f i i p * f j j p ∂M at core
  have expansion (a b d e : Fin 6) :
      (∫ p, centered a b p * centered d e p ∂M) =
        (∫ p, f a b p * f d e p ∂M) - (1/36)^2 := by
    have hf : Continuous (fun p => f a b p * f d e p) := (C _ _).mul (C _ _)
    have ha : Continuous (fun p => (1/36:ℝ)*f a b p) := continuous_const.mul (C _ _)
    have hd : Continuous (fun p => (1/36:ℝ)*f d e p) := continuous_const.mul (C _ _)
    have point (p : Profile 2) :
        centered a b p * centered d e p =
          (f a b p * f d e p - (1/36)*f a b p - (1/36)*f d e p) + (1/36)^2 := by
      unfold centered f
      ring
    simp_rw [point]
    rw [integral_add (f := fun p => f a b p * f d e p - (1/36)*f a b p - (1/36)*f d e p)
      (compact_integrable _ ((hf.sub ha).sub hd)) (integrable_const _),
      integral_sub (f := fun p => f a b p * f d e p - (1/36)*f a b p)
        (compact_integrable _ (hf.sub ha)) (compact_integrable _ hd),
      integral_sub (compact_integrable _ hf) (compact_integrable _ ha)]
    simp only [integral_const_mul,one,integral_const,probReal_univ,one_smul]
    ring
  simp only [pow_two]
  rw [expansion,expansion,core]

include conv grow modulus hc in
theorem all_pair_cells_positive
    (htrace : ∀ᵐ p ∂(μ 2 : Measure (Profile 2)), (1/6:ℝ) ≤ ∑ i, (p ![i,i] : ℝ)) :
    ∀ᵐ p ∂(μ 2 : Measure (Profile 2)), ∀ i j, (p ![i,j] : ℝ) = 1/36 := by
  let M : Measure (Profile 2) := μ 2
  let trace (p : Profile 2) := ∑ i, centered i i p
  have hCont : Continuous trace := by unfold trace; fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811LimitTrace.centered, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
  have sumCenter (p : Profile 2) : trace p = (∑ i, (p ![i,i] : ℝ)) - 1/6 := by
    unfold trace centered
    rw [sum_sub_distrib]
    norm_num
  have nonneg : ∀ᵐ p ∂M, 0 ≤ trace p := by
    filter_upwards [htrace] with p hp
    simpa [sumCenter] using sub_nonneg.mpr hp
  have zero : (∫ p, trace p ∂M) = 0 := by
    unfold trace
    rw [integral_finsetSum _ (fun i _ => compact_integrable _ (continuous_centered i i))]
    apply sum_eq_zero
    intro i _
    have E : Continuous (fun p : Profile 2 => (p ![i,i] : ℝ)) := by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811LimitTrace.centered, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]
    unfold centered
    rw [integral_sub (compact_integrable _ E) (integrable_const _),
      first_moment pos c conv grow modulus hc, integral_const]
    simp
  have vanish : ∀ᵐ p ∂M, trace p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae nonneg (compact_integrable _ hCont)).mp zero
  have flat := flat_of_trace M centered
      (fun i j => compact_integrable _ ((continuous_centered i j).pow 2))
      (fun i j => compact_integrable _ ((continuous_centered i i).mul (continuous_centered j j)))
      (centered_transpose pos c conv grow modulus hc) vanish
  filter_upwards [flat] with p hp i j
  exact sub_eq_zero.mp (hp i j)

end Erdos811LimitTrace

end


-- Erdos811FlatContradiction
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811Sampling Erdos811RootPermutations Erdos811Marginals
open Erdos811CycleSampling Erdos811LimitTrace OMA.S_erdos_811
open scoped Topology

namespace Erdos811FlatContradiction

theorem transition_renamed {k : ℕ} (p : Profile k) (σ : Equiv.Perm (Fin k))
    (a b : Fin k) (u v : Fin 6) :
    transition (rename σ p) a b u v = transition p (σ a) (σ b) u v := by
  classical
  let reindex : (Fin k → Fin 6) ≃ (Fin k → Fin 6) :=
    { toFun := fun w => w ∘ σ.symm
      invFun := fun w => w ∘ σ
      left_inv := fun w => by funext i; simp
      right_inv := fun w => by funext i; simp }
  simp only [transition,mass,Finset.sum_filter,decide_eq_true_eq,rename]
  have eq (w : Fin k → Fin 6) :
      (if w a = u ∧ w b = v then (p (w ∘ σ.symm) : ℝ) else 0) =
        (if reindex w (σ a) = u ∧ reindex w (σ b) = v then (p (reindex w) : ℝ) else 0) := by
    simp [reindex]
  simp_rw [eq]
  exact reindex.sum_comp (fun w => if w (σ a) = u ∧ w (σ b) = v then (p w : ℝ) else 0)

theorem transition_projection (p : Profile 3) (u v : Fin 6) :
    (parent p ![u,v] : ℝ) = min 1 (transition p 0 1 u v) := by
  classical
  change min 1 (∑ l : Fin 6, (p (Fin.snoc ![u,v] l) : ℝ)) = _
  congr 1
  rw [transition,mass,Finset.sum_filter,sum_snoc]
  apply sum_congr rfl
  intro l _
  have first (a : Fin 2 → Fin 6) :
      ((Fin.snoc a l : Fin 3 → Fin 6) 0 = u ∧
        (Fin.snoc a l : Fin 3 → Fin 6) 1 = v) ↔ a = ![u,v] := by
    constructor
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rintro rfl
      exact ⟨rfl,rfl⟩
  simp_rw [decide_eq_true_eq,first]
  simp

theorem uniform_pairs_impossible {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))
    (grow : Tendsto orders atTop atTop) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    (flat : ∀ᵐ p ∂(μ 2 : Measure (Profile 2)), ∀ u v, (p ![u,v] : ℝ) = 1/36) : False := by
  have parentLaw := parent_law pos c conv 2
  have posPair (i : Fin 3) (u v : Fin 6) :
      ∀ᵐ p ∂(μ 3 : Measure (Profile 3)), 0 < transition p i (i+1) u v := by
    let σ : Equiv.Perm (Fin 3) := Equiv.addRight i
    have ren := invariant_limit pos (fun t x z => c t s(x,z)) (conv 3) σ
    have proj : ((μ 3 : Measure (Profile 3)).map (rename σ)).map parent = μ 2 := by rw [ren, parentLaw]
    rw [Measure.map_map (continuous_parent 2).measurable (continuous_rename σ).measurable] at proj
    have flatCell : ∀ᵐ p ∂(μ 2 : Measure (Profile 2)), (p ![u,v] : ℝ) = 1/36 := by
      filter_upwards [flat] with p hp
      exact hp u v
    rw [← proj] at flatCell
    have measurableCell : MeasurableSet {p : Profile 2 | (p ![u,v] : ℝ) = 1/36} := by
      exact measurableSet_eq_fun (by fun_prop [Erdos811CycleSampling.tripleProduct, Erdos811LimitTrace.centered, Erdos811Marginals.mass, Erdos811Marginals.transition, Erdos811Mixed.agrees, Erdos811Mixed.differs, Erdos811Mixed.mixed, Erdos811Profile.parent, Erdos811RootPermutations.rename, Erdos811Sampling.residual]) measurable_const
    have pull := (ae_map_iff
      ((continuous_parent 2).comp (continuous_rename σ)).aemeasurable measurableCell).mp flatCell
    filter_upwards [pull] with p hp
    change (parent (rename σ p) ![u,v] : ℝ) = 1/36 at hp
    rw [transition_projection,transition_renamed] at hp
    have low : 0 < transition p (σ 0) (σ 1) u v := by
      apply (show (0:ℝ) < 1/36 by norm_num).trans_le
      rw [← hp]
      exact min_le_right _ _
    change 0 < transition p ((0 : Fin 3)+i) ((1 : Fin 3)+i) u v at low
    simpa [add_comm] using low
  have positive : ∀ᵐ p ∂(μ 3 : Measure (Profile 3)), 0 < tripleProduct p id := by
    have allPos := ae_all_iff.2 (fun i =>
      posPair i (rootIndex i) (colIndex i))
    filter_upwards [allPos] with p hp
    exact prod_pos (fun i _ => hp i)
  have zero := no_rainbow_product pos c (conv 3) grow free (g := id) Function.injective_id
  have impossible : ∀ᵐ p ∂(μ 3 : Measure (Profile 3)), False := by
    filter_upwards [positive,zero] with p hp hz
    exact hp.ne' hz
  have h1 := ae_iff.mp impossible
  simp at h1

theorem low_trace_has_positive_mass {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    {μ : (k : ℕ) → ProbabilityMeasure (Profile k)}
    (conv : ∀ k, Tendsto (fun t => law k (pos t) (fun x z => c t s(x,z))) atTop (𝓝 (μ k)))
    (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1) (hc : ∀ t, Balanced (c t))
    (free : ∀ t f, ¬ RainbowC6 (c t) f) :
    (μ 2 : Measure (Profile 2)) {p | (∑ i, (p ![i,i] : ℝ)) < 1/6} ≠ 0 := by
  intro zero
  have trace : ∀ᵐ p ∂(μ 2 : Measure (Profile 2)), (1/6:ℝ) ≤ ∑ i, (p ![i,i] : ℝ) := by
    rw [ae_iff]
    simpa only [not_le] using zero
  exact uniform_pairs_impossible pos c conv grow free
    (all_pair_cells_positive pos c conv grow modulus hc trace)

end Erdos811FlatContradiction

end


-- Erdos811PaletteGraph
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811LimitRectangle Erdos811Marginals

namespace Erdos811PaletteGraph

abbrev Color := Fin 6
abbrev Edge := Color × Color
abbrev PaletteGraph := Finset Edge

def edge (a b : Color) : Edge := (min a b,max a b)

noncomputable def pairGraph (p : Profile 2) : PaletteGraph :=
  univ.filter (fun ij => ij.1 < ij.2 ∧
    (0 < (p ![ij.1,ij.2] : ℝ) ∨ 0 < (p ![ij.2,ij.1] : ℝ)))

theorem oriented_pair_mem (p : Profile 2) {a b : Color} (ne : a ≠ b)
    (positive : 0 < (p ![a,b] : ℝ)) : edge a b ∈ pairGraph p := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp only [edge,min_eq_left h.le,max_eq_right h.le,pairGraph,mem_filter,mem_univ,
      true_and]
    exact ⟨h,Or.inl positive⟩
  · simp only [edge,min_eq_right h.le,max_eq_left h.le,pairGraph,mem_filter,mem_univ,
      true_and]
    exact ⟨h,Or.inr positive⟩

def wordTransitions {k : ℕ} (q r : Fin k → Color) : PaletteGraph :=
  (univ.filter (fun i => q i ≠ r i)).image (fun i => edge (q i) (r i))

theorem wordTransitions_subset {k : ℕ} (p : Profile 2) (q r : Fin k → Color)
    (positive : ∀ i, 0 < (p ![q i,r i] : ℝ)) : wordTransitions q r ⊆ pairGraph p := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact oriented_pair_mem p (mem_filter.mp hi).2 (positive i)

/-- A hereditary restriction on two-row palette graphs also constrains all
    transitions between any two positive words at a typical profile. -/
theorem dual_shore {k : ℕ} (ν : ProbabilityMeasure (Profile k))
    (μ : ProbabilityMeasure (Profile 2)) (cap : PaletteGraph → Prop)
    (hereditary : ∀ A B, A ⊆ B → cap B → cap A)
    (typical : ∀ᵐ p ∂(μ : Measure (Profile 2)), cap (pairGraph p))
    (transpose : ∀ q r, (∫ p, (p q : ℝ) * (p r : ℝ) ∂(ν : Measure (Profile k))) =
      ∫ p, ∏ i, (p ![q i,r i] : ℝ) ∂(μ : Measure (Profile 2))) :
    ∀ᵐ p ∂(ν : Measure (Profile k)), ∀ q r, 0 < (p q : ℝ) → 0 < (p r : ℝ) →
      cap (wordTransitions q r) := by
  refine ae_all_iff.2 (fun q => ae_all_iff.2 (fun r => ?_))
  by_cases h : cap (wordTransitions q r)
  · exact Eventually.of_forall (fun _ _ _ => h)
  · have forbidden : ∀ᵐ p ∂(μ : Measure (Profile 2)), ∃ i, (p ![q i,r i] : ℝ) = 0 := by
      filter_upwards [typical] with p hp
      by_contra! noZero
      exact h (hereditary _ _ (wordTransitions_subset p q r (fun i =>
        lt_of_le_of_ne (p ![q i,r i]).property.1 (noZero i).symm)) hp)
    have exclusive := incompatible_columns ν μ q r (transpose q r) forbidden
    filter_upwards [exclusive] with p hp hq hr
    exact False.elim (hp ⟨hq,hr⟩)

end Erdos811PaletteGraph

end


-- Erdos811LinkTypes
section


open Finset Erdos811PaletteGraph

namespace Erdos811LinkTypes

def simpleEdges : PaletteGraph := univ.filter (fun e => e.1 < e.2)

def colors (e : Edge) : Finset Color := {e.1,e.2}

def conflict (A : PaletteGraph) (e f : Edge) : Prop :=
  ∃ g ∈ A, Disjoint (colors e) (colors f) ∧
    Disjoint (colors e) (colors g) ∧ Disjoint (colors f) (colors g)

instance (A : PaletteGraph) (e f : Edge) : Decidable (conflict A e f) := by
  unfold conflict
  infer_instance

theorem conflict_comm (A : PaletteGraph) (e f : Edge) :
    conflict A e f ↔ conflict A f e := by
  unfold conflict
  constructor
  · rintro ⟨g,hg,h₁,h₂,h₃⟩
    exact ⟨g,hg,h₁.symm,h₃,h₂⟩
  · rintro ⟨g,hg,h₁,h₂,h₃⟩
    exact ⟨g,hg,h₁.symm,h₃,h₂⟩

def compatible (A U V : PaletteGraph) : Prop :=
  ∀ e ∈ U, ∀ f ∈ V, ¬ conflict A e f

def maximalOther (A U : PaletteGraph) : PaletteGraph :=
  simpleEdges.filter (fun f => ∀ e ∈ U, ¬ conflict A e f)

theorem mem_maximalOther {A U : PaletteGraph} {f : Edge} :
    f ∈ maximalOther A U ↔ f ∈ simpleEdges ∧ ∀ e ∈ U, ¬ conflict A e f := by
  classical
  simp [maximalOther]

theorem maximalOther_spec {A U V : PaletteGraph} (hV : V ⊆ simpleEdges) :
    V ⊆ maximalOther A U ↔ compatible A U V := by
  constructor
  · intro h e he f hf
    exact (mem_maximalOther.mp (h hf)).2 e he
  · intro h f hf
    exact mem_maximalOther.mpr ⟨hV hf, fun e he => h e he f hf⟩

theorem maximalOther_simple (A U : PaletteGraph) : maximalOther A U ⊆ simpleEdges :=
  fun _ hf => (mem_maximalOther.mp hf).1

theorem maximalOther_antitone {A U V : PaletteGraph} (incl : U ⊆ V) :
    maximalOther A V ⊆ maximalOther A U := by
  intro f hf
  obtain ⟨hs, h⟩ := mem_maximalOther.mp hf
  exact mem_maximalOther.mpr ⟨hs,fun e he => h e (incl he)⟩

theorem compatible_swap {A U V : PaletteGraph} (h : compatible A U V) :
    compatible A V U :=
  fun f hf e he hconf => h e he f hf ((conflict_comm A f e).mp hconf)

/-- Applying the compatibility operator twice yields a maximal ordered
    pair containing the initial pair. This verifies the completeness of
    the enumeration used by the rational pair-cap certificates. -/
theorem exists_maximal_containing {A U V : PaletteGraph} (hU : U ⊆ simpleEdges)
    (hV : V ⊆ simpleEdges) (h : compatible A U V) :
    ∃ U' V', U ⊆ U' ∧ V ⊆ V' ∧ maximalOther A U' = V' ∧ maximalOther A V' = U' := by
  let V' := maximalOther A U
  let U' := maximalOther A V'
  have inclV : V ⊆ V' := (maximalOther_spec hV).2 h
  have cov : compatible A U V' := (maximalOther_spec (maximalOther_simple A U)).1 (subset_refl _)
  have inclU : U ⊆ U' := (maximalOther_spec hU).2 (compatible_swap cov)
  have incl₁ : maximalOther A U' ⊆ V' := maximalOther_antitone inclU
  have cov' : compatible A V' U' := (maximalOther_spec (maximalOther_simple A V')).1 (subset_refl _)
  have incl₂ : V' ⊆ maximalOther A U' :=
    (maximalOther_spec (maximalOther_simple A U)).2 (compatible_swap cov')
  exact ⟨U',V',inclU,inclV,Subset.antisymm incl₁ incl₂,rfl⟩

end Erdos811LinkTypes

end


-- Erdos811LinkSampling
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811PaletteGraph Erdos811LinkTypes Erdos811Marginals
open Erdos811CycleSampling

namespace Erdos811LinkSampling

noncomputable def linkGraph {k : ℕ} (p : Profile k) (a b : Fin k) : PaletteGraph :=
  simpleEdges.filter (fun e => 0 < transition p a b e.1 e.2 ∨ 0 < transition p a b e.2 e.1)

theorem linkGraph_simple {k : ℕ} (p : Profile k) (a b : Fin k) :
    linkGraph p a b ⊆ simpleEdges := filter_subset _ _

theorem linkGraph_oriented {k : ℕ} (p : Profile k) (a b : Fin k) {i j : Color}
    (ne : i ≠ j) (positive : 0 < transition p a b i j) : edge i j ∈ linkGraph p a b := by
  rcases lt_or_gt_of_ne ne with h | h
  · simp only [edge,min_eq_left h.le,max_eq_right h.le,linkGraph,simpleEdges,mem_filter,mem_univ,true_and]
    exact ⟨h,Or.inl positive⟩
  · simp only [edge,min_eq_right h.le,max_eq_left h.le,linkGraph,simpleEdges,mem_filter,mem_univ,true_and]
    exact ⟨h,Or.inr positive⟩

theorem linkGraph_swap {k : ℕ} (p : Profile k) (a b : Fin k) :
    linkGraph p a b = linkGraph p b a := by
  unfold linkGraph
  simp_rw [← transition_swap p a b]
  simp [or_comm]

theorem measurable_hasEdge {k : ℕ} (a b : Fin k) (e : Edge) :
    MeasurableSet {p : Profile k | e ∈ linkGraph p a b} := by
  by_cases simple : e ∈ simpleEdges
  · simp only [linkGraph,mem_filter,simple,true_and,Set.ofPred_or]
    exact (measurableSet_lt measurable_const (continuous_transition a b e.1 e.2).measurable).union
      (measurableSet_lt measurable_const (continuous_transition a b e.2 e.1).measurable)
  · simp [linkGraph,simple]

theorem measurable_linkGraph {k : ℕ} (a b : Fin k) (G : PaletteGraph) :
    MeasurableSet {p : Profile k | linkGraph p a b = G} := by
  simp only [Finset.ext_iff,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  by_cases he : e ∈ G
  · simpa only [he,iff_true] using measurable_hasEdge a b e
  · simpa only [he,iff_false,Set.compl_ofPred] using (measurable_hasEdge a b e).compl

theorem measurable_contains {k : ℕ} (a b : Fin k) (G : PaletteGraph) :
    MeasurableSet {p : Profile k | G ⊆ linkGraph p a b} := by
  have cover : {p : Profile k | G ⊆ linkGraph p a b} =
      ⋂ e : ↥G, {p : Profile k | (e : Edge) ∈ linkGraph p a b} := by
    ext p
    simp [Finset.subset_iff,Subtype.forall]
  rw [cover]
  exact MeasurableSet.iInter fun e => measurable_hasEdge a b e

theorem linkGraph_realize {k : ℕ} (p : Profile k) (a b : Fin k)
    {e : Edge} (membership : e ∈ linkGraph p a b) :
    ∃ u v, u ≠ v ∧ colors (u,v) = colors e ∧ 0 < transition p a b u v := by
  obtain ⟨simple, h⟩ := mem_filter.mp membership
  have ne : e.1 ≠ e.2 := (mem_filter.mp simple).2.ne
  rcases h with h | h
  · exact ⟨e.1,e.2,ne,rfl,h⟩
  · exact ⟨e.2,e.1,ne.symm,pair_comm _ _,h⟩

private theorem six_distinct {a b c d e f : Color}
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f)
    (first : Disjoint (colors (a,b)) (colors (c,d)))
    (second : Disjoint (colors (a,b)) (colors (e,f)))
    (third : Disjoint (colors (c,d)) (colors (e,f))) :
    Function.Injective (![a,b,c,d,e,f] : Fin 6 → Color) := by
  simp only [colors,disjoint_left,mem_insert,mem_singleton] at first second third
  have h₁ (x y : Color) (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) : x ≠ y := by
    rintro rfl
    exact first hx hy
  have h₂ (x y : Color) (hx : x = a ∨ x = b) (hy : y = e ∨ y = f) : x ≠ y := by
    rintro rfl
    exact second hx hy
  have h₃ (x y : Color) (hx : x = c ∨ x = d) (hy : y = e ∨ y = f) : x ≠ y := by
    rintro rfl
    exact third hx hy
  let L := [a,b,c,d,e,f]
  have nd : L.Nodup := by
    simp [L, List.nodup_cons, ab,cd,ef, h₁ a c (Or.inl rfl) (Or.inl rfl),
      h₁ a d (Or.inl rfl) (Or.inr rfl), h₁ b c (Or.inr rfl) (Or.inl rfl),
      h₁ b d (Or.inr rfl) (Or.inr rfl), h₂ a e (Or.inl rfl) (Or.inl rfl),
      h₂ a f (Or.inl rfl) (Or.inr rfl), h₂ b e (Or.inr rfl) (Or.inl rfl),
      h₂ b f (Or.inr rfl) (Or.inr rfl), h₃ c e (Or.inl rfl) (Or.inl rfl),
      h₃ c f (Or.inl rfl) (Or.inr rfl), h₃ d e (Or.inr rfl) (Or.inl rfl),
      h₃ d f (Or.inr rfl) (Or.inr rfl)]
  have eq : (fun i : Fin 6 => L.get i) = ![a,b,c,d,e,f] := by
    funext i
    fin_cases i <;> rfl
  rw [← eq]
  exact nd.injective_get

/-- Vanishing of the sampling probability for each rainbow pattern gives
    the compatibility condition on the three link graphs. -/
theorem compatible_links (p : Profile 3)
    (forbidden : ∀ g : Fin 6 → Fin 6, Function.Injective g → tripleProduct p g = 0) :
    compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0) := by
  intro x hx y hy
  rintro ⟨z,hz,hxy,hxz,hyz⟩
  obtain ⟨a,b,hab,hzEq,ab⟩ := linkGraph_realize p 0 1 hz
  obtain ⟨c,d,hcd,hxEq,cd⟩ := linkGraph_realize p 1 2 hx
  obtain ⟨e,f,hef,hyEq,ef⟩ := linkGraph_realize p 2 0 hy
  let g : Fin 6 → Fin 6 := ![a,b,c,d,e,f]
  have hg : Function.Injective g :=
    six_distinct hab hcd hef (by rwa [hzEq,hxEq,disjoint_comm])
      (by rwa [hzEq,hyEq,disjoint_comm]) (by rwa [hxEq,hyEq])
  have pos : 0 < tripleProduct p g := by
    unfold tripleProduct
    rw [Fin.prod_univ_three]
    change 0 < transition p 0 1 a b * transition p 1 2 c d * transition p 2 0 e f
    exact mul_pos (mul_pos ab cd) ef
  exact pos.ne' (forbidden g hg)

theorem typical_compatible (μ : Measure (Profile 3))
    (h : ∀ g : Fin 6 → Fin 6, Function.Injective g →
      ∀ᵐ p ∂μ, tripleProduct p g = 0) :
    ∀ᵐ p ∂μ, compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0) := by
  have all : ∀ᵐ p ∂μ, ∀ g : Fin 6 → Fin 6,
      Function.Injective g → tripleProduct p g = 0 := by
    apply ae_all_iff.2
    intro g
    by_cases hg : Function.Injective g
    · filter_upwards [h g hg] with p hp _
      exact hp
    · exact Eventually.of_forall (fun _ hg' => False.elim (hg hg'))
  filter_upwards [all] with p hp
  exact compatible_links p hp

end Erdos811LinkSampling

end


-- Erdos811LawSystem
section


open Finset Filter MeasureTheory
open Erdos811Profile Erdos811RootPermutations Erdos811Marginals Erdos811Limit
open Erdos811LimitRectangle Erdos811LimitTrace Erdos811FlatContradiction
open Erdos811CycleSampling Erdos811LinkSampling Erdos811LinkTypes
open Erdos811Mixed Erdos811LimitLower Erdos811ParityApprox OMA.S_erdos_811
open Erdos811ExtensionSupport
open scoped Topology

namespace Erdos811LawSystem

/-- Analytic inputs to the six-color support analysis. Each law describes
    the color words of a random column at a specified number of rows. -/
structure LawSystem (ε : ℝ) where
  μ : (k : ℕ) → ProbabilityMeasure (Profile k)
  total : ∀ k, ∀ᵐ p ∂(μ k : Measure (Profile k)), ∑ q, (p q : ℝ) = 1
  uniform : ∀ k, ∀ᵐ p ∂(μ k : Measure (Profile k)), ∀ a i,
    mass p (fun q => decide (q a = i)) = 1/6
  project : ∀ k, (μ (k+1) : Measure (Profile (k+1))).map parent = (μ k : Measure (Profile k))
  permute : ∀ k σ, (μ k : Measure (Profile k)).map (rename σ) = μ k
  calibrated : ∀ k q l,
    (((μ (k+1) : Measure (Profile (k+1))).withDensity
      (fun x => ENNReal.ofReal (x (Fin.snoc q l) : ℝ))).map parent) =
        (μ k : Measure (Profile k)).withDensity (fun p => ENNReal.ofReal ((p q : ℝ)/6))
  mixing : ∀ k (r : Fin k) (H : Finset (Fin 6)), H.card = 3 →
    (μ k : Measure (Profile k)).withDensity (fun _ => ENNReal.ofReal ε) ≤
      (((μ (k+1) : Measure (Profile (k+1))).withDensity
        (fun x => ENNReal.ofReal (mixed x H r.castSucc (Fin.last k)))).map parent)
  rectangles : ∀ k (q r : Word k),
    (∫ p, (p q : ℝ)*(p r : ℝ) ∂(μ k : Measure (Profile k))) =
      ∫ p, ∏ i, (p ![q i,r i] : ℝ) ∂(μ 2 : Measure (Profile 2))
  compatible : ∀ᵐ p ∂(μ 3 : Measure (Profile 3)),
    Erdos811LinkTypes.compatible (linkGraph p 0 1) (linkGraph p 1 2) (linkGraph p 2 0)
  firstMoment : ∀ i j, (∫ p, (p ![i,j] : ℝ) ∂(μ 2 : Measure (Profile 2))) = 1/36
  lowTrace : (μ 2 : Measure (Profile 2)) {p | (∑ i, (p ![i,i] : ℝ)) < 1/6} ≠ 0

def farFromCuts {n : ℕ} (δ : ℝ) (c : Sym2 (Fin n) → Fin 6) : Prop :=
  ∀ H : Finset (Fin 6), H.card = 3 → ∀ s : Fin n → Bool, ∀ e : Bool,
    δ ≤ Erdos811Moments.avg (fun x => Erdos811Moments.avg
      (fun y => bit (palette H (c s(x,y)) != (s x ^^ s y ^^ e))))

/-- A sequence of counterexamples uniformly far from cuts produces all
    of the inputs used in the finite support-elimination argument. -/
theorem of_counterexamples {orders : ℕ → ℕ} (pos : ∀ t, 0 < orders t)
    (c : (t : ℕ) → Sym2 (Fin (orders t)) → Fin 6)
    (grow : Tendsto orders atTop atTop) (modulus : ∀ t, orders t % 6 = 1)
    (hc : ∀ t, Balanced (c t)) (free : ∀ t f, ¬ RainbowC6 (c t) f)
    {δ : ℝ} (hδ : 0 ≤ δ) (far : ∀ᶠ t in atTop, farFromCuts δ (c t)) :
    Nonempty (LawSystem (δ/3)) := by
  obtain ⟨μ, φ, hφ, converge⟩ := common_subsequence orders pos (fun t x y => c t s(x,y))
  let o (t : ℕ) := orders (φ t)
  let color (t : ℕ) : Sym2 (Fin (o t)) → Fin 6 := c (φ t)
  have p₀ : ∀ t, 0 < o t := fun t => pos (φ t)
  have g₀ : Tendsto o atTop atTop := grow.comp hφ.tendsto_atTop
  have m₀ : ∀ t, o t % 6 = 1 := fun t => modulus (φ t)
  have bal : ∀ t, Balanced (color t) := fun t => hc (φ t)
  have no : ∀ t f, ¬ RainbowC6 (color t) f := fun t => free (φ t)
  have f₀ : ∀ᶠ t in atTop, farFromCuts δ (color t) := hφ.tendsto_atTop.eventually far
  have conv (k : ℕ) : Tendsto (fun t => law k (p₀ t) (fun x z => color t s(x,z)))
      atTop (𝓝 (μ k)) := converge k
  refine ⟨⟨μ, ?_, ?_, parent_law p₀ color conv, ?_,
    (fun _ q l => calibrated_measures p₀ color conv g₀ m₀ bal q l), ?_,
    (fun _ q r => transpose_moments p₀ color conv q r),
    ?_,first_moment p₀ color conv g₀ m₀ bal,
    low_trace_has_positive_mass p₀ color conv g₀ m₀ bal no⟩⟩
  · intro k
    exact total_limit p₀ (fun t x y => color t s(x,y)) (conv k)
  · intro k
    exact ae_all_iff.2 (fun a => ae_all_iff.2 (fun i =>
      balanced_limit p₀ color (conv k) g₀ m₀ bal a i))
  · intro k σ
    exact invariant_limit p₀ (fun t x y => color t s(x,y)) (conv k) σ
  · intro k r H hH
    apply lower_extension p₀ (fun t x y => color t s(x,y)) (conv (k+1)) (conv k)
      (continuous_mixed H r.castSucc (Fin.last k)) (fun p => mixed_nonneg p H _ _)
      (div_nonneg hδ (by norm_num))
    filter_upwards [f₀] with t ht a
    exact mixed_lower_finite (p₀ t) (fun x y => color t s(x,y))
      (fun x y => by rw [Sym2.eq_swap]) a H r (ht H hH)
  · exact typical_compatible _ (fun _ hg => no_rainbow_product p₀ color (conv 3) g₀ no hg)

end Erdos811LawSystem

end


-- Erdos811LawStatementBridge
section


open Finset Erdos811Profile Erdos811LinkSampling Erdos811LinkTypes
open Erdos811Marginals Erdos811PaletteGraph

namespace Erdos811LawStatementBridge

theorem linkGraph_as_filter {k : ℕ} (p : Profile k) (a b : Fin k) :
    linkGraph p a b = univ.filter (fun (i,j) => i < j ∧
      (0 < mass p (fun q => decide (q a = i ∧ q b = j)) ∨
        0 < mass p (fun q => decide (q a = j ∧ q b = i)))) := by
  ext e
  rcases e with ⟨i,j⟩
  simp [linkGraph,simpleEdges,transition,Finset.mem_filter]

end Erdos811LawStatementBridge

end


-- Erdos811AnalyticSeparation
section


open Filter Erdos811LawSystem Erdos811LinkTypes Erdos811LawStatementBridge

namespace Erdos811AnalyticSeparation

theorem full_laws : OMA.R_erdos_811_R1_H2_R1.H2 := by
  classical
  intro δ hδ counterexamples
  choose orders growth modulus color balanced free far using counterexamples
  have grows : Tendsto orders atTop atTop := tendsto_atTop.2 (fun n =>
    (eventually_ge_atTop n).mono (fun t ht => ht.trans (growth t)))
  have positive (t : ℕ) : 0 < orders t := by
    have h := modulus t
    omega
  have staysFar : ∀ᶠ t in atTop, farFromCuts δ (color t) := by
    apply Eventually.of_forall
    intro t H hH side flip
    convert far t H hH side flip using 1 <;>
      simp [Erdos811Moments.avg,Erdos811Mixed.palette,Erdos811ParityApprox.bit,Fintype.card_fin]
  obtain ⟨L⟩ := of_counterexamples positive color grows modulus balanced free hδ.le staysFar
  refine ⟨δ/3,L.μ,div_pos hδ (by norm_num),L.total,L.uniform,L.project,L.permute,
    L.calibrated,L.mixing,L.rectangles,?_,L.firstMoment,L.lowTrace⟩
  simpa only [compatible,conflict,colors,linkGraph_as_filter,Erdos811Marginals.mass] using L.compatible

end Erdos811AnalyticSeparation

end

theorem OMA.solution : OMA.R_erdos_811_R1_H2_R1.H2 :=
  Erdos811AnalyticSeparation.full_laws

