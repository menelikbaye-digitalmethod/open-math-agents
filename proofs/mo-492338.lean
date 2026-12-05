import OMAStatements.S_mo_492338

open OMA.S_mo_492338

open Finset
open scoped Classical

private lemma fewer_edges {n m : ℕ} {E : Finset (Edge n)} (hE : E.card < m)
    (hm : 2 ≤ m) {ε : ℝ} (he : ε ≤ 1) : everywhereBad E m ε := by
  classical
  intro k hk _ X Y hX hY _
  have small := (card_image_le (s := E) (f := Prod.fst)).trans_lt (hE.trans_le hk)
  obtain ⟨x,hx,hfree⟩ : ∃ x ∈ X, x ∉ E.image Prod.fst := by
    by_contra! h
    have := card_le_card h
    omega
  have ypos : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := ypos
  let A : Finset (Fin n) := {x}
  let B := Y.erase y
  have empty : E ∩ (A ×ˢ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzE,hzR⟩ := mem_inter.mp hz
    have eq : z.1 = x := mem_singleton.mp (mem_product.mp hzR).1
    exact hfree (eq ▸ mem_image_of_mem Prod.fst hzE)
  have zero : density E A B = 0 := by simp [density,empty]
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hm.trans hk
  have kp : (0:ℝ) < k := by linarith
  have bsize : (B.card : ℝ) = k - 1 := by
    have bc := card_erase_add_one hy
    change ((Y.erase y).card : ℝ) = _
    rw [hY] at bc
    have cast : ((Y.erase y).card : ℝ) + 1 = k := by exact_mod_cast bc
    linarith
  intro h
  have pair := h (1/(k:ℝ)) (by positivity) ((div_lt_one kp).2 (by linarith))
    A (singleton_subset_iff.mpr hx) B (erase_subset _ _)
    (by simp [A,hX,kp.ne']) (by rw [bsize,hY]; field_simp)
  rw [zero] at pair
  have pos : 0 ≤ density E X Y := by dsimp [density]; positivity
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr he) pos)) pair.1

private lemma sample_card (n q : ℕ) : Fintype.card (Sample n q) = q^(n*n) := by
  simp [Sample,Edge]

private lemma hit_count (n q : ℕ) (hq : 0 < q) (e : Edge n) :
    (univ.filter (fun f : Sample n q => (f e).val = 0)).card = q^(n*n-1) := by
  classical
  let z : Fin q := ⟨0,hq⟩
  have eq : univ.filter (fun f : Sample n q => (f e).val = 0) =
      (Fintype.piFinset (fun _ : Edge n => (univ : Finset (Fin q)))).filter (fun f => f e = z) := by
    ext f
    simp [Fin.ext_iff,z]
  rw [eq,Fintype.card_filter_piFinset_const]
  simp [Edge]

private lemma total_edges (n q : ℕ) (hq : 0 < q) :
    (∑ f : Sample n q, (graph f).card) = (n*n)*q^(n*n-1) := calc
  _ = ∑ f : Sample n q, ∑ e : Edge n, if (f e).val = 0 then 1 else 0 := by simp [graph]
  _ = ∑ e : Edge n, ∑ f : Sample n q, if (f e).val = 0 then 1 else 0 := sum_comm
  _ = _ := by simp only [sum_boole,hit_count n q hq,sum_const,card_univ,nsmul_eq_mul]; simp [Edge]

private lemma empty_count (n q : ℕ) (hq : 0 < q) :
    (univ.filter (fun f : Sample n q => graph f = ∅)).card = (q-1)^(n*n) := by
  classical
  let z : Fin q := ⟨0,hq⟩
  have eq : univ.filter (fun f : Sample n q => graph f = ∅) =
      Fintype.piFinset (fun _ : Edge n => (univ : Finset (Fin q)).erase z) := by
    ext f
    simp [graph,filter_eq_empty_iff,Fintype.mem_piFinset,Fin.ext_iff,z]
  rw [eq,Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem, Edge]

private lemma bad_upper (n q m : ℕ) (hn : 0<n) (hq : 0<q) :
    q*m*(univ.filter (fun f : Sample n q => m ≤ (graph f).card)).card ≤
      (n*n)*q^(n*n) := by
  classical
  let B := univ.filter (fun f : Sample n q => m ≤ (graph f).card)
  have bd : m*B.card ≤ (n*n)*q^(n*n-1) := calc
    _ = ∑ _f ∈ B, m := by simp [mul_comm]
    _ ≤ ∑ f ∈ B, (graph f).card := sum_le_sum (fun f hf => (mem_filter.mp hf).2)
    _ ≤ ∑ f : Sample n q, (graph f).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := total_edges n q hq
  have cancel : n*n-1+1 = n*n := by have := Nat.mul_pos hn hn; omega
  have eq : q^(n*n-1)*q = q^(n*n) := by rw [←pow_succ,cancel]
  change q*m*B.card ≤ (n*n)*q^(n*n)
  calc
    _ = (m*B.card)*q := by ring
    _ ≤ ((n*n)*q^(n*n-1))*q := Nat.mul_le_mul_right q bd
    _ = _ := by rw [mul_assoc,eq]

private lemma bounds (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (he : ε ≤ 1) :
    1 - 1/(t:ℝ) - 1/(t:ℝ)^2 ≤ failureProbability t ε := by
  classical
  let n := t^4
  let q := t^6
  let m := t^3
  let N := n*n
  let T := q^N
  let U : Finset (Sample n q) := univ
  let H := U.filter (fun f => graph f = ∅)
  let B := U.filter (fun f => m ≤ (graph f).card)
  let G := U.filter (fun f => (graph f).Nonempty ∧ everywhereBad (graph f) m ε)
  have htN : 0 < t := by omega
  have htR : 0 < (t:ℝ) := by exact_mod_cast htN
  have hn : 0<n := Nat.pow_pos htN
  have hq : 1<q := one_lt_pow₀ (by omega) (by decide)
  have hm : 2 ≤ m := by dsimp [m]; nlinarith [Nat.pow_le_pow_left ht 3]
  have hQ : (1:ℝ) < q := by exact_mod_cast hq
  have tpos : (0:ℝ)<T := by dsimp [T]; positivity
  have uc : U.card = T := by simp [U,T,N]
  have cover : U ⊆ G ∪ (H ∪ B) := by
    intro f hf
    by_cases h : graph f = ∅
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hf,h⟩))
    by_cases b : m ≤ (graph f).card
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hf,b⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hf, nonempty_iff_ne_empty.mpr h,
      fewer_edges (lt_of_not_ge b) hm he⟩)
  have coverN : T ≤ G.card + (H.card+B.card) := by
    rw [← uc]
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have countB : t * B.card ≤ T := by
    have bd := bad_upper n q m hn hq.le
    have fac : N*t = q*m := by dsimp [N,n,q,m]; ring
    change q*m*B.card ≤ N*T at bd
    rw [← fac,mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.mul_pos hn hn)
  have bp : (B.card:ℝ)/T ≤ 1/(t:ℝ) := by
    apply (div_le_div_iff₀ tpos htR).mpr
    simpa [mul_comm] using (show (t:ℝ)*B.card ≤ T by exact_mod_cast countB)
  have emp : H.card = (q-1)^N := empty_count n q hq.le
  have hp : (H.card:ℝ)/T ≤ 1/(t:ℝ)^2 := by
    have qm : 0 < (q:ℝ)-1 := sub_pos.mpr hQ
    have NQ : (N:ℝ) = (t:ℝ)^2*q := by dsimp [N,n,q]; push_cast; ring
    have diff : (q:ℝ)/((q:ℝ)-1) = 1 + ((q:ℝ)-1)⁻¹ := by field_simp; ring
    have bern := one_add_mul_le_pow (a := ((q:ℝ)-1)⁻¹) (by have := inv_pos.mpr qm; linarith : -2 ≤ ((q:ℝ)-1)⁻¹) N
    have small : (t:ℝ)^2 ≤ (N:ℝ)/((q:ℝ)-1) := by
      apply (le_div_iff₀ qm).mpr
      rw [NQ]
      nlinarith [sq_nonneg (t:ℝ)]
    have base : (t:ℝ)^2 ≤ ((q:ℝ)/((q:ℝ)-1))^N := by
      rw [diff]
      exact (by simpa [div_eq_mul_inv] using small : (t:ℝ)^2 ≤ N*((q:ℝ)-1)⁻¹) |>.trans (by linarith)
    rw [div_pow] at base
    have cross := (le_div_iff₀ (pow_pos qm N)).mp base
    apply (div_le_div_iff₀ tpos (sq_pos_of_pos htR)).mpr
    rw [emp]
    simp only [T,Nat.cast_pow,Nat.cast_sub (show 1≤q by omega),Nat.cast_one,one_mul]
    nlinarith only [cross]
  have represented : failureProbability t ε = (G.card : ℝ)/T := by
    unfold failureProbability probability
    rw [sample_card]
    congr 2
    apply congrArg Finset.card
    ext f
    simp [G,U,n,q,m]
  rw [represented]
  have ratio : 1 ≤ (G.card:ℝ)/T + ((H.card:ℝ)/T + (B.card:ℝ)/T) := by
    rw [← add_div,← add_div,le_div_iff₀ tpos,one_mul]
    exact_mod_cast coverN
  linarith

private lemma probability_le {n q : ℕ} (P : Sample n q → Prop) : probability P ≤ 1 := by
  unfold probability
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_filter_le univ P

private theorem negative_answer : negativeResult := by
  refine ⟨fun t ht ε _ he => bounds t ht ε he, ?_⟩
  intro ε hε
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lower : Filter.Tendsto (fun t : ℕ => 1-1/(t:ℝ)-1/(t:ℝ)^2) Filter.atTop (nhds 1) := by
    simpa [one_div, inv_pow] using (tendsto_const_nhds (x := (1:ℝ))).sub inv |>.sub (inv.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop (2:ℕ),hε] with t ht he using bounds t ht (ε t) he.2
  · exact Filter.Eventually.of_forall fun t => probability_le _


/-! Extraction of a uniformly regular pair from a bipartite graph with small cut discrepancy. -/
namespace SparseRegularity

open Finset

abbrev Vert (n : ℕ) := Fin n
abbrev MatrixOn (n : ℕ) := Vert n → Vert n → ℝ

def cut {n : ℕ} (a : MatrixOn n) (X Y : Finset (Vert n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, a i j

private lemma trim_card {V : Type*} [Fintype V] (f : V → ℝ) (u : ℝ) (hu : 0 < u)
    (control : ∀ S : Finset V, |∑ i ∈ S, f i| ≤ u^2) :
    (Fintype.card V : ℝ) - (univ.filter (fun i => |f i| ≤ 2*u)).card ≤ u := by
  classical
  have oneSign (g : V → ℝ) (h : ∀ S : Finset V, (∑ i ∈ S, g i) ≤ u^2) :
      ((univ.filter (fun i => 2*u < g i)).card : ℝ) * (2*u) ≤ u^2 := by
    let P := univ.filter (fun i => 2*u < g i)
    calc
      _ = ∑ _i ∈ P, 2*u := by simp [P,nsmul_eq_mul]
      _ ≤ ∑ i ∈ P, g i := sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ _ := h P
  let G := univ.filter (fun i => |f i| ≤ 2*u)
  let P := univ.filter (fun i => 2*u < f i)
  let N := univ.filter (fun i => 2*u < -f i)
  have hi := oneSign f (fun S => (le_abs_self _).trans (control S))
  have lo := oneSign (fun i => -f i) (fun S => by
    rw [sum_neg_distrib]; exact (neg_le_abs _).trans (control S))
  change (P.card : ℝ) * (2*u) ≤ _ at hi
  change (N.card : ℝ) * (2*u) ≤ _ at lo
  have sub : (univ \ G) ⊆ P ∪ N := by
    intro i h
    have hg : ¬ |f i| ≤ 2*u := by simpa [G] using (mem_sdiff.mp h).2
    simp only [P, N, mem_union, mem_filter, mem_univ, true_and]
    rw [abs_le] at hg
    by_cases h : 2*u < f i
    · exact Or.inl h
    · exact Or.inr (by by_contra! h' ; exact hg ⟨by linarith, by linarith⟩)
  have both := (card_le_card sub).trans (card_union_le P N)
  have comp : ((univ \ G).card : ℝ) = Fintype.card V - G.card := by
    simp [card_sdiff_of_subset (subset_univ G), Nat.cast_sub G.card_le_univ]
  have rel : ((univ \ G).card : ℝ) ≤ P.card + N.card := by exact_mod_cast both
  rw [comp] at rel
  change (Fintype.card V : ℝ) - G.card ≤ u
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr (h.trans_le rel)) hu]

private lemma trans_cut {n : ℕ} (a : MatrixOn n) (A B : Finset (Vert n)) :
    cut (fun i j => a j i) B A = cut a A B := Finset.sum_comm

/-- Deleting columns changes the centered degree by at most their number. -/
private lemma row_bound {n : ℕ} (f : Vert n → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (B : Finset (Vert n)) (u : ℝ) (h : |∑ i, f i| ≤ 2*u)
    (hb : (n : ℝ) - B.card ≤ 2*u) : |∑ i ∈ B, f i| ≤ 4*u := by
  classical
  let D := univ \ B
  have dcard : (D.card : ℝ) = n - B.card := by
    have le : B.card ≤ n := by simpa [Vert] using B.card_le_univ
    simp [D, card_sdiff_of_subset (subset_univ B), Nat.cast_sub le]
  have leftover : |∑ i ∈ D, f i| ≤ 2*u := calc
    _ ≤ ∑ i ∈ D, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ D, (1:ℝ) := sum_le_sum (fun i _ => hf i)
    _ = (D.card:ℝ) := by simp
    _ ≤ _ := dcard ▸ hb
  have split : (∑ i ∈ B, f i) = (∑ i, f i) - ∑ i ∈ D, f i := by
    have := sum_sdiff (f := f) (subset_univ B)
    dsimp [D]
    linarith
  rw [split]
  exact (abs_sub _ _).trans (by linarith)

private lemma short_side {n : ℕ} (a : MatrixOn n) (z : ℝ) (hz : 0 ≤ z)
    (bounded : ∀ i j, |a i j| ≤ 1)
    (cuts : ∀ A B, |cut a A B| ≤ (z*n)^2)
    (X A B : Finset (Vert n)) (sub : A ⊆ X)
    (good : ∀ i ∈ X, |∑ j, a i j| ≤ 2*(z*n))
    (wide : (n:ℝ) ≤ 4*B.card)
    (complement : (n:ℝ) - B.card ≤ z*n + A.card) :
    |cut a A B| ≤ 16*z*A.card*B.card := by
  have u0 : 0 ≤ z*(n:ℝ) := by positivity
  have b : z*(n:ℝ) ≤ 4*z*B.card := by nlinarith [mul_nonneg hz (sub_nonneg.mpr wide)]
  by_cases big : z*(n:ℝ) ≤ A.card
  · have l := mul_le_mul_of_nonneg_right big u0
    have r := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg A.card)
    have nonneg : 0 ≤ z*A.card*B.card := by positivity
    nlinarith [cuts A B]
  · have rest : (n:ℝ) - B.card ≤ 2*(z*n) := by linarith
    have each (i) (hi : i ∈ A) := row_bound (a i) (bounded i) B (z*n) (good i (sub hi)) rest
    calc
      _ ≤ ∑ i ∈ A, |∑ j ∈ B, a i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, 4*(z*n) := sum_le_sum each
      _ = (A.card : ℝ)*(4*(z*n)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg A.card)]

/-- A single balanced pair controls every complementary rectangle, including thin ones. -/
theorem trimmedPair {n : ℕ} (hn : 0 < n) (a : MatrixOn n) (z : ℝ)
    (hz : 0 < z) (hz' : z ≤ 1/2) (bounded : ∀ i j, |a i j| ≤ 1)
    (cuts : ∀ A B, |cut a A B| ≤ (z*n)^2) :
    ∃ X Y : Finset (Vert n), X.card = Y.card ∧ (n:ℝ)-z*n ≤ X.card ∧
      ∀ A ⊆ X, ∀ B ⊆ Y, A.card+B.card=X.card → |cut a A B| ≤ 16*z*A.card*B.card := by
  classical
  let r (i : Vert n) := ∑ j, a i j
  let c (j : Vert n) := ∑ i, a i j
  let R := univ.filter (fun i => |r i| ≤ 2*(z*n))
  let C := univ.filter (fun i => |c i| ≤ 2*(z*n))
  let k := min R.card C.card
  have u : 0 < z*(n:ℝ) := by positivity
  have rsize : (n:ℝ) - R.card ≤ z*n := by
    simpa [R,r,Vert,cut] using trim_card r (z*n) u (fun S => cuts S univ)
  have csize : (n:ℝ) - C.card ≤ z*n := by
    apply (show ((Fintype.card (Vert n):ℝ)-C.card ≤ z*n) → _ by simp [Vert])
    apply trim_card c (z*n) u
    intro S
    calc
      _ = |cut (fun j i => a i j) S univ| := rfl
      _ = |cut a univ S| := by rw [trans_cut]
      _ ≤ _ := cuts univ S
  obtain ⟨X,hXR,hX⟩ := exists_subset_card_eq (min_le_left R.card C.card)
  obtain ⟨Y,hYC,hY⟩ := exists_subset_card_eq (min_le_right R.card C.card)
  have size : (n:ℝ) - z*n ≤ (k:ℝ) := by
    dsimp [k]; push_cast; exact le_min (by linarith) (by linarith)
  have half : (n:ℝ) ≤ 2*(k:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg n)]
  refine ⟨X,Y,hX.trans hY.symm,hX ▸ size,?_⟩
  intro A hA B hB s
  have sizes : (A.card:ℝ)+B.card = (k:ℝ) := by exact_mod_cast s.trans hX
  rcases le_total A.card B.card with ab | ba
  · have ord : (A.card:ℝ) ≤ B.card := by exact_mod_cast ab
    apply short_side a z hz.le bounded cuts X A B hA (fun i hi => (mem_filter.mp (hXR hi)).2)
      (by linarith) (by linarith)
  · have ord : (B.card:ℝ) ≤ A.card := by exact_mod_cast ba
    have transBounds (i j) := bounded j i
    have transCuts (U V) : |cut (fun i j => a j i) U V| ≤ (z*n)^2 := by rw [trans_cut]; apply cuts
    have h := short_side (fun i j => a j i) z hz.le transBounds transCuts Y B A hB
      (fun j hj => (mem_filter.mp (hYC hj)).2) (by linarith) (by linarith)
    rw [trans_cut] at h
    convert h using 1
    ring

end SparseRegularity

/-! Simultaneous cut deviation in an independent random bipartite graph. -/
namespace SparseRegularity

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem countTail [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (ind : iIndepSet A μ) (T : Finset ι) (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i ∈ T, ((A i).indicator (fun _ => (1 : ℝ)) ω - μ.real (A i))|} ≤
      2 * Real.exp (-(a ^ 2) / ((T.card : ℝ) / 2)) := by
  classical
  let X (i : ι) : Ω → ℝ := (A i).indicator (fun _ => 1)
  let C (i : ι) : Ω → ℝ := fun ω => X i ω - μ.real (A i)
  have mx (i : ι) : Measurable (X i) := measurable_const.indicator (hA i)
  have intX (i : ι) : ∫ ω, X i ω ∂μ = μ.real (A i) := by simp [X, integral_indicator (hA i)]
  have IX : iIndepFun X μ := ind.iIndepFun_indicator
  have IC : iIndepFun C μ := IX.comp (fun i x => x - μ.real (A i)) (fun _ => measurable_id.sub_const _)
  have sg (i : ι) : HasSubgaussianMGF (C i) ((1/2 : ℝ≥0)^2) μ := by
    have bound : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun ω => by
      by_cases hw : ω ∈ A i <;> simp [X, hw]
    simpa [C, intX] using hasSubgaussianMGF_of_mem_Icc (mx i).aemeasurable bound
  have whole := HasSubgaussianMGF.sum_of_iIndepFun IC (s := T) (fun i _ => sg i)
  let S : Ω → ℝ := fun ω => ∑ i ∈ T, C i ω
  have sumV : (2 * ((∑ _i ∈ T, (1/2 : ℝ≥0)^2 : ℝ≥0) : ℝ)) = (T.card : ℝ) / 2 := by
    simp
    ring
  have up : μ.real {ω | a ≤ S ω} ≤ Real.exp (-(a ^ 2) / ((T.card : ℝ) / 2)) := by
    simpa only [sumV, S] using whole.measure_ge_le ha
  have down : μ.real {ω | a ≤ -S ω} ≤ Real.exp (-(a ^ 2) / ((T.card : ℝ) / 2)) := by
    simpa only [sumV, S, Pi.neg_apply] using whole.neg.measure_ge_le ha
  change μ.real {ω | a ≤ |S ω|} ≤ _
  have both : {ω | a ≤ |S ω|} = {ω | a ≤ -S ω} ∪ {ω | a ≤ S ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    tauto
  rw [both]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- A union bound over all pairs of vertex subsets for Bernoulli edges. -/
theorem allCutsTail {n : ℕ} (hn : 0 < n) [IsProbabilityMeasure μ]
    (E : Fin n × Fin n → Set Ω) (hE : ∀ e, MeasurableSet (E e))
    (ind : iIndepSet E μ) (p : ℝ) (hp : ∀ e, μ.real (E e) = p) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ X Y : Finset (Fin n),
      a ≤ |∑ i ∈ X, ∑ j ∈ Y, ((E (i,j)).indicator (fun _ => (1:ℝ)) ω - p)|} ≤
      2 * (4:ℝ)^n * Real.exp (-(a^2) / ((n:ℝ)^2/2)) := by
  classical
  let R := Finset (Fin n) × Finset (Fin n)
  let A (q : R) : Set Ω := {ω | a ≤ |∑ e ∈ q.1 ×ˢ q.2,
    ((E e).indicator (fun _ => (1:ℝ)) ω - p)|}
  have eq : {ω | ∃ X Y : Finset (Fin n), a ≤ |∑ i ∈ X, ∑ j ∈ Y,
      ((E (i,j)).indicator (fun _ => (1:ℝ)) ω - p)|} = ⋃ q : R, A q := by
    ext ω
    simp [R,A,Finset.sum_product,mul_assoc]
  have each (q : R) : μ.real (A q) ≤ 2 * Real.exp (-(a^2)/((n:ℝ)^2/2)) := by
    let T := q.1 ×ˢ q.2
    have bd := countTail E hE ind T a ha.le
    simp only [hp] at bd
    change μ.real (A q) ≤ _ at bd
    by_cases empty : T = ∅
    · have eq : A q = ∅ := by
        ext ω
        change (a ≤ |∑ e ∈ T, ((E e).indicator (fun _ => (1:ℝ)) ω - p)|) ↔ False
        simp [empty, not_le.mpr ha]
      rw [eq,measureReal_empty]
      positivity
    · have t : 0 < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      have tc : (T.card : ℝ) ≤ (n:ℝ)^2 := by
        have h := T.card_le_univ
        simpa [sq] using (show (T.card:ℝ) ≤ Fintype.card (Fin n × Fin n) by exact_mod_cast h)
      have nh : 0 < (n:ℝ)^2/2 := by positivity
      refine bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      apply (div_le_div_iff₀ (by linarith : 0 < (T.card:ℝ)/2) nh).mpr
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr tc)]
  have card : (Fintype.card R : ℝ) = (4:ℝ)^n := by
    simp [R, ← mul_pow]
  rw [eq]
  apply (measureReal_iUnion_fintype_le A).trans
  calc
    _ ≤ ∑ _q : R, 2 * Real.exp (-(a^2)/((n:ℝ)^2/2)) := Finset.sum_le_sum (fun q _ => each q)
    _ = _ := by simp [nsmul_eq_mul,card]; ring

end SparseRegularity

/-! Upper bound for the strong failure event, with the original relative density cutoff. -/
namespace SparseRegularity

open Finset MeasureTheory ProbabilityTheory OMA.S_mo_492338
open scoped Classical

private noncomputable def centered {n : ℕ} (G : Finset (Edge n)) (p : ℝ) : MatrixOn n :=
  fun i j => (if (i,j) ∈ G then 1 else 0) - p

private lemma centered_count {n : ℕ} (G : Finset (Edge n)) (p : ℝ) (X Y : Finset (Fin n)) :
    cut (centered G p) X Y = ((G ∩ (X ×ˢ Y)).card:ℝ) - X.card*Y.card*p := by
  classical
  have count : (∑ e ∈ X ×ˢ Y, if e ∈ G then (1:ℝ) else 0) = ((G ∩ (X ×ˢ Y)).card:ℝ) := by
    simp [inter_comm]
  rw [sum_product] at count
  simpa [cut, centered, sum_sub_distrib, mul_assoc] using
    congrArg (fun w : ℝ => w - X.card*Y.card*p) count

private lemma density_error {n : ℕ} (G : Finset (Edge n)) (p c : ℝ) (X Y : Finset (Fin n))
    (hx : 0 < X.card) (hy : 0 < Y.card)
    (bd : |cut (centered G p) X Y| ≤ c*(X.card*Y.card)) :
    |density G X Y - p| ≤ c := by
  have den : (0:ℝ) < X.card*Y.card := by positivity
  have eq : density G X Y - p = cut (centered G p) X Y / (X.card*Y.card) := by
    rw [centered_count,density]
    field_simp
  rw [eq,abs_div,abs_of_pos den]
  exact (div_le_iff₀ den).mpr bd

private lemma half_error {n : ℕ} (G : Finset (Edge n)) (p z : ℝ) (hz : 0 < z)
    (hz4 : 4*z ≤ 1) (cuts : ∀ X Y, |cut (centered G p) X Y| ≤ (z*n)^2)
    (hn : 0 < n) (X Y : Finset (Fin n)) (hx : (n:ℝ) ≤ 2*X.card)
    (hy : (n:ℝ) ≤ 2*Y.card) : |density G X Y - p| ≤ z := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have xx : 0 < (X.card:ℝ) := by linarith
  have yy : 0 < (Y.card:ℝ) := by linarith
  apply density_error G p z X Y (by exact_mod_cast xx) (by exact_mod_cast yy)
  refine (cuts X Y).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hx hz.le
  have h2 := mul_le_mul_of_nonneg_left hy hz.le
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hz4 (show 0 ≤ z*(X.card*Y.card) by positivity)
  nlinarith only [h3,h4]

theorem survives {n m : ℕ} (hn : 0 < n) (hm : 4*m ≤ n) (G : Finset (Edge n))
    (ε p : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (cuts : ∀ X Y, |cut (centered G p) X Y| ≤ ((ε*p/100)*n)^2) :
    ¬ everywhereBad G m ε := by
  classical
  let z := ε*p/100
  have hz : 0 < z := by dsimp [z]; positivity
  have zp : 100*z ≤ p := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_right he1 hp.le]
  have z4 : 4*z ≤ 1 := by linarith
  have hpz : ε*p = 100*z := by dsimp [z]; ring
  have bound (i j) : |centered G p i j| ≤ 1 := by
    unfold centered
    split <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨X,Y,eq,sz,good⟩ := trimmedPair hn (centered G p) z hz (by linarith) bound cuts
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have x : (n:ℝ) ≤ 2*X.card := by
    nlinarith [mul_le_mul_of_nonneg_right (show z ≤ 1/2 by linarith) nr.le]
  have pair := half_error G p z hz z4 cuts hn X Y x (eq ▸ x)
  have full : |density G univ univ - p| ≤ z := half_error G p z hz z4 cuts hn univ univ
    (by simp; linarith) (by simp; linarith)
  have pd := abs_le.mp pair
  have fd := abs_le.mp full
  have mr : 4*(m:ℝ) ≤ n := by exact_mod_cast hm
  have mk : m ≤ X.card := by exact_mod_cast (show (m:ℝ) ≤ X.card by linarith)
  have kn : X.card ≤ n := by simpa using X.card_le_univ
  have mfrac : (m:ℝ)/n ≤ 1/4 := (div_le_iff₀ nr).mpr (by linarith)
  have d0 : 0 ≤ density G univ univ := by linarith
  have threshold : density G univ univ*((m:ℝ)/n) ≤ density G X Y := by
    linarith [mul_le_mul_of_nonneg_left mfrac d0]
  have regularXY : regular G ε X Y := by
    intro α hα hα1 A hA B hB a b
    rw [← eq] at b
    have xpos : 0 < (X.card:ℝ) := by linarith
    have a0 : 0 < (A.card:ℝ) := a ▸ mul_pos hα xpos
    have b0 : 0 < (B.card:ℝ) := b ▸ mul_pos (sub_pos.mpr hα1) xpos
    have total : A.card+B.card=X.card := by exact_mod_cast (show (A.card:ℝ)+B.card=X.card by linarith)
    have small := good A hA B hB total
    have near := abs_le.mp (density_error G p (16*z) A B (by exact_mod_cast a0)
      (by exact_mod_cast b0) (by convert small using 1; ring))
    have rz := mul_le_mul_of_nonneg_right he1 hz.le
    have lower := mul_le_mul_of_nonneg_left pd.1 he.le
    constructor <;> nlinarith
  exact fun bad => bad X.card mk kn X Y rfl eq.symm threshold regularXY

/-- The probability for the exact everywhere-bad event from the question. -/
theorem probability_le_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : 0 < n) (hm : 4*m ≤ n)
    (E : Edge n → Set Ω) (hE : ∀ e, MeasurableSet (E e)) (ind : iIndepSet E μ)
    (ε p : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (law : ∀ e, μ.real (E e) = p) :
    μ.real {ω | everywhereBad (sampleGraph E ω) m ε} ≤ tailBound n ε p := by
  classical
  let z := ε*p/100
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have hz : 0 < z := by dsimp [z]; positivity
  have c := allCutsTail (μ := μ) hn E hE ind p law ((z*n)^2) (by positivity)
  have incl : {ω | everywhereBad (sampleGraph E ω) m ε} ⊆
      {ω | ∃ X Y : Finset (Fin n), (z*n)^2 ≤ |∑ i ∈ X, ∑ j ∈ Y,
      ((E (i,j)).indicator (fun _ => (1:ℝ)) ω - p)|} := by
    intro ω bad
    by_contra! h
    apply survives hn hm (sampleGraph E ω) ε p he he1 hp hp1 _ bad
    intro X Y
    have h' : |∑ i ∈ X, ∑ j ∈ Y, ((E (i,j)).indicator (fun _ => (1:ℝ)) ω-p)| < (z*n)^2 := by
      exact lt_of_not_ge (fun hh => h ⟨X,Y,hh⟩)
    simpa [cut,centered,sampleGraph,Set.indicator_apply] using h'.le
  apply (measureReal_mono incl).trans (c.trans_eq ?_)
  rw [tailBound]
  congr 2
  dsimp [z]
  field_simp

end SparseRegularity

/-! The two densities explicitly suggested in the question give the proposed tail estimate. -/
namespace SparseRegularity

open Filter

private lemma finiteRate {n : ℕ} (hn : 1 ≤ n) {ε p : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (large : 10 ≤ (ε*p/100)^4*(n:ℝ)) :
    tailBound n ε p ≤ Real.exp (-(ε^2)*(n:ℝ)) / (n:ℝ)^2 := by
  let x : ℝ := n
  let z := ε*p/100
  have x1 : (1:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have xpos : 0 < x := by linarith
  have e2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have ex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have sq : x^2 ≤ Real.exp (2*x) := by
    simpa using (pow_le_pow_left₀ xpos.le ex 2).trans_eq (Real.exp_nat_mul x 2).symm
  have four : (4:ℝ)^n ≤ Real.exp (x*4) := by
    rw [show x*4=(n:ℝ)*4 by rfl,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) n
  have e1 : ε^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (show 0≤1+ε by linarith)]
  change 10 ≤ z^4*x at large
  change 2*(4:ℝ)^n*Real.exp (-2*z^4*x^2) ≤ Real.exp (-(ε^2)*x)/x^2
  apply (le_div_iff₀ (sq_pos_of_pos xpos)).mpr
  calc
    _ ≤ Real.exp x * Real.exp (x*4) * Real.exp (-2*z^4*x^2) * Real.exp (2*x) := by gcongr
    _ = Real.exp (x + x*4 + (-2*z^4*x^2) + 2*x) := by rw [Real.exp_add,Real.exp_add,Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right large xpos.le, mul_le_mul_of_nonneg_right e1 xpos.le]

private lemma rates_of_envelope (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (p : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(1/8):ℝ) ≤ p n) :
    ∀ᶠ n : ℕ in atTop, tailBound n ε (p n) ≤ Real.exp (-(ε^2)*(n:ℝ))/(n:ℝ)^2 := by
  have cpos : 0 < (ε/100)^4 := by positivity
  have tend : Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,eventually_ge_atTop (1:ℕ),tend.eventually_ge_atTop (10/(ε/100)^4)] with n en hn lim
  apply finiteRate hn he he1
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ident : ((n:ℝ)^(-(1/8):ℝ))^4*(n:ℝ) = (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast np.le, ← Real.rpow_add_one np.ne']
    norm_num
  have h4 := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) en 4
  have factor := mul_le_mul_of_nonneg_right h4 np.le
  rw [ident] at factor
  have lower := (div_le_iff₀ cpos).mp lim
  have both := mul_le_mul_of_nonneg_left factor cpos.le
  nlinarith only [lower,both]

theorem exampleRates (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
    (∀ᶠ n : ℕ in atTop, tailBound n ε ((n:ℝ)^(-(1/100):ℝ)) ≤
      Real.exp (-(ε^2)*(n:ℝ))/(n:ℝ)^2) ∧
    (∀ᶠ n : ℕ in atTop, tailBound n ε (1/Real.log (n:ℝ)) ≤
      Real.exp (-(ε^2)*(n:ℝ))/(n:ℝ)^2) := by
  constructor
  · apply rates_of_envelope ε he he1
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  · apply rates_of_envelope ε he he1
    have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [little.bound (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop (2:ℕ)] with n h hn
    have n1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have nl := Real.log_pos n1
    have np : 0 < (n:ℝ) := by linarith
    have power := Real.rpow_pos_of_pos np (1/8:ℝ)
    have h' : Real.log (n:ℝ) ≤ (n:ℝ)^(1/8:ℝ) := by
      change  ‖Real.log (n:ℝ)‖ ≤ 1 * ‖(n:ℝ)^(1/8:ℝ)‖ at h
      simpa only [Real.norm_eq_abs,abs_of_pos nl,abs_of_pos power,one_mul] using h
    simpa only [Real.rpow_neg np.le,one_div] using one_div_le_one_div_of_le nl h'

end SparseRegularity

theorem OMA.solution : type_of% @OMA.S_mo_492338.main := by
  refine ⟨negative_answer, ?_, SparseRegularity.exampleRates⟩
  intro Ω _ μ _ n m hn hm E hE ind ε p he he1 hp hp1 law
  exact SparseRegularity.probability_le_tail (μ := μ) hn hm E hE ind ε p he he1 hp hp1 law
