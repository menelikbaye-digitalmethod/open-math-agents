import FormalConjectures.ErdosProblems.«838»

-- Credit: @perturbedmuffin
/-! Reduce the total convex-subset limit to logarithmic-cardinality truncations. -/
open Finset Filter EuclideanGeometry Erdos838
open scoped EuclideanGeometry BigOperators Topology

namespace OMA.R_Erdos838_erdos_838_parts_ii_R2

private theorem exists_nontrilinear_card (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) := by
  classical
  let u : ℕ → ℝ² := fun t ↦ !₂[(t : ℝ), (t : ℝ) ^ 2]
  have hinj : Function.Injective u := by
    intro a b hab
    exact_mod_cast (show (a : ℝ) = b from congrArg (fun v : ℝ² ↦ v 0) hab)
  refine ⟨(range n).image u, by simp [card_image_of_injective _ hinj], ?_⟩
  intro a ha b hb c hc hab hbc hac hcol
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  have hij : (i : ℝ) ≠ j := by exact_mod_cast (show i ≠ j from fun h ↦ hab (congrArg u h))
  have hjk : (j : ℝ) ≠ k := by exact_mod_cast (show j ≠ k from fun h ↦ hbc (congrArg u h))
  have hik : (i : ℝ) ≠ k := by exact_mod_cast (show i ≠ k from fun h ↦ hac (congrArg u h))
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show u i ∈ ({u i, u j, u k} : Set ℝ²) by simp)).1 hcol
  obtain ⟨s, hs⟩ := hv (u j) (by simp)
  obtain ⟨t, ht⟩ := hv (u k) (by simp)
  change u j = s • v + u i at hs
  change u k = t • v + u i at ht
  have hdet :
      (u j 0 - u i 0) * (u k 1 - u i 1) -
      (u j 1 - u i 1) * (u k 0 - u i 0) = 0 := by
    rw [hs, ht]
    change (s * v 0 + u i 0 - u i 0) * (t * v 1 + u i 1 - u i 1) -
      (s * v 1 + u i 1 - u i 1) * (t * v 0 + u i 0 - u i 0) = 0
    ring
  change ((j : ℝ) - i) * ((k : ℝ)^2 - (i : ℝ)^2) -
    ((j : ℝ)^2 - (i : ℝ)^2) * ((k : ℝ) - i) = 0 at hdet
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hik.symm))
    (sub_ne_zero.mpr hjk.symm)
  linear_combination hdet

private theorem minimum_witness (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      numConvexSubsets P = f n := by
  obtain ⟨P, hP, hg⟩ := exists_nontrilinear_card n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ P : Finset ℝ²,
    P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧ numConvexSubsets P = m})
    ⟨numConvexSubsets P, P, hP, hg, rfl⟩

open scoped Classical in
private theorem count_eq_filter (P : Finset ℝ²) :
    numConvexSubsets P = (P.powerset.filter fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²)).card := by
  unfold numConvexSubsets
  have h : {S : Finset ℝ² | S ⊆ P ∧ ConvexIndep (S : Set ℝ²)} =
      ↑(P.powerset.filter fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²)) := by
    ext S
    simp
  rw [h, Set.ncard_coe_finset]

private theorem f_pos (n : ℕ) : 0 < f n := by
  classical
  obtain ⟨P, _, _, hmin⟩ := minimum_witness n
  rw [← hmin, count_eq_filter]
  apply Finset.card_pos.mpr
  exact ⟨∅, by simp [ConvexIndep]⟩

private theorem count_strict_of_subset {P Q : Finset ℝ²} (hsub : P ⊆ Q)
    (hlt : P.card < Q.card) : numConvexSubsets P < numConvexSubsets Q := by
  classical
  rw [count_eq_filter, count_eq_filter]
  apply Finset.card_lt_card
  rw [ssubset_iff_subset_ne]
  constructor
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS ⊢
    exact ⟨hS.1.trans hsub, hS.2⟩
  · intro heq
    obtain ⟨p, hpQ, hpP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hp : ({p} : Finset ℝ²) ∈
        Q.powerset.filter (fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²)) := by
      simp [ConvexIndep, hpQ]
    rw [← heq] at hp
    exact hpP (((mem_powerset.mp (mem_filter.mp hp).1) (mem_singleton_self p)))

private theorem f_strictMono : StrictMono f := by
  intro m n hmn
  obtain ⟨Q, hQ, hgQ, hmin⟩ := minimum_witness n
  obtain ⟨P, hsub, hP⟩ := Finset.exists_subset_card_eq (s := Q) (hQ ▸ hmn.le)
  have hgP : NonTrilinear (P : Set ℝ²) := by
    intro a ha b hb c hc hab hbc hac
    exact hgQ (hsub ha) (hsub hb) (hsub hc) hab hbc hac
  exact (f_le hP hgP).trans_lt (hmin ▸ count_strict_of_subset hsub (hP ▸ hQ ▸ hmn))

open scoped Classical in
/-- Count of convex subsets of at most the given cardinality. -/
private noncomputable def shortCount (P : Finset ℝ²) (k : ℕ) : ℕ :=
  (P.powerset.filter fun (S : Finset ℝ²) ↦ ConvexIndep (S : Set ℝ²) ∧ S.card ≤ k).card

/-- The minimum truncated count among noncollinear point sets of specified size. -/
private noncomputable def truncMin (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
    shortCount P k = m}

private theorem shortCount_pos (P : Finset ℝ²) (k : ℕ) : 0 < shortCount P k := by
  classical
  unfold shortCount
  apply Finset.card_pos.mpr
  exact ⟨∅, by simp [ConvexIndep]⟩

private theorem shortCount_le_total (P : Finset ℝ²) (k : ℕ) :
    shortCount P k ≤ numConvexSubsets P := by
  classical
  rw [count_eq_filter, shortCount]
  apply Finset.card_le_card
  intro S hS
  exact mem_filter.mpr ⟨(mem_filter.mp hS).1, (mem_filter.mp hS).2.1⟩

private theorem truncMin_witness (n k : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      shortCount P k = truncMin n k := by
  obtain ⟨P, hP, hg⟩ := exists_nontrilinear_card n
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      shortCount P k = m})
    ⟨shortCount P k, P, hP, hg, rfl⟩

private theorem truncMin_pos (n k : ℕ) : 0 < truncMin n k := by
  obtain ⟨P, _, _, h⟩ := truncMin_witness n k
  rw [← h]
  exact shortCount_pos P k

private theorem truncMin_le {n k : ℕ} {P : Finset ℝ²}
    (hP : P.card = n) (hg : NonTrilinear (P : Set ℝ²)) :
    truncMin n k ≤ shortCount P k :=
  Nat.sInf_le ⟨P, hP, hg, rfl⟩

private theorem truncMin_le_f (n k : ℕ) : truncMin n k ≤ f n := by
  obtain ⟨P, hP, hg, hmin⟩ := minimum_witness n
  rw [← hmin]
  exact (truncMin_le hP hg).trans (shortCount_le_total P k)

private theorem convexIndep_subset {S T : Finset ℝ²} (hST : S ⊆ T)
    (hT : ConvexIndep (T : Set ℝ²)) : ConvexIndep (S : Set ℝ²) := by
  intro p hp hHull
  apply hT p (hST hp)
  apply convexHull_mono _ hHull
  intro x hx
  exact ⟨hST hx.1, hx.2⟩

/-- A union bound for the `n`-subsets containing some member of an `r`-uniform family. -/
theorem exists_subset_avoiding {α : Type*} [DecidableEq α]
    (P : Finset α) (bad : Finset (Finset α)) {r n : ℕ}
    (hbad : bad ⊆ P.powersetCard r) (hrn : r ≤ n)
    (hcount : bad.card * (P.card - r).choose (n - r) < P.card.choose n) :
    ∃ Q, Q ⊆ P ∧ Q.card = n ∧ ∀ S ∈ bad, ¬ S ⊆ Q := by
  let containing (S : Finset α) := (P.powersetCard n).filter (S ⊆ ·)
  have hcover : (bad.biUnion containing).card ≤ bad.card * (P.card - r).choose (n - r) := by
    apply Finset.card_biUnion_le_card_mul
    intro S hS
    obtain ⟨hSP, hSr⟩ := Finset.mem_powersetCard.mp (hbad hS)
    dsimp only [containing]
    rw [Finset.card_filter_powersetCard_subset S P n hSP (hSr ▸ hrn), hSr]
  have hcard : (bad.biUnion containing).card < (P.powersetCard n).card := by
    rw [Finset.card_powersetCard]
    exact hcover.trans_lt hcount
  obtain ⟨Q, hQ, hQfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hQP, hQn⟩ := Finset.mem_powersetCard.mp hQ
  refine ⟨Q, hQP, hQn, ?_⟩
  intro S hS hSQ
  exact hQfree (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hQ, hSQ⟩⟩)

/-- For a hereditary property, avoiding the `r`-sets also avoids all larger sets. -/
theorem exists_subset_without_large {α : Type*} [DecidableEq α]
    (P : Finset α) (Good : Finset α → Prop) [DecidablePred Good] {r n : ℕ}
    (hmono : ∀ {S T}, S ⊆ T → Good T → Good S) (hrn : r ≤ n)
    (hcount : ((P.powersetCard r).filter Good).card * (P.card - r).choose (n - r) <
      P.card.choose n) :
    ∃ Q, Q ⊆ P ∧ Q.card = n ∧ ∀ S ⊆ Q, Good S → S.card < r := by
  obtain ⟨Q, hQP, hQn, hQfree⟩ := exists_subset_avoiding P
    ((P.powersetCard r).filter Good) (Finset.filter_subset _ _) hrn hcount
  refine ⟨Q, hQP, hQn, ?_⟩
  intro S hSQ hS
  by_contra! hSr
  obtain ⟨R, hRS, hRr⟩ := Finset.exists_subset_card_eq hSr
  have hR : R ∈ (P.powersetCard r).filter Good :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hRS.trans (hSQ.trans hQP), hRr⟩,
      hmono hRS hS⟩
  exact hQfree R hR (hRS.trans hSQ)

theorem dyadicCutoffExponent {j m B : ℕ} (hm : 0 < m) (hB : 0 < B) (hj : m ≤ j) :
    B * (j + j / m) ^ 2 < (j + j / m - j) * (4 * B * m * (j + j / m)) := by
  have ht : 1 ≤ j / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hj)
  have hm_le : m ≤ m * (j / m) := by
    simpa using Nat.mul_le_mul_left m ht
  have hj_lt : j < 2 * m * (j / m) := by
    have hmod := Nat.mod_lt j hm
    have hdiv := Nat.div_add_mod j m
    rw [mul_assoc, two_mul]
    omega
  have hJ : j + j / m < 4 * m * (j / m) := by
    have hd := Nat.div_le_self j m
    rw [mul_assoc, two_mul] at hj_lt
    rw [mul_assoc]
    omega
  have hJpos : 0 < j + j / m := by omega
  rw [Nat.add_sub_cancel_left]
  calc
    B * (j + j / m) ^ 2 = (B * (j + j / m)) * (j + j / m) := by ring
    _ < (B * (4 * m * (j / m))) * (j + j / m) := by
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hJ hB) hJpos
    _ = (j / m) * (4 * B * m * (j + j / m)) := by ring

theorem dyadicCutoffPow {j m B a : ℕ} (hm : 0 < m) (hB : 0 < B) (hj : m ≤ j)
    (ha : a ≤ 2 ^ (B * (j + j / m) ^ 2)) :
    a * (2 ^ j) ^ (4 * B * m * (j + j / m)) <
      (2 ^ (j + j / m)) ^ (4 * B * m * (j + j / m)) := by
  let r := 4 * B * m * (j + j / m)
  have he : B * (j + j / m) ^ 2 + j * r < (j + j / m) * r := by
    have he' := dyadicCutoffExponent hm hB hj
    rw [Nat.add_sub_cancel_left] at he'
    rw [Nat.add_mul]
    dsimp only [r]
    omega
  change a * (2 ^ j) ^ r < (2 ^ (j + j / m)) ^ r
  calc
    a * (2 ^ j) ^ r ≤ 2 ^ (B * (j + j / m) ^ 2) * (2 ^ j) ^ r :=
      Nat.mul_le_mul_right _ ha
    _ < (2 ^ (j + j / m)) ^ r := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) he

theorem choose_mul_pow_le {n N : ℕ} (h : n ≤ N) (r : ℕ) :
    n.choose r * N ^ r ≤ N.choose r * n ^ r := by
  have hdesc : n.descFactorial r * N ^ r ≤ N.descFactorial r * n ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hfactor : (n - r) * N ≤ (N - r) * n := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm N n]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left r h) _
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc
        (n - r) * n.descFactorial r * (N ^ r * N) =
            (n.descFactorial r * N ^ r) * ((n - r) * N) := by ring
        _ ≤ (N.descFactorial r * n ^ r) * ((N - r) * n) := Nat.mul_le_mul ih hfactor
        _ = (N - r) * N.descFactorial r * (n ^ r * n) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc, Nat.mul_assoc] at hdesc
  exact Nat.le_of_mul_le_mul_left hdesc r.factorial_pos

theorem chooseAvoidanceStrict {n N r a : ℕ} (hr : r ≤ n) (hn : n ≤ N)
    (hcut : a * n ^ r < N ^ r) :
    a * (N - r).choose (n - r) < N.choose n := by
  have hrN : r ≤ N := hr.trans hn
  have hchoose : 0 < N.choose r := Nat.choose_pos hrN
  have hchoose' : 0 < N.choose n := Nat.choose_pos hn
  have hweighted : a * n.choose r * N ^ r < N.choose r * N ^ r := by
    calc
      a * n.choose r * N ^ r = a * (n.choose r * N ^ r) := by ring
      _ ≤ a * (N.choose r * n ^ r) := Nat.mul_le_mul_left _ (choose_mul_pow_le hn r)
      _ = N.choose r * (a * n ^ r) := by ring
      _ < N.choose r * N ^ r := Nat.mul_lt_mul_of_pos_left hcut hchoose
  have hratio : a * n.choose r < N.choose r := Nat.lt_of_mul_lt_mul_right hweighted
  have hmul := Nat.choose_mul (n := N) (k := n) (s := r) hr
  have hcross : (a * (N - r).choose (n - r)) * N.choose r < N.choose n * N.choose r := by
    calc
      (a * (N - r).choose (n - r)) * N.choose r = a * (N.choose n * n.choose r) := by
        rw [hmul]
        ring
      _ = N.choose n * (a * n.choose r) := by ring
      _ < N.choose n * N.choose r := Nat.mul_lt_mul_of_pos_left hratio hchoose'
  exact Nat.lt_of_mul_lt_mul_right hcross

private noncomputable def logNorm (v j : ℕ) : ℝ :=
  Real.log (v : ℝ) / (j : ℝ) ^ 2

private theorem logNorm_nonneg {v j : ℕ} (hv : 0 < v) : 0 ≤ logNorm v j :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hv)) (sq_nonneg _)

private theorem logNorm_mono {v w j : ℕ} (hv : 0 < v) (hvw : v ≤ w) :
    logNorm v j ≤ logNorm w j := by
  unfold logNorm
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hv) (by exact_mod_cast hvw)) (sq_nonneg _)

private theorem logNorm_scale {v w j m : ℕ} (hv : 0 < v) (hvw : v ≤ w)
    (hj : 0 < j) (hm : 0 < m) :
    logNorm v j ≤ logNorm w (j + j / m) * (1 + (m : ℝ)⁻¹) ^ 2 := by
  let J := j + j / m
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hJ : 0 < J := hj.trans_le (Nat.le_add_right j _)
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJmul : ((j / m : ℕ) : ℝ) * (m : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self j m
  have hdiv : ((j / m : ℕ) : ℝ) ≤ (j : ℝ) / m := (le_div_iff₀ hmR).2 hJmul
  have hrat : (J : ℝ) / j ≤ 1 + (m : ℝ)⁻¹ := by
    apply (div_le_iff₀ hjR).2
    calc
      (J : ℝ) = j + ((j / m : ℕ) : ℝ) := by simp [J]
      _ ≤ j + (j : ℝ) / m := add_le_add_right hdiv _
      _ = (1 + (m : ℝ)⁻¹) * j := by rw [div_eq_mul_inv]; ring
  calc
    logNorm v j ≤ logNorm w j := logNorm_mono hv hvw
    _ = logNorm w J * ((J : ℝ) / j) ^ 2 := by
      unfold logNorm
      field_simp [hjR.ne', hJR.ne']
    _ ≤ logNorm w J * (1 + (m : ℝ)⁻¹)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrat _) (logNorm_nonneg (hv.trans_le hvw))

private theorem logNorm_bound {v j B : ℕ} (hv : 0 < v) (hj : 0 < j)
    (hB : v ≤ 2 ^ (B * j^2)) : logNorm v j ≤ (B : ℝ) * Real.log 2 := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  unfold logNorm
  apply (div_le_iff₀ (sq_pos_of_pos hjR)).2
  calc
    Real.log (v : ℝ) ≤ Real.log ((2 : ℝ) ^ (B * j^2)) :=
      Real.log_le_log (by exact_mod_cast hv) (by exact_mod_cast hB)
    _ = (B : ℝ) * Real.log 2 * (j : ℝ)^2 := by
      rw [Real.log_pow]
      push_cast
      ring

private theorem controlled_limit
    (a : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (C : ℝ)
    (hnonneg : ∀ k n, 0 ≤ b k n)
    (hab : ∀ k n, b k n ≤ a n)
    (hbound : ∀ᶠ n in atTop, a n ≤ C)
    (hlim : ∀ k, ∃ l : ℝ, Tendsto (b k) atTop (nhds l))
    (hcomp : ∀ m : ℕ, 0 < m → ∃ k : ℕ, ∀ᶠ j in atTop,
      a j ≤ b k (j + j / m) * (1 + (m : ℝ)⁻¹) ^ 2) :
    ∃ l : ℝ, Tendsto a atTop (nhds l) := by
  classical
  choose l hl using hlim
  have hl₀ (k : ℕ) : 0 ≤ l k :=
    ge_of_tendsto (hl k) (Eventually.of_forall (hnonneg k))
  have hlC (k : ℕ) : l k ≤ C :=
    le_of_tendsto (hl k) (hbound.mono fun n h => (hab k n).trans h)
  let L := sSup (Set.range l)
  have hne : (Set.range l).Nonempty := Set.range_nonempty _
  have hbdd : BddAbove (Set.range l) := ⟨C, by simpa [upperBounds] using hlC⟩
  have hL (k : ℕ) : l k ≤ L := le_csSup hbdd ⟨k, rfl⟩
  have hL₀ : 0 ≤ L := (hl₀ 0).trans (hL 0)
  refine ⟨L, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ : ∃ x ∈ Set.range l, L - ε < x :=
    exists_lt_of_lt_csSup hne (by linarith)
  have hlower : ∀ᶠ n in atTop, L - ε < a n :=
    ((tendsto_order.1 (hl k₀)).1 _ hk₀).mono fun n hn => hn.trans_le (hab k₀ n)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (3 * L / ε))
  have hm₁ : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have hmₙ : 0 < m := by exact_mod_cast hm₀
  have hmε : 3 * L < (m : ℝ) * ε :=
    (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hm)
  have hmul : L * (1 + (m : ℝ)⁻¹) ^ 2 < L + ε := by
    have hi₀ : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.2 hm₀.le
    have hi₁ : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm₁.le
    have hisq : ((m : ℝ)⁻¹) ^ 2 ≤ (m : ℝ)⁻¹ := by nlinarith [mul_nonneg hi₀ (sub_nonneg.2 hi₁)]
    have hε' : 3 * L * (m : ℝ)⁻¹ < ε := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hm₀]
      simpa [mul_comm] using hmε
    nlinarith [mul_le_mul_of_nonneg_left hisq hL₀]
  obtain ⟨k, hk⟩ := hcomp m hmₙ
  have hindex : Tendsto (fun j : ℕ => j + j / m) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j _) tendsto_id
  have hproduct : Tendsto (fun j => b k (j + j / m) * (1 + (m : ℝ)⁻¹)^2)
      atTop (nhds (l k * (1 + (m : ℝ)⁻¹)^2)) :=
    ((hl k).comp hindex).mul_const _
  have hupperlim : l k * (1 + (m : ℝ)⁻¹)^2 < L + ε :=
    (mul_le_mul_of_nonneg_right (hL k) (sq_nonneg _)).trans_lt hmul
  have hupper : ∀ᶠ n in atTop, a n < L + ε :=
    (hk.and ((tendsto_order.1 hproduct).2 _ hupperlim)).mono fun n hn =>
      hn.1.trans_lt hn.2
  exact eventually_atTop.1 ((hlower.and hupper).mono fun n hn => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hn.1, hn.2])

private theorem dyadic_tendsto {g : ℕ → ℕ} (hmono : Monotone g) (hpos : ∀ n, 0 < g n)
    (c : ℝ) (hlimit : Tendsto (fun m : ℕ ↦
      Real.log (g (2 ^ m) : ℝ) / Real.log ((2 ^ m : ℕ) : ℝ) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.log (g n : ℝ) / Real.log (n : ℝ) ^ 2) atTop (𝓝 c) := by
  let j := Nat.log 2
  let R (m : ℕ) := Real.log (g (2 ^ m) : ℝ) / Real.log ((2 ^ m : ℕ) : ℝ) ^ 2
  let t (m : ℕ) := ((m : ℝ) / ((m : ℝ) + 1)) ^ 2
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    exact (eventually_ge_atTop (2 ^ m : ℕ)).mono fun n hn ↦ Nat.le_log_of_pow_le (by decide) hn
  have hul : Tendsto (fun n : ℕ ↦ j n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hj
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa only [one_pow] using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  have ht' : Tendsto (fun m : ℕ ↦ (t m)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using ht.inv₀ (by norm_num)
  have hL : Tendsto (fun n : ℕ ↦ R (j n) * t (j n)) atTop (𝓝 c) := by
    simpa only [mul_one, Function.comp_apply, R] using (hlimit.comp hj).mul (ht.comp hj)
  have hU : Tendsto (fun n : ℕ ↦ R (j n + 1) * (t (j n))⁻¹) atTop (𝓝 c) := by
    simpa only [mul_one, Function.comp_apply, R] using (hlimit.comp hul).mul (ht'.comp hj)
  have hcmp : ∀ᶠ n in atTop,
      R (j n) * t (j n) ≤ Real.log (g n : ℝ) / Real.log (n : ℝ) ^ 2 ∧
      Real.log (g n : ℝ) / Real.log (n : ℝ) ^ 2 ≤ R (j n + 1) * (t (j n))⁻¹ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    let m := j n
    change R m * t m ≤ _ ∧ _ ≤ R (m + 1) * (t m)⁻¹
    have hp : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hq : n ≤ 2 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn)
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmp : (m : ℝ) + 1 ≠ 0 := by positivity
    have hlog_two : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    let a := Real.log ((2 ^ m : ℕ) : ℝ)
    let b := Real.log ((2 ^ (m + 1) : ℕ) : ℝ)
    have ha : a = (m : ℝ) * Real.log 2 := by simp [a, Real.log_pow]
    have hb : b = ((m : ℝ) + 1) * Real.log 2 := by
      simp [b, Real.log_pow]
    have hap : 0 < a := by rw [ha]; positivity
    have hbp : 0 < b := by rw [hb]; positivity
    have hnp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogs_lo : a ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hp)
    have hlogs_hi : Real.log (n : ℝ) ≤ b :=
      Real.log_le_log (by positivity) (by exact_mod_cast hq)
    have hf (i : ℕ) : (1 : ℝ) ≤ g i := by exact_mod_cast hpos i
    have hfpos (i : ℕ) : (0 : ℝ) < g i := Nat.cast_pos.mpr (hpos i)
    have hnum_lo : Real.log (g (2 ^ m) : ℝ) ≤ Real.log (g n : ℝ) :=
      Real.log_le_log (hfpos _) (by exact_mod_cast hmono hp)
    have hnum_hi : Real.log (g n : ℝ) ≤ Real.log (g (2 ^ (m + 1)) : ℝ) :=
      Real.log_le_log (hfpos _) (by exact_mod_cast hmono hq)
    have hEqL : R m * t m = Real.log (g (2 ^ m) : ℝ) / b ^ 2 := by
      change Real.log (g (2 ^ m) : ℝ) / a ^ 2 * (((m : ℝ) / ((m : ℝ) + 1)) ^ 2) = _
      rw [ha, hb]
      field_simp [hmR.ne', hmp, hlog_two.ne']
    have hEqU : R (m + 1) * (t m)⁻¹ = Real.log (g (2 ^ (m + 1)) : ℝ) / a ^ 2 := by
      change Real.log (g (2 ^ (m + 1)) : ℝ) / b ^ 2 *
        ((((m : ℝ) / ((m : ℝ) + 1)) ^ 2)⁻¹) = _
      rw [ha, hb]
      field_simp [hmR.ne', hmp, hlog_two.ne']
    constructor
    · rw [hEqL]
      exact (div_le_div_of_nonneg_left (Real.log_nonneg (hf _)) (by positivity)
        (pow_le_pow_left₀ hnp.le hlogs_hi 2)).trans
        (div_le_div_of_nonneg_right hnum_lo (by positivity))
    · rw [hEqU]
      exact (div_le_div_of_nonneg_right hnum_hi (by positivity)).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg (hf _)) (by positivity)
          (pow_le_pow_left₀ hap.le hlogs_lo 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU (hcmp.mono fun _ h ↦ h.1)
    (hcmp.mono fun _ h ↦ h.2)

private theorem dyadic_exponent_tendsto {g : ℕ → ℕ}
    (hmono : Monotone g) (hpos : ∀ n, 0 < g n)
    (c : ℝ) (hlimit : Tendsto (fun m : ℕ ↦
      Real.log (g (2 ^ m) : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.log (g n : ℝ) / Real.log (n : ℝ) ^ 2)
      atTop (𝓝 (c / Real.log (2 : ℝ) ^ 2)) := by
  apply dyadic_tendsto hmono hpos
  apply (hlimit.div_const (Real.log (2 : ℝ) ^ 2)).congr
  intro m
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow, div_div]

/-- An optimal truncated ambient set contains a sample whose full count is
bounded by the ambient truncated count, via hereditary avoidance. -/
private theorem total_le_truncMin_of_sample {n N r : ℕ} (hnN : n ≤ N)
    (hsmall : truncMin N r * n ^ r < N ^ r) : f n ≤ truncMin N r := by
  classical
  obtain ⟨P, hP, hgeneral, hmin⟩ := truncMin_witness N r
  obtain ⟨Q, hQP, hQn, hQshort⟩ :
      ∃ Q : Finset ℝ², Q ⊆ P ∧ Q.card = n ∧
        ∀ S ⊆ Q, ConvexIndep (S : Set ℝ²) → S.card ≤ r := by
    by_cases hrn : r ≤ n
    · let good (S : Finset ℝ²) := ConvexIndep (S : Set ℝ²)
      have ha : ((P.powersetCard r).filter good).card ≤ truncMin N r := by
        rw [← hmin, shortCount]
        apply card_le_card
        intro S hS
        obtain ⟨hS, hgood⟩ := mem_filter.mp hS
        obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
        exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hgood, hcard.le⟩
      have hcut : ((P.powersetCard r).filter good).card * n ^ r < N ^ r :=
        (Nat.mul_le_mul_right _ ha).trans_lt hsmall
      obtain ⟨Q, hQP, hQn, hAvoid⟩ :=
        exists_subset_without_large P good convexIndep_subset hrn (by
          rw [hP]
          exact chooseAvoidanceStrict hrn hnN hcut)
      exact ⟨Q, hQP, hQn, fun S hSQ hc => (hAvoid S hSQ hc).le⟩
    · obtain ⟨Q, hQP, hQn⟩ := Finset.exists_subset_card_eq (s := P) (hP ▸ hnN)
      exact ⟨Q, hQP, hQn, fun S hSQ _ => (card_le_card hSQ).trans (hQn ▸ (by omega : n ≤ r))⟩
  have hgenQ : NonTrilinear (Q : Set ℝ²) := Set.Triplewise.mono hQP hgeneral
  refine (f_le hQn hgenQ).trans ?_
  rw [count_eq_filter, ← hmin, shortCount]
  apply card_le_card
  intro S hS
  obtain ⟨hS, hconv⟩ := mem_filter.mp hS
  have hSQ := mem_powerset.mp hS
  exact mem_filter.mpr ⟨mem_powerset.mpr (hSQ.trans hQP), hconv, hQshort S hSQ hconv⟩

/-- A quadratic exponential ceiling along powers of two. The usual established
Erdős–Szekeres bounds for the total count imply this. -/
def H1 : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ j : ℕ, 0 < j → f (2 ^ j) ≤ 2 ^ (B * j ^ 2)

/-- Existence of the normalized limits when counting only convex subsets up to
a fixed multiple of the logarithm of the size of the ambient set. The constants
for the different multiples can differ. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ c : ℝ,
    Tendsto (fun j : ℕ => Real.log (truncMin (2 ^ j) (K * j) : ℝ) / (j : ℝ) ^ 2)
      atTop (nhds c)

theorem main : H1 → H2 → type_of% @Erdos838.erdos_838.parts.ii := by
  rintro ⟨B, hB, hcap⟩ hshort
  let a (j : ℕ) := logNorm (f (2 ^ j)) j
  let b (k j : ℕ) := logNorm (truncMin (2 ^ j) ((k + 1) * j)) j
  have hnonneg (k j : ℕ) : 0 ≤ b k j := logNorm_nonneg (truncMin_pos _ _)
  have hab (k j : ℕ) : b k j ≤ a j := logNorm_mono (truncMin_pos _ _) (truncMin_le_f _ _)
  have haup : ∀ᶠ j in atTop, a j ≤ (B : ℝ) * Real.log 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    exact logNorm_bound (f_pos _) hj (hcap j hj)
  have hlim (k : ℕ) : ∃ c : ℝ, Tendsto (b k) atTop (nhds c) := hshort (k + 1) (by omega)
  have hcomp (m : ℕ) (hm : 0 < m) :
      ∃ k : ℕ, ∀ᶠ j in atTop, a j ≤ b k (j + j / m) * (1 + (m : ℝ)⁻¹) ^ 2 := by
    let k := 4 * B * m - 1
    have hk : k + 1 = 4 * B * m := by
      dsimp [k]
      have : 0 < 4 * B * m := by positivity
      omega
    refine ⟨k, ?_⟩
    filter_upwards [eventually_ge_atTop m] with j hj
    let J := j + j / m
    have hJpos : 0 < J := hm.trans_le (hj.trans (Nat.le_add_right j _))
    have hpow : (2 : ℕ) ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) (Nat.le_add_right j _)
    have htrunc : truncMin (2 ^ J) ((k + 1) * J) ≤ 2 ^ (B * J ^ 2) :=
      (truncMin_le_f _ _).trans (hcap J hJpos)
    have hs : f (2 ^ j) ≤ truncMin (2 ^ J) ((k + 1) * J) := by
      apply total_le_truncMin_of_sample hpow
      rw [hk] at htrunc ⊢
      exact dyadicCutoffPow hm hB hj htrunc
    exact logNorm_scale (f_pos _) hs (hm.trans_le hj) hm
  obtain ⟨c, hc⟩ := controlled_limit a b _ hnonneg hab haup hlim hcomp
  exact ⟨c / Real.log 2 ^ 2, dyadic_exponent_tendsto f_strictMono.monotone f_pos c hc⟩

end OMA.R_Erdos838_erdos_838_parts_ii_R2
