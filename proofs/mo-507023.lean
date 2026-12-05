import OMAStatements.S_mo_507023

/-!
A binary word usually has a first long run of zeros beyond its first n letters.
Until that marker leaves the context it moves left by one place at every step.
A shared uniform n-letter seed can therefore prescribe a cyclically shifted
uniform target at every start while one deterministic kernel realizes all
targets at the starts with a suitable marker.
-/

open Finset
open scoped BigOperators

namespace OMA.S_mo_507023

variable {q m n : ℕ} {S : Type*} [Fintype S]

/-- For a uniform seed, every context and target word have the same marginal
as a uniformly sampled word. The equality counts the seeds in each fiber. -/
def UniformSeedTargets (Y : S → Targets q m n) : Prop :=
  ∀ x y, (univ.filter (fun s ↦ Y s x = y)).card * Fintype.card (Word q n) = Fintype.card S

theorem uniformSeedTargets_of_bijective (Y : S → Targets q m n)
    (h : ∀ x, Function.Bijective (fun s ↦ Y s x)) : UniformSeedTargets Y := by
  classical
  intro x y
  obtain ⟨s, rfl⟩ := (h x).surjective y
  have h_single : univ.filter (fun t ↦ Y t x = Y s x) = {s} := by
    ext t
    simp [(h x).injective.eq_iff]
  rw [h_single, card_singleton, one_mul]
  exact (Fintype.card_congr (Equiv.ofBijective _ (h x))).symm

private noncomputable def seedWeight (Y : S → Targets q m n) (y : Targets q m n) : ℝ :=
  ∑ s, if Y s = y then (Fintype.card S : ℝ)⁻¹ else 0

/-- The pushforward of the uniform seed under `Y`. -/
noncomputable def uniformSeedLaw [Nonempty S] (Y : S → Targets q m n)
    (hUniform : UniformSeedTargets Y) : TargetLaw q m n where
  weight := seedWeight Y
  nonneg y := sum_nonneg fun s _ ↦ by split <;> positivity
  total := by
    have hS : (Fintype.card S : ℝ) ≠ 0 := by positivity
    simp [seedWeight, sum_comm (s := (univ : Finset (Targets q m n))), nsmul_eq_mul, hS]
  uniform x y := by
    have hS : (Fintype.card S : ℝ) ≠ 0 := by positivity
    have hy : (Fintype.card (Word q n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'
    calc
      (∑ a : Targets q m n, if a x = y then seedWeight Y a else 0)
          = ∑ a : Targets q m n, ∑ s : S,
              if Y s = a then (if a x = y then (Fintype.card S : ℝ)⁻¹ else 0) else 0 := by
        apply sum_congr rfl
        intro a _
        by_cases h : a x = y <;> simp [seedWeight, h]
      _ = ∑ s, if Y s x = y then (Fintype.card S : ℝ)⁻¹ else 0 := by
        rw [sum_comm]
        simp
      _ = (Fintype.card (Word q n) : ℝ)⁻¹ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        field_simp
        exact_mod_cast hUniform x y

theorem expectedScore_uniformSeed [Nonempty S] (Y : S → Targets q m n)
    (hUniform : UniformSeedTargets Y) :
    expectedScore (uniformSeedLaw Y hUniform) =
      (∑ s, optimalScore (Y s)) / (Fintype.card S : ℝ) := by
  simp only [expectedScore, uniformSeedLaw, seedWeight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [div_eq_mul_inv, mul_comm, ← mul_sum]

/-- The kernel which always emits the letter chosen by its table. -/
noncomputable def deterministicKernel (D : Word q m → Fin q) : Kernel q m where
  prob x a := if D x = a then 1 else 0
  nonneg x a := by split <;> norm_num
  row_sum x := by simp

private theorem pathProb_nonneg (P : Kernel q m) (x : Word q m) (y : Word q n) :
    0 ≤ pathProb P x y := prod_nonneg fun _ _ ↦ P.nonneg _ _

private theorem kernelScore_le_one (P : Kernel q m) (Y : Targets q m n) :
    kernelScore P Y ≤ 1 := by
  have hrow (x a) : P.prob x a ≤ 1 := by
    rw [← P.row_sum x]
    exact single_le_sum (fun b _ ↦ P.nonneg x b) (mem_univ a)
  have hpath (x) : pathProb P x (Y x) ≤ 1 :=
    Finset.prod_le_one (fun i _ ↦ P.nonneg _ _) (fun i _ ↦ hrow _ _)
  have hsum : (∑ x, pathProb P x (Y x)) ≤ (Fintype.card (Word q m) : ℝ) := by
    simpa using (sum_le_sum (fun x _ ↦ hpath x) :
      (∑ x, pathProb P x (Y x)) ≤ ∑ _ : Word q m, (1 : ℝ))
  calc
    kernelScore P Y ≤ (Fintype.card (Word q m) : ℝ) / Fintype.card (Word q m) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 1 := div_self_le_one _

private theorem optimalScore_ge_card (Y : Targets q m n) (D : Word q m → Fin q)
    (good : Finset (Word q m))
    (hgood : ∀ x ∈ good, ∀ i : Fin n, D (context x (Y x) i) = Y x i) :
    (good.card : ℝ) / (Fintype.card (Word q m) : ℝ) ≤ optimalScore Y := by
  let P := deterministicKernel D
  have h_one (x : Word q m) (hx : x ∈ good) : pathProb P x (Y x) = 1 := by
    unfold pathProb
    apply prod_eq_one
    intro i _
    simp [P, deterministicKernel, hgood x hx i]
  have hsum : (good.card : ℝ) ≤ ∑ x, pathProb P x (Y x) := calc
    (good.card : ℝ) = ∑ _x ∈ good, (1 : ℝ) := by simp
    _ = ∑ x ∈ good, pathProb P x (Y x) := sum_congr rfl fun x hx ↦ (h_one x hx).symm
    _ ≤ ∑ x, pathProb P x (Y x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ good) fun x _ _ ↦ pathProb_nonneg P x (Y x)
  have hbdd : BddAbove (Set.range (fun P : Kernel q m ↦ kernelScore P Y)) :=
    ⟨1, by rintro _ ⟨P, rfl⟩; exact kernelScore_le_one P Y⟩
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans (le_ciSup hbdd P)

/-- Realizing at least `k` starting contexts for each seed gives the same lower
bound after taking the optimum and averaging over targets. -/
theorem expectedScore_uniformSeed_ge [Nonempty S]
    (Y : S → Targets q m n) (D : S → Word q m → Fin q) (good : S → Finset (Word q m)) (k : ℕ)
    (hUniform : UniformSeedTargets Y) (hk : ∀ s, k ≤ (good s).card)
    (hgood : ∀ s x, x ∈ good s → ∀ i : Fin n, D s (context x (Y s x) i) = Y s x i) :
    (k : ℝ) / (Fintype.card (Word q m) : ℝ) ≤ expectedScore (uniformSeedLaw Y hUniform) := by
  rw [expectedScore_uniformSeed]
  have hS : (Fintype.card S : ℝ) ≠ 0 := by positivity
  calc
    (k : ℝ) / (Fintype.card (Word q m) : ℝ) =
        (∑ _s : S, (k : ℝ) / (Fintype.card (Word q m) : ℝ)) / (Fintype.card S : ℝ) := by
      simp [nsmul_eq_mul, mul_comm, hS]
    _ ≤ (∑ s, optimalScore (Y s)) / (Fintype.card S : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro s _
      refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
        (optimalScore_ge_card (Y s) (D s) (good s) (hgood s))
      exact_mod_cast hk s

end OMA.S_mo_507023

namespace MarkovMarkerCount

def Occurs {m : ℕ} (L i : ℕ) (x : Fin m → Fin 2) : Prop :=
  i + L ≤ m ∧ ∀ j : Fin L, ∀ h : i + j.val < m, x ⟨i + j.val, h⟩ = 0

def Good {m : ℕ} (n L : ℕ) (x : Fin m → Fin 2) : Prop :=
  (∀ i < n, ¬ Occurs L i x) ∧ ∃ i, Occurs L i x

private theorem card_occurs {m L i : ℕ} (hi : i + L ≤ m) :
    Nat.card {x : Fin m → Fin 2 // Occurs L i x} = 2 ^ (m - L) := by
  classical
  let window : Fin L → Fin m := fun j => ⟨i + j.val, by omega⟩
  have hwindow : Function.Injective window := by
    intro j k h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp [window] at he
    omega
  let outside := (Set.range window)ᶜ
  let e : {x : Fin m → Fin 2 // Occurs L i x} ≃ (outside → Fin 2) :=
    { toFun := fun x k => x.val k.val
      invFun := fun y => ⟨fun k => if h : k ∈ outside then y ⟨k, h⟩ else 0, hi, by
        intro j hj
        have hnot : window j ∉ outside := by
          show ¬ (window j ∉ Set.range window)
          exact not_not_intro ⟨j, rfl⟩
        change (if h : window j ∈ outside then y ⟨window j, h⟩ else 0) = 0
        exact dif_neg hnot⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext k
        by_cases hk : k ∈ outside
        · exact dif_pos hk
        · obtain ⟨j, rfl⟩ := not_not.mp hk
          exact (dif_neg hk).trans (x.property.2 j _).symm
      right_inv := by
        intro y
        funext k
        exact dif_pos k.property }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_coe_set_eq]
  dsimp only [outside]
  rw [Set.ncard_compl, Set.ncard_range_of_injective hwindow]
  simp

private theorem card_early_le {m n L : ℕ} (hm : n + L ≤ m) :
    {x : Fin m → Fin 2 | ∃ i < n, Occurs L i x}.ncard ≤ n * 2 ^ (m - L) := by
  let windows : Fin n → Set (Fin m → Fin 2) := fun i => {x | Occurs L i.val x}
  have he : {x : Fin m → Fin 2 | ∃ i < n, Occurs L i x} = ⋃ i, windows i := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩, fun ⟨i, hx⟩ => ⟨i.val, i.isLt, hx⟩⟩
  rw [he]
  calc
    _ ≤ ∑ i, (windows i).ncard := Set.ncard_iUnion_le_of_fintype windows
    _ = _ := by
      have hc (i : Fin n) : (windows i).ncard = 2 ^ (m - L) :=
        card_occurs (by omega)
      simp [hc]

/-- Words with no occurrence have a nonzero word in each of the disjoint blocks
following the prefix of length n. -/
private theorem card_absent_le (n L R : ℕ) :
    {x : Fin (n + L * R) → Fin 2 | ∀ i, ¬ Occurs L i x}.ncard ≤
      2 ^ n * (2 ^ L - 1) ^ R := by
  let positions : Fin n ⊕ (Fin R × Fin L) ≃ Fin (n + L * R) :=
    ((Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [Nat.mul_comm R L]))
  have hpos (r : Fin R) (j : Fin L) :
      (positions (Sum.inr (r, j))).val = n + L * r.val + j.val := by
    change n + (j.val + L * r.val) = _
    ac_rfl
  have hend (r : Fin R) : (n + L * r.val) + L ≤ n + L * R := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left L r.isLt) n
  let read :
      {x : Fin (n + L * R) → Fin 2 // ∀ i, ¬ Occurs L i x} →
        (Fin n → Fin 2) × (Fin R → {y : Fin L → Fin 2 // y ≠ 0}) :=
    fun x =>
      (fun k => x.val (positions (Sum.inl k)),
       fun r => ⟨fun j => x.val (positions (Sum.inr (r, j))), by
         intro hz
         apply x.property (n + L * r.val)
         refine ⟨hend r, fun j hj => ?_⟩
         have he : positions (Sum.inr (r, j)) = ⟨n + L * r.val + j.val, hj⟩ :=
           Fin.ext (hpos r j)
         simpa only [he, Pi.zero_apply] using congrFun hz j⟩)
  have hinj : Function.Injective read := by
    intro x y he
    apply Subtype.ext
    funext k
    obtain ⟨p, rfl⟩ := positions.surjective k
    rcases p with j | ⟨r, j⟩
    · exact congrFun (congrArg Prod.fst he) j
    · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd he) r)) j
  have hnonzero : Nat.card {y : Fin L → Fin 2 // y ≠ 0} = 2 ^ L - 1 := by
    change ({(0 : Fin L → Fin 2)} : Set (Fin L → Fin 2))ᶜ.ncard = _
    rw [Set.ncard_compl, Set.ncard_singleton]
    simp
  change Nat.card {x : Fin (n + L * R) → Fin 2 // ∀ i, ¬ Occurs L i x} ≤ _
  calc
    _ ≤ _ := Nat.card_le_card_of_injective read hinj
    Nat.card ((Fin n → Fin 2) × (Fin R → {y : Fin L → Fin 2 // y ≠ 0})) = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, hnonzero]
      simp

private theorem card_cover (m n L : ℕ) :
    2 ^ m ≤ Nat.card {x : Fin m → Fin 2 // Good n L x}
      + {x : Fin m → Fin 2 | ∃ i < n, Occurs L i x}.ncard
      + {x : Fin m → Fin 2 | ∀ i, ¬ Occurs L i x}.ncard := by
  classical
  let good : Set (Fin m → Fin 2) := {x | Good n L x}
  let early : Set (Fin m → Fin 2) := {x | ∃ i < n, Occurs L i x}
  let absent : Set (Fin m → Fin 2) := {x | ∀ i, ¬ Occurs L i x}
  have hu : good ∪ early ∪ absent = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases he : x ∈ early
    · exact Or.inl (Or.inr he)
    by_cases ha : x ∈ absent
    · exact Or.inr ha
    refine Or.inl (Or.inl ⟨?_, ?_⟩)
    · exact fun i hi ho => he ⟨i, hi, ho⟩
    · simpa [absent] using ha
  change 2 ^ m ≤ good.ncard + early.ncard + absent.ncard
  calc
    2 ^ m = (Set.univ : Set (Fin m → Fin 2)).ncard := by simp
    _ = (good ∪ early ∪ absent).ncard := congrArg Set.ncard hu.symm
    _ ≤ (good ∪ early).ncard + absent.ncard := Set.ncard_union_le _ _
    _ ≤ good.ncard + early.ncard + absent.ncard :=
      Nat.add_le_add_right (Set.ncard_union_le _ _) _

/-- A union bound for the early windows and a disjoint-block bound for absence. -/
theorem good_proportion_ge (n L R : ℕ) (hR : 0 < R) :
    1 - (n : ℝ) * (1 / 2 : ℝ) ^ L - (1 - (1 / 2 : ℝ) ^ L) ^ R ≤
      (Nat.card {x : Fin (n + L * R) → Fin 2 // Good n L x} : ℝ) /
        (2 : ℝ) ^ (n + L * R) := by
  let m := n + L * R
  have hm : n + L ≤ m := by
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left L hR) n
  have hL : L ≤ m := by omega
  have hcover : 2 ^ m ≤ Nat.card {x : Fin m → Fin 2 // Good n L x}
      + n * 2 ^ (m - L) + 2 ^ n * (2 ^ L - 1) ^ R :=
    (card_cover m n L).trans
      (Nat.add_le_add (Nat.add_le_add_left (card_early_le hm) _) (card_absent_le n L R))
  have hpow : (1 : ℕ) ≤ 2 ^ L := Nat.succ_le_of_lt (by positivity)
  have hreal : (2 : ℝ) ^ m ≤ (Nat.card {x : Fin m → Fin 2 // Good n L x} : ℝ)
      + (n : ℝ) * (2 : ℝ) ^ (m - L) + (2 : ℝ) ^ n * ((2 : ℝ) ^ L - 1) ^ R := by
    exact_mod_cast hcover
  have htotal : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hearly : (n : ℝ) * (2 : ℝ) ^ (m - L) / (2 : ℝ) ^ m =
      (n : ℝ) * (1 / 2 : ℝ) ^ L := by
    have hd : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - L) * (2 : ℝ) ^ L := by
      rw [← pow_add, Nat.sub_add_cancel hL]
    rw [hd, div_pow, one_pow]
    field_simp
  have habsent : (2 : ℝ) ^ n * ((2 : ℝ) ^ L - 1) ^ R / (2 : ℝ) ^ m =
      (1 - (1 / 2 : ℝ) ^ L) ^ R := by
    have hbase : ((2 : ℝ) ^ L - 1) / (2 : ℝ) ^ L = 1 - (1 / 2 : ℝ) ^ L := by
      rw [div_pow, one_pow]
      field_simp
    rw [show m = n + L * R from rfl, pow_add, pow_mul, ← hbase, div_pow]
    field_simp
  have hdiv := div_le_div_of_nonneg_right hreal htotal.le
  rw [div_self htotal.ne', add_div, add_div, hearly, habsent] at hdiv
  linarith

open Filter Topology in
/-- There are arbitrarily large word lengths with a positive marker length for
which the proportion of good words is at least `1 - ε`. -/
theorem exists_good_proportion (n : ℕ) {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∃ L > 0,
      1 - ε ≤ (Nat.card {x : Fin m → Fin 2 // Good n L x} : ℝ) / (2 : ℝ) ^ m := by
  have hdecay : Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ L : ℕ in atTop, (n : ℝ) * (1 / 2 : ℝ) ^ L < ε / 2 :=
    (by simpa using hdecay.const_mul (n : ℝ) :
      Tendsto (fun L : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ L) atTop (𝓝 0)).eventually_lt_const
        (by positivity)
  obtain ⟨L, hL, hfirst⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hb_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ L :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hb_lt : 1 - (1 / 2 : ℝ) ^ L < 1 := sub_lt_self _ (by positivity)
  have hsmallR : ∀ᶠ R : ℕ in atTop, (1 - (1 / 2 : ℝ) ^ L) ^ R < ε / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb_nonneg hb_lt).eventually_lt_const (by positivity)
  obtain ⟨R, hR, hsecond⟩ := ((Filter.eventually_ge_atTop (max 1 m₀)).and hsmallR).exists
  have hRpos : 0 < R := (le_max_left 1 m₀).trans hR
  have hm₀ : m₀ ≤ n + L * R := calc
    m₀ ≤ R := (le_max_right 1 m₀).trans hR
    _ ≤ L * R := by simpa using Nat.mul_le_mul_right R hL
    _ ≤ n + L * R := Nat.le_add_left _ _
  refine ⟨n + L * R, hm₀, L, hL, ?_⟩
  exact (by linarith : 1 - ε ≤
    1 - (n : ℝ) * (1 / 2 : ℝ) ^ L - (1 - (1 / 2 : ℝ) ^ L) ^ R).trans
      (good_proportion_ge n L R hRpos)

end MarkovMarkerCount

namespace MarkovMarkerPhase

open MarkovMarkerCount
open Fin.NatCast

noncomputable def first {m : ℕ} (L : ℕ) (x : Fin m → Fin 2) : ℕ := by
  classical
  exact if h : ∃ i, Occurs L i x then Nat.find h else 0

theorem first_spec {m L : ℕ} {x : Fin m → Fin 2} (hx : ∃ i, Occurs L i x) :
    Occurs L (first L x) x := by
  classical
  simpa [first, hx] using Nat.find_spec hx

theorem first_le {m L i : ℕ} {x : Fin m → Fin 2} (hi : Occurs L i x) :
    first L x ≤ i := by
  classical
  have hx : ∃ k, Occurs L k x := ⟨i, hi⟩
  simpa [first, hx] using Nat.find_min' hx hi

/-- Before the end of the old word, a displaced marker is the same block of letters. -/
theorem occurs_shift_iff {m L t i : ℕ} {x z : Fin m → Fin 2}
    (hz : ∀ j : Fin m, ∀ h : t + j.val < m, z j = x ⟨t + j.val, h⟩)
    (hend : t + i + L ≤ m) :
    Occurs L i z ↔ Occurs L (t + i) x := by
  constructor
  · rintro ⟨_, hi⟩
    refine ⟨hend, fun j hj ↦ ?_⟩
    have h : i + j.val < m := by omega
    have eqn := hz ⟨i + j.val, h⟩ (by dsimp; omega)
    simpa [Nat.add_assoc] using eqn.symm.trans (hi j h)
  · rintro ⟨_, hi⟩
    refine ⟨by omega, fun j hj ↦ ?_⟩
    have h : t + i + j.val < m := by omega
    have eqn := hz ⟨i + j.val, hj⟩ (by dsimp; omega)
    simpa [Nat.add_assoc] using eqn.trans (by simpa [Nat.add_assoc] using hi j h)

theorem first_shift {m n L t : ℕ} {x z : Fin m → Fin 2} (hx : Good n L x)
    (ht : t ≤ n) (hz : ∀ j : Fin m, ∀ h : t + j.val < m, z j = x ⟨t + j.val,h⟩) :
    first L z + t = first L x := by
  have ho := first_spec hx.2
  have hn : n ≤ first L x := by
    by_contra! h
    exact hx.1 _ h ho
  have hend := ho.1
  have h0 : t + (first L x - t) = first L x := by omega
  have hocc : Occurs L (first L x - t) z := by
    apply (occurs_shift_iff hz (i := first L x - t) (L := L) (by omega)).2
    rwa [h0]
  have hle := first_le hocc
  have hz0 := first_spec (show ∃ k, Occurs L k z from ⟨_, hocc⟩)
  have hx0 := (occurs_shift_iff hz (i := first L z) (L := L) (by omega)).1 hz0
  have hlo := first_le hx0
  omega

noncomputable def targets {m n : ℕ} [NeZero n] (L : ℕ) (s : Fin n → Fin 2)
    (x : Fin m → Fin 2) (t : Fin n) : Fin 2 := s (t - (first L x : Fin n))

noncomputable def policy {m n : ℕ} [NeZero n] (L : ℕ) (s : Fin n → Fin 2)
    (z : Fin m → Fin 2) : Fin 2 := s (-(first L z : Fin n))

theorem targets_bijective {m n : ℕ} [NeZero n] (L : ℕ) (x : Fin m → Fin 2) :
    Function.Bijective (fun s : Fin n → Fin 2 ↦ targets L s x) := by
  constructor
  · intro a b h
    funext j
    simpa [targets] using congrFun h (j + (first L x : Fin n))
  · intro y
    refine ⟨fun j ↦ y (j + (first L x : Fin n)), ?_⟩
    funext j
    simp [targets]

theorem policy_eq_target {m n L : ℕ} [NeZero n] {x z : Fin m → Fin 2} (hx : Good n L x)
    (s : Fin n → Fin 2) (t : Fin n)
    (hz : ∀ j : Fin m, ∀ h : t.val + j.val < m, z j = x ⟨t.val + j.val, h⟩) :
    policy L s z = targets L s x t := by
  have heq := first_shift hx t.isLt.le hz
  have hcast := congrArg (fun k : ℕ ↦ (k : Fin n)) heq
  simp only [Nat.cast_add, Fin.cast_val_eq_self] at hcast
  unfold policy targets
  congr 1
  rw [← hcast]
  abel

end MarkovMarkerPhase

open Filter

namespace OMA.S_mo_507023

theorem context_old_letters {q m n : ℕ} (x : Word q m) (y : Word q n)
    (t : ℕ) (ht : t ≤ n) (j : Fin m) (h : t + j.val < m) :
    context x y t j = x ⟨t + j.val, h⟩ := by
  induction t generalizing j with
  | zero => simp [context]
  | succ t ih =>
    have ht' : t < n := by omega
    have hj : j.val + 1 < m := by omega
    simp only [context, dif_pos ht', shift, dif_pos hj]
    exact (ih ht'.le ⟨j.val + 1, hj⟩ (by dsimp; omega)).trans
      (congrArg x (Fin.ext (by dsimp; omega)))

theorem marker_predicts_word {m n L : ℕ} [NeZero n] {x : Word 2 m}
    (hx : MarkovMarkerCount.Good n L x) (s : Word 2 n) (i : Fin n) :
    MarkovMarkerPhase.policy L s (context x (MarkovMarkerPhase.targets L s x) i) =
      MarkovMarkerPhase.targets L s x i := by
  apply MarkovMarkerPhase.policy_eq_target hx
  exact context_old_letters x _ i.val i.isLt.le

theorem no_exponential_bound_of_high_scores
    (hs : ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∃ m ≥ M, ∃ law : TargetLaw 2 m n, 1 - ε ≤ expectedScore law) :
    ¬ (type_of% @OMA.S_mo_507023.main) := by
  intro H
  obtain ⟨b, C, ρ, _, hb, _, hρ0, hρ1, h⟩ := H 2 (by decide)
  let ε := (1 - b) / 4
  have he : 0 < ε := by dsimp [ε]; linarith
  have hpow : Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  have hevent := hpow.eventually_lt_const he
  obtain ⟨n, hn, hnC⟩ := (eventually_ge_atTop 1 |>.and hevent).exists
  obtain ⟨M, hm⟩ := h n ε he
  obtain ⟨m, hmM, law, hlaw⟩ := hs n hn ε he M
  specialize hm m hmM law
  dsimp [ε] at hlaw hm hnC
  linarith

end OMA.S_mo_507023

open OMA.S_mo_507023 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507023.main) := by
  classical
  apply no_exponential_bound_of_high_scores
  intro n hn ε hε M
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨m, hm, L, _, hmass⟩ := MarkovMarkerCount.exists_good_proportion n hε M
  let Y := MarkovMarkerPhase.targets (m := m) (n := n) L
  let G := Finset.univ.filter (MarkovMarkerCount.Good (m := m) n L)
  have hu : UniformSeedTargets Y :=
    uniformSeedTargets_of_bijective Y (MarkovMarkerPhase.targets_bijective L)
  refine ⟨m, hm, uniformSeedLaw Y hu, ?_⟩
  have hscore := expectedScore_uniformSeed_ge Y (MarkovMarkerPhase.policy L) (fun _ ↦ G)
    G.card hu (fun _ ↦ le_rfl) (fun s x hx i ↦
      marker_predicts_word (Finset.mem_filter.mp hx).2 s i)
  have hc : Nat.card {x : Fin m → Fin 2 // MarkovMarkerCount.Good n L x} = G.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc] at hmass
  apply le_trans hmass
  simpa [Word, Fintype.card_fun] using hscore
