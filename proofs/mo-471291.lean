import OMAStatements.S_mo_471291

namespace MO471291

def cubeOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, i ∉ S → x i = false)

def setBit {n : ℕ} (a : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = a then b else x i

def merge {n : ℕ} (S : Finset (Fin n)) (w x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then w i else x i

lemma mem_cubeOn {n : ℕ} {S : Finset (Fin n)} {x : Fin n → Bool} :
    x ∈ cubeOn S ↔ ∀ i, i ∉ S → x i = false := by
  simp [cubeOn]

lemma setBit_mem_cubeOn {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (_ha : a ∉ S)
    (b : Bool) {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    setBit a b x ∈ cubeOn (insert a S) := by
  rw [mem_cubeOn] at hx ⊢
  intro i hi
  simp only [Finset.mem_insert, not_or] at hi
  simp [setBit, hi.1, hx i hi.2]

lemma setBit_false_eq {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    setBit a false x = x := by
  ext i
  by_cases hia : i = a
  · subst hia
    simp [setBit, (mem_cubeOn.mp hx) i ha]
  · simp [setBit, hia]

lemma cubeOn_empty {n : ℕ} : cubeOn (∅ : Finset (Fin n)) = {(fun _ => false)} := by
  ext x
  simp [mem_cubeOn, funext_iff]

lemma setBit_injOn {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) (b : Bool) :
    Set.InjOn (setBit a b) (cubeOn S : Set (Fin n → Bool)) := by
  intro x hx y hy hxy
  ext i
  by_cases hia : i = a
  · subst hia
    rw [mem_cubeOn.mp hx i ha, mem_cubeOn.mp hy i ha]
  · have := congrFun hxy i
    simpa [setBit, hia] using this

lemma cubeOn_insert {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (_ha : a ∉ S) :
    cubeOn (insert a S) =
      Finset.image (setBit a false) (cubeOn S) ∪ Finset.image (setBit a true) (cubeOn S) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, mem_cubeOn]
  constructor
  · intro hx
    by_cases hxa : x a = false
    · left
      refine ⟨setBit a false x, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simp [setBit, hia]
        · simp [setBit, hia, hx i (by simp [Finset.mem_insert, hia, hi])]
      · ext i; by_cases hia : i = a <;> simp [setBit, hia, hxa]
    · right
      have hxat : x a = true := Bool.eq_true_of_not_eq_false hxa
      refine ⟨setBit a false x, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simp [setBit, hia]
        · simp [setBit, hia, hx i (by simp [Finset.mem_insert, hia, hi])]
      · ext i; by_cases hia : i = a <;> simp [setBit, hia, hxat]
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp [setBit, hi.1, hy i hi.2]
    · intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp [setBit, hi.1, hy i hi.2]

lemma cubeOn_insert_disjoint {n : ℕ} {S : Finset (Fin n)} {a : Fin n} :
    Disjoint (Finset.image (setBit a false) (cubeOn S)) (Finset.image (setBit a true) (cubeOn S)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨y0, _, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨y1, _, h⟩
  have := congrFun h a
  simp [setBit] at this

lemma sum_cubeOn_insert {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (F : (Fin n → Bool) → ℝ) :
    ∑ x ∈ cubeOn (insert a S), F x =
      ∑ x ∈ cubeOn S, (F (setBit a false x) + F (setBit a true x)) := by
  rw [cubeOn_insert ha, Finset.sum_union cubeOn_insert_disjoint,
    Finset.sum_image (fun x hx y hy h => setBit_injOn ha false hx hy h),
    Finset.sum_image (fun x hx y hy h => setBit_injOn ha true hx hy h),
    ← Finset.sum_add_distrib]

noncomputable def μ₁ (u b : Bool) : ℝ :=
  if u then (1/2 : ℝ) else if b then (1/4 : ℝ) else (3/4 : ℝ)

noncomputable def w₁ (u a b : Bool) : ℝ :=
  if u then
    (if a == b then (1/6 : ℝ) else (1/3 : ℝ))
  else
    (if a then (if b then 0 else (1/4 : ℝ)) else (if b then (1/4 : ℝ) else (1/2 : ℝ)))

noncomputable def n₁ (u : Bool) (η : ℝ) (a b : Bool) : ℝ :=
  if a == b then η + (1 - η) * μ₁ u b else (1 - η) * μ₁ u b

noncomputable def φ₁ (u b : Bool) : ℝ :=
  if u then (if b then 1 else -1) else (if b then Real.sqrt 3 else -(1 / Real.sqrt 3))

lemma μ₁_pos (u b : Bool) : 0 < μ₁ u b := by
  cases u <;> cases b <;> norm_num [μ₁]

lemma μ₁_sum (u : Bool) : μ₁ u false + μ₁ u true = 1 := by
  cases u <;> norm_num [μ₁]

lemma w₁_nonneg (u a b : Bool) : 0 ≤ w₁ u a b := by
  cases u <;> cases a <;> cases b <;> norm_num [w₁]

lemma w₁_symm (u a b : Bool) : w₁ u a b = w₁ u b a := by
  cases u <;> cases a <;> cases b <;> norm_num [w₁]

lemma w₁_sum_right (u a : Bool) : w₁ u a false + w₁ u a true = μ₁ u a := by
  cases u <;> cases a <;> norm_num [w₁, μ₁]

lemma n₁_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (u a b : Bool) : 0 ≤ n₁ u η a b := by
  cases u <;> cases a <;> cases b <;> simp [n₁, μ₁] <;> nlinarith

lemma n₁_sum_right (u : Bool) (η : ℝ) (a : Bool) : n₁ u η a false + n₁ u η a true = 1 := by
  cases u <;> cases a <;> simp [n₁, μ₁] <;> ring

lemma μ₁_mul_n₁_symm (u : Bool) (η : ℝ) (a b : Bool) :
    μ₁ u a * n₁ u η a b = μ₁ u b * n₁ u η b a := by
  cases u <;> cases a <;> cases b <;> simp [n₁, μ₁] <;> ring

lemma φ₁_mean (u : Bool) : μ₁ u false * φ₁ u false + μ₁ u true * φ₁ u true = 0 := by
  cases u
  · simp only [μ₁, φ₁, Bool.false_eq_true, ↓reduceIte]
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · norm_num [μ₁, φ₁]

lemma φ₁_sq_mean (u : Bool) : μ₁ u false * (φ₁ u false)^2 + μ₁ u true * (φ₁ u true)^2 = 1 := by
  cases u
  · simp only [μ₁, φ₁, Bool.false_eq_true, ↓reduceIte]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
    nlinarith [h3]
  · norm_num [μ₁, φ₁]

lemma φ₁_w₁_corr (u : Bool) :
    w₁ u false false * φ₁ u false * φ₁ u false +
    w₁ u false true * φ₁ u false * φ₁ u true +
    w₁ u true false * φ₁ u true * φ₁ u false +
    w₁ u true true * φ₁ u true * φ₁ u true = -(1/3 : ℝ) := by
  cases u
  · simp only [w₁, φ₁, Bool.false_eq_true, ↓reduceIte]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
    nlinarith [h3]
  · norm_num [w₁, φ₁]

lemma n₁_φ₁ (u : Bool) (η : ℝ) (a : Bool) :
    n₁ u η a false * φ₁ u false + n₁ u η a true * φ₁ u true = η * φ₁ u a := by
  have hm := φ₁_mean u
  cases a
  · simp only [n₁, beq_self_eq_true, ↓reduceIte, Bool.false_beq]
    have hmul : (η + (1 - η) * μ₁ u false) * φ₁ u false + (1 - η) * μ₁ u true * φ₁ u true =
        η * φ₁ u false + (1 - η) * (μ₁ u false * φ₁ u false + μ₁ u true * φ₁ u true) := by ring
    have heq : (if (!true) = true then η + (1 - η) * μ₁ u true else (1 - η) * μ₁ u true) = (1 - η) * μ₁ u true := by simp
    rw [heq, hmul, hm]; ring
  · simp only [n₁, Bool.true_beq, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]
    have hmul : (1 - η) * μ₁ u false * φ₁ u false + (η + (1 - η) * μ₁ u true) * φ₁ u true =
        η * φ₁ u true + (1 - η) * (μ₁ u false * φ₁ u false + μ₁ u true * φ₁ u true) := by ring
    rw [hmul, hm]; ring

noncomputable def μGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, μ₁ (isUnif i) (x i)

noncomputable def wGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x y : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, w₁ (isUnif i) (x i) (y i)

noncomputable def kNGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, n₁ (isUnif i) η (x i) (y i)

noncomputable def EGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ cubeOn S, μGen isUnif S x * f x

noncomputable def ipGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ cubeOn S, μGen isUnif S x * f x * g x

noncomputable def edgeGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wGen isUnif S x y * f x * g y

noncomputable def AOp {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => if x ∈ cubeOn S then ∑ y ∈ cubeOn S, (wGen isUnif S x y / μGen isUnif S x) * g y else 0

noncomputable def NGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ) (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∑ y ∈ cubeOn S, kNGen isUnif S η x y * f y

noncomputable def χGen {n : ℕ} (isUnif : Fin n → Bool) (T : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ T, φ₁ (isUnif i) (x i)

noncomputable def fhat {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) : ℝ :=
  ipGen isUnif S f (χGen isUnif T)

noncomputable def InfGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, if i ∈ T then (fhat isUnif S f T)^2 else 0

lemma μGen_pos {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    0 < μGen isUnif S x :=
  Finset.prod_pos (fun _ _ => μ₁_pos _ _)

lemma μGen_nonneg {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    0 ≤ μGen isUnif S x :=
  (μGen_pos isUnif S x).le

lemma wGen_nonneg {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x y : Fin n → Bool) :
    0 ≤ wGen isUnif S x y :=
  Finset.prod_nonneg (fun _ _ => w₁_nonneg _ _ _)

lemma wGen_symm {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (x y : Fin n → Bool) :
    wGen isUnif S x y = wGen isUnif S y x :=
  Finset.prod_congr rfl (fun _ _ => w₁_symm _ _ _)

lemma μGen_insert_setBit {n : ℕ} (isUnif : Fin n → Bool) {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (b : Bool) (x : Fin n → Bool) :
    μGen isUnif (insert a S) (setBit a b x) = μ₁ (isUnif a) b * μGen isUnif S x := by
  rw [μGen, Finset.prod_insert ha]
  congr 1
  · simp [setBit]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [setBit, hia]

lemma wGen_insert_setBit {n : ℕ} (isUnif : Fin n → Bool) {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (b₁ b₂ : Bool) (x y : Fin n → Bool) :
    wGen isUnif (insert a S) (setBit a b₁ x) (setBit a b₂ y) =
      w₁ (isUnif a) b₁ b₂ * wGen isUnif S x y := by
  rw [wGen, Finset.prod_insert ha]
  congr 1
  · simp [setBit]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [setBit, hia]

lemma kNGen_insert_setBit {n : ℕ} (isUnif : Fin n → Bool) {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (η : ℝ) (b₁ b₂ : Bool) (x y : Fin n → Bool) :
    kNGen isUnif (insert a S) η (setBit a b₁ x) (setBit a b₂ y) =
      n₁ (isUnif a) η b₁ b₂ * kNGen isUnif S η x y := by
  rw [kNGen, Finset.prod_insert ha]
  congr 1
  · simp [setBit]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [setBit, hia]

lemma μGen_sum_one {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) :
    ∑ x ∈ cubeOn S, μGen isUnif S x = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cubeOn_empty, μGen]
  | insert a S ha ih =>
    rw [sum_cubeOn_insert ha]
    simp_rw [μGen_insert_setBit isUnif ha]
    have : ∀ x, μ₁ (isUnif a) false * μGen isUnif S x + μ₁ (isUnif a) true * μGen isUnif S x =
        (μ₁ (isUnif a) false + μ₁ (isUnif a) true) * μGen isUnif S x := fun x => by ring
    simp_rw [this, μ₁_sum, one_mul, ih]

lemma EGen_one {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) :
    EGen isUnif S (fun _ => 1) = 1 := by
  simp [EGen, μGen_sum_one]

lemma wGen_sum_right {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    ∑ y ∈ cubeOn S, wGen isUnif S x y = μGen isUnif S x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [cubeOn_empty, Finset.mem_singleton] at hx
    subst hx
    simp [cubeOn_empty, wGen, μGen]
  | insert a S ha ih =>
    rw [cubeOn_insert ha, Finset.mem_union] at hx
    rcases hx with hx | hx <;> rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
    · rw [sum_cubeOn_insert ha]
      simp_rw [wGen_insert_setBit isUnif ha, μGen_insert_setBit isUnif ha]
      have hsum : ∀ y0,
          w₁ (isUnif a) false false * wGen isUnif S x0 y0 +
          w₁ (isUnif a) false true * wGen isUnif S x0 y0 =
          (w₁ (isUnif a) false false + w₁ (isUnif a) false true) * wGen isUnif S x0 y0 :=
        fun y0 => by ring
      simp_rw [hsum, w₁_sum_right, ← Finset.mul_sum, ih hx0]
    · rw [sum_cubeOn_insert ha]
      simp_rw [wGen_insert_setBit isUnif ha, μGen_insert_setBit isUnif ha]
      have hsum : ∀ y0,
          w₁ (isUnif a) true false * wGen isUnif S x0 y0 +
          w₁ (isUnif a) true true * wGen isUnif S x0 y0 =
          (w₁ (isUnif a) true false + w₁ (isUnif a) true true) * wGen isUnif S x0 y0 :=
        fun y0 => by ring
      simp_rw [hsum, w₁_sum_right, ← Finset.mul_sum, ih hx0]

lemma ipGen_AOp {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ) :
    ipGen isUnif S f (AOp isUnif S g) = edgeGen isUnif S f g := by
  simp only [ipGen, edgeGen, AOp]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [if_pos hx, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hpos : μGen isUnif S x ≠ 0 := (μGen_pos isUnif S x).ne'
  field_simp [hpos]

lemma χGen_orthonormal {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S) :
    ipGen isUnif S (χGen isUnif T₁) (χGen isUnif T₂) = if T₁ = T₂ then 1 else 0 := by
  induction S using Finset.induction_on generalizing T₁ T₂ with
  | empty =>
    rw [Finset.subset_empty] at hT₁ hT₂
    subst hT₁; subst hT₂
    simp [ipGen, cubeOn_empty, μGen, χGen]
  | insert a S ha ih =>
    have hsplit : ∀ (T : Finset (Fin n)), T ⊆ insert a S →
        (∀ x b, χGen isUnif T (setBit a b x) =
          (if a ∈ T then φ₁ (isUnif a) b else 1) * χGen isUnif (T.erase a) x) := by
      intro T _ x b
      by_cases haT : a ∈ T
      · rw [if_pos haT, χGen, χGen, ← Finset.mul_prod_erase T _ haT]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          simp [setBit, (Finset.mem_erase.mp hi).1]
      · rw [if_neg haT, one_mul, Finset.erase_eq_of_notMem haT, χGen, χGen]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hia : i ≠ a := fun h => haT (h ▸ hi)
        simp [setBit, hia]
    have hT₁' : T₁.erase a ⊆ S := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hi1⟩
      exact (Finset.mem_insert.mp (hT₁ hi1)).resolve_left hne
    have hT₂' : T₂.erase a ⊆ S := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hi2⟩
      exact (Finset.mem_insert.mp (hT₂ hi2)).resolve_left hne
    rw [ipGen, sum_cubeOn_insert ha]
    simp_rw [μGen_insert_setBit isUnif ha, hsplit T₁ hT₁, hsplit T₂ hT₂]
    have hfac : ∀ x,
        μ₁ (isUnif a) false * μGen isUnif S x *
          ((if a ∈ T₁ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₁.erase a) x) *
          ((if a ∈ T₂ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₂.erase a) x) +
        μ₁ (isUnif a) true * μGen isUnif S x *
          ((if a ∈ T₁ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₁.erase a) x) *
          ((if a ∈ T₂ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₂.erase a) x) =
        (μ₁ (isUnif a) false * (if a ∈ T₁ then φ₁ (isUnif a) false else 1) * (if a ∈ T₂ then φ₁ (isUnif a) false else 1) +
         μ₁ (isUnif a) true * (if a ∈ T₁ then φ₁ (isUnif a) true else 1) * (if a ∈ T₂ then φ₁ (isUnif a) true else 1)) *
        (μGen isUnif S x * χGen isUnif (T₁.erase a) x * χGen isUnif (T₂.erase a) x) := fun x => by ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hih := ih hT₁' hT₂'
    simp only [ipGen] at hih
    rw [hih]
    by_cases ha1 : a ∈ T₁ <;> by_cases ha2 : a ∈ T₂
    · simp only [ha1, ha2, ↓reduceIte]
      have hsq : μ₁ (isUnif a) false * φ₁ (isUnif a) false * φ₁ (isUnif a) false +
          μ₁ (isUnif a) true * φ₁ (isUnif a) true * φ₁ (isUnif a) true = 1 := by
        simpa [sq, mul_assoc] using φ₁_sq_mean (isUnif a)
      rw [hsq, one_mul]
      by_cases heq : T₁ = T₂
      · subst heq; simp
      · have heq' : T₁.erase a ≠ T₂.erase a := fun h => heq (by rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, h])
        simp [heq, heq']
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have hm : μ₁ (isUnif a) false * φ₁ (isUnif a) false + μ₁ (isUnif a) true * φ₁ (isUnif a) true = 0 :=
        φ₁_mean (isUnif a)
      rw [hm, zero_mul]
      have hne : T₁ ≠ T₂ := fun h => ha2 (h ▸ ha1)
      simp [hne]
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have hm := φ₁_mean (isUnif a)
      rw [hm, zero_mul]
      have hne : T₁ ≠ T₂ := fun h => ha1 (h ▸ ha2)
      simp [hne]
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have hm := μ₁_sum (isUnif a)
      rw [hm, one_mul]
      rw [Finset.erase_eq_of_notMem ha1, Finset.erase_eq_of_notMem ha2]

lemma one_add_φ₁_mul_μ₁ (u a b : Bool) :
    (1 + φ₁ u a * φ₁ u b) * μ₁ u b = if a = b then 1 else 0 := by
  cases u
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
    cases a <;> cases b <;> simp [φ₁, μ₁] <;> field_simp <;> nlinarith [h3]
  · cases a <;> cases b <;> norm_num [φ₁, μ₁]

lemma sum_powerset_insert {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (F : Finset (Fin n) → ℝ) :
    ∑ T ∈ (insert a S).powerset, F T =
      ∑ T ∈ S.powerset, (F T + F (insert a T)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
    · intro T₁ hT₁ T₂ hT₂ h
      have h1 : a ∉ T₁ := fun hmem => ha (Finset.mem_powerset.mp hT₁ hmem)
      have h2 : a ∉ T₂ := fun hmem => ha (Finset.mem_powerset.mp hT₂ hmem)
      have := congrArg (fun U => Finset.erase U a) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro U hU hUimg
    rcases Finset.mem_image.mp hUimg with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))

lemma χGen_kernel {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    {x y : Fin n → Bool} (hx : x ∈ cubeOn S) (hy : y ∈ cubeOn S) :
    ∑ T ∈ S.powerset, χGen isUnif T x * χGen isUnif T y * μGen isUnif S y =
      if x = y then 1 else 0 := by
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    rw [cubeOn_empty, Finset.mem_singleton] at hx hy
    subst hx; subst hy
    simp [χGen, μGen]
  | insert a S ha ih =>
    have hsplit : ∀ (T : Finset (Fin n)), a ∉ T → ∀ (z : Fin n → Bool) (b : Bool),
        χGen isUnif (insert a T) (setBit a b z) = φ₁ (isUnif a) b * χGen isUnif T z ∧
        χGen isUnif T (setBit a b z) = χGen isUnif T z := by
      intro T haT z b
      constructor
      · rw [χGen, Finset.prod_insert haT, χGen]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hia : i ≠ a := fun h => haT (h ▸ hi)
          simp [setBit, hia]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hia : i ≠ a := fun h => haT (h ▸ hi)
        simp [setBit, hia]
    have hstep : ∀ (b₁ b₂ : Bool) {x0 y0 : Fin n → Bool},
        x0 ∈ cubeOn S → y0 ∈ cubeOn S →
        ∑ T ∈ (insert a S).powerset,
          χGen isUnif T (setBit a b₁ x0) * χGen isUnif T (setBit a b₂ y0) *
            μGen isUnif (insert a S) (setBit a b₂ y0) =
        if setBit a b₁ x0 = setBit a b₂ y0 then 1 else 0 := by
      intro b₁ b₂ x0 y0 hx0 hy0
      rw [sum_powerset_insert ha]
      have hterm : ∀ T ∈ S.powerset,
          (χGen isUnif T (setBit a b₁ x0) * χGen isUnif T (setBit a b₂ y0) * μGen isUnif (insert a S) (setBit a b₂ y0) +
           χGen isUnif (insert a T) (setBit a b₁ x0) * χGen isUnif (insert a T) (setBit a b₂ y0) * μGen isUnif (insert a S) (setBit a b₂ y0)) =
          ((1 + φ₁ (isUnif a) b₁ * φ₁ (isUnif a) b₂) * μ₁ (isUnif a) b₂) *
            (χGen isUnif T x0 * χGen isUnif T y0 * μGen isUnif S y0) := by
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rcases hsplit T haT x0 b₁ with ⟨hx1, hx2⟩
        rcases hsplit T haT y0 b₂ with ⟨hy1, hy2⟩
        rw [hx1, hx2, hy1, hy2, μGen_insert_setBit isUnif ha]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih hx0 hy0, one_add_φ₁_mul_μ₁]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [↓reduceIte, one_mul]
        by_cases h2 : x0 = y0
        · subst h2; simp
        · have hne : setBit a b₁ x0 ≠ setBit a b₁ y0 := fun h => h2 (setBit_injOn ha b₁ hx0 hy0 h)
          simp [h2, hne]
      · simp only [hb, ↓reduceIte, zero_mul]
        have hne : setBit a b₁ x0 ≠ setBit a b₂ y0 := by
          intro h; have := congrFun h a; simp [setBit] at this; exact hb this
        simp [hne]
    rw [cubeOn_insert ha, Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩ <;>
    rcases hy with hy | hy <;> rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    · exact hstep false false hx0 hy0
    · exact hstep false true hx0 hy0
    · exact hstep true false hx0 hy0
    · exact hstep true true hx0 hy0

lemma fourier_expansion {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    ∑ T ∈ S.powerset, fhat isUnif S f T * χGen isUnif T x = f x := by
  simp only [fhat, ipGen]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y ∈ cubeOn S,
      (∑ T ∈ S.powerset, μGen isUnif S y * f y * χGen isUnif T y * χGen isUnif T x) =
      f y * (∑ T ∈ S.powerset, χGen isUnif T x * χGen isUnif T y * μGen isUnif S y) := by
    intro y _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T _ => by ring)
  have h2 : ∀ y ∈ cubeOn S,
      f y * (∑ T ∈ S.powerset, χGen isUnif T x * χGen isUnif T y * μGen isUnif S y) =
      if y = x then f x else 0 := by
    intro y hy
    rw [χGen_kernel isUnif S hx hy]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl this, Finset.sum_congr rfl h2]
  simp [hx]

lemma parseval {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f g : (Fin n → Bool) → ℝ) :
    ipGen isUnif S f g = ∑ T ∈ S.powerset, fhat isUnif S f T * fhat isUnif S g T := by
  have h1 : ipGen isUnif S f g =
      ∑ x ∈ cubeOn S, μGen isUnif S x * (∑ T ∈ S.powerset, fhat isUnif S f T * χGen isUnif T x) * g x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [fourier_expansion isUnif S f hx]
  rw [h1]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  have : ∀ x ∈ cubeOn S, μGen isUnif S x * (fhat isUnif S f T * χGen isUnif T x) * g x =
      fhat isUnif S f T * (μGen isUnif S x * g x * χGen isUnif T x) := fun x _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  rfl

lemma edgeGen_χGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S) :
    edgeGen isUnif S (χGen isUnif T₁) (χGen isUnif T₂) =
      if T₁ = T₂ then (-(1/3 : ℝ)) ^ T₁.card else 0 := by
  induction S using Finset.induction_on generalizing T₁ T₂ with
  | empty =>
    rw [Finset.subset_empty] at hT₁ hT₂
    subst hT₁; subst hT₂
    simp [edgeGen, cubeOn_empty, wGen, χGen]
  | insert a S ha ih =>
    have hsplit : ∀ (T : Finset (Fin n)), ∀ (z : Fin n → Bool) (b : Bool),
        χGen isUnif T (setBit a b z) =
          (if a ∈ T then φ₁ (isUnif a) b else 1) * χGen isUnif (T.erase a) z := by
      intro T z b
      by_cases haT : a ∈ T
      · rw [if_pos haT, χGen, χGen, ← Finset.mul_prod_erase T _ haT]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          simp [setBit, (Finset.mem_erase.mp hi).1]
      · rw [if_neg haT, one_mul, Finset.erase_eq_of_notMem haT, χGen, χGen]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hia : i ≠ a := fun h => haT (h ▸ hi)
        simp [setBit, hia]
    have hT₁' : T₁.erase a ⊆ S := fun i hi =>
      (Finset.mem_insert.mp (hT₁ (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
    have hT₂' : T₂.erase a ⊆ S := fun i hi =>
      (Finset.mem_insert.mp (hT₂ (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
    rw [edgeGen, sum_cubeOn_insert ha]
    simp_rw [sum_cubeOn_insert ha, wGen_insert_setBit isUnif ha, hsplit T₁, hsplit T₂]
    have hsum : ∀ x0,
        (∑ y0 ∈ cubeOn S,
          (w₁ (isUnif a) false false * wGen isUnif S x0 y0 *
            ((if a ∈ T₁ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₁.erase a) x0) *
            ((if a ∈ T₂ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₂.erase a) y0) +
           w₁ (isUnif a) false true * wGen isUnif S x0 y0 *
            ((if a ∈ T₁ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₁.erase a) x0) *
            ((if a ∈ T₂ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₂.erase a) y0)) +
         ∑ y0 ∈ cubeOn S,
          (w₁ (isUnif a) true false * wGen isUnif S x0 y0 *
            ((if a ∈ T₁ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₁.erase a) x0) *
            ((if a ∈ T₂ then φ₁ (isUnif a) false else 1) * χGen isUnif (T₂.erase a) y0) +
           w₁ (isUnif a) true true * wGen isUnif S x0 y0 *
            ((if a ∈ T₁ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₁.erase a) x0) *
            ((if a ∈ T₂ then φ₁ (isUnif a) true else 1) * χGen isUnif (T₂.erase a) y0))) =
        (w₁ (isUnif a) false false * (if a ∈ T₁ then φ₁ (isUnif a) false else 1) * (if a ∈ T₂ then φ₁ (isUnif a) false else 1) +
         w₁ (isUnif a) false true * (if a ∈ T₁ then φ₁ (isUnif a) false else 1) * (if a ∈ T₂ then φ₁ (isUnif a) true else 1) +
         w₁ (isUnif a) true false * (if a ∈ T₁ then φ₁ (isUnif a) true else 1) * (if a ∈ T₂ then φ₁ (isUnif a) false else 1) +
         w₁ (isUnif a) true true * (if a ∈ T₁ then φ₁ (isUnif a) true else 1) * (if a ∈ T₂ then φ₁ (isUnif a) true else 1)) *
        (∑ y0 ∈ cubeOn S, wGen isUnif S x0 y0 * χGen isUnif (T₁.erase a) x0 * χGen isUnif (T₂.erase a) y0) := by
      intro x0
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y0 _ => by ring)
    simp_rw [hsum, ← Finset.mul_sum]
    have hih := ih hT₁' hT₂'
    simp only [edgeGen] at hih
    rw [hih]
    by_cases ha1 : a ∈ T₁ <;> by_cases ha2 : a ∈ T₂
    · simp only [ha1, ha2, ↓reduceIte]
      rw [φ₁_w₁_corr (isUnif a)]
      by_cases heq : T₁ = T₂
      · subst heq
        have hc : T₁.card = (T₁.erase a).card + 1 := (Finset.card_erase_add_one ha1).symm
        simp [hc, pow_succ']
      · have heq' : T₁.erase a ≠ T₂.erase a := fun h => heq (by rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, h])
        simp [heq, heq']
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have h0 : w₁ (isUnif a) false false * φ₁ (isUnif a) false + w₁ (isUnif a) false true * φ₁ (isUnif a) false +
          w₁ (isUnif a) true false * φ₁ (isUnif a) true + w₁ (isUnif a) true true * φ₁ (isUnif a) true = 0 := by
        have hm := φ₁_mean (isUnif a)
        have hwf := w₁_sum_right (isUnif a) false
        have hwt := w₁_sum_right (isUnif a) true
        calc
          w₁ (isUnif a) false false * φ₁ (isUnif a) false + w₁ (isUnif a) false true * φ₁ (isUnif a) false +
              w₁ (isUnif a) true false * φ₁ (isUnif a) true + w₁ (isUnif a) true true * φ₁ (isUnif a) true
            = (w₁ (isUnif a) false false + w₁ (isUnif a) false true) * φ₁ (isUnif a) false +
                (w₁ (isUnif a) true false + w₁ (isUnif a) true true) * φ₁ (isUnif a) true := by ring
          _ = μ₁ (isUnif a) false * φ₁ (isUnif a) false + μ₁ (isUnif a) true * φ₁ (isUnif a) true := by rw [hwf, hwt]
          _ = 0 := hm
      rw [h0, zero_mul]
      have hne : T₁ ≠ T₂ := fun h => ha2 (h ▸ ha1)
      simp [hne]
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have h0 : w₁ (isUnif a) false false * φ₁ (isUnif a) false + w₁ (isUnif a) false true * φ₁ (isUnif a) true +
          w₁ (isUnif a) true false * φ₁ (isUnif a) false + w₁ (isUnif a) true true * φ₁ (isUnif a) true = 0 := by
        have hm := φ₁_mean (isUnif a)
        have hwff := w₁_symm (isUnif a) false true
        have hwft := w₁_sum_right (isUnif a) false
        have hwt := w₁_sum_right (isUnif a) true
        calc
          w₁ (isUnif a) false false * φ₁ (isUnif a) false + w₁ (isUnif a) false true * φ₁ (isUnif a) true +
              w₁ (isUnif a) true false * φ₁ (isUnif a) false + w₁ (isUnif a) true true * φ₁ (isUnif a) true
            = (w₁ (isUnif a) false false + w₁ (isUnif a) false true) * φ₁ (isUnif a) false +
                (w₁ (isUnif a) true false + w₁ (isUnif a) true true) * φ₁ (isUnif a) true := by
              rw [hwff]; have := w₁_symm (isUnif a) true false; linarith
          _ = μ₁ (isUnif a) false * φ₁ (isUnif a) false + μ₁ (isUnif a) true * φ₁ (isUnif a) true := by rw [hwft, hwt]
          _ = 0 := hm
      rw [h0, zero_mul]
      have hne : T₁ ≠ T₂ := fun h => ha1 (h ▸ ha2)
      simp [hne]
    · simp only [ha1, ha2, ↓reduceIte, mul_one]
      have h1 : w₁ (isUnif a) false false + w₁ (isUnif a) false true +
          w₁ (isUnif a) true false + w₁ (isUnif a) true true = 1 := by
        linarith [w₁_sum_right (isUnif a) false, w₁_sum_right (isUnif a) true, μ₁_sum (isUnif a)]
      rw [h1, one_mul, Finset.erase_eq_of_notMem ha1, Finset.erase_eq_of_notMem ha2]

lemma edgeGen_fourier {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f g : (Fin n → Bool) → ℝ) :
    edgeGen isUnif S f g =
      ∑ T ∈ S.powerset, (-(1/3 : ℝ)) ^ T.card * fhat isUnif S f T * fhat isUnif S g T := by
  have h1 : edgeGen isUnif S f g =
      ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wGen isUnif S x y *
        (∑ T₁ ∈ S.powerset, fhat isUnif S f T₁ * χGen isUnif T₁ x) *
        (∑ T₂ ∈ S.powerset, fhat isUnif S g T₂ * χGen isUnif T₂ y) := by
    refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
    rw [fourier_expansion isUnif S f hx, fourier_expansion isUnif S g hy]
  have hswap : ∀ x y,
      wGen isUnif S x y *
        (∑ T₁ ∈ S.powerset, fhat isUnif S f T₁ * χGen isUnif T₁ x) *
        (∑ T₂ ∈ S.powerset, fhat isUnif S g T₂ * χGen isUnif T₂ y) =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
    intro x y
    calc
      wGen isUnif S x y *
          (∑ T₁ ∈ S.powerset, fhat isUnif S f T₁ * χGen isUnif T₁ x) *
          (∑ T₂ ∈ S.powerset, fhat isUnif S g T₂ * χGen isUnif T₂ y)
        = (∑ T₁ ∈ S.powerset, wGen isUnif S x y * (fhat isUnif S f T₁ * χGen isUnif T₁ x)) *
            (∑ T₂ ∈ S.powerset, fhat isUnif S g T₂ * χGen isUnif T₂ y) := by
          rw [Finset.mul_sum (a := wGen isUnif S x y)]
      _ = ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
            (wGen isUnif S x y * (fhat isUnif S f T₁ * χGen isUnif T₁ x)) *
            (fhat isUnif S g T₂ * χGen isUnif T₂ y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.mul_sum _ _ _)
      _ = ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
            fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.sum_congr rfl (fun T₂ _ => by ring))
  have hrearr : (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
      fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y)) =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset, fhat isUnif S f T₁ * fhat isUnif S g T₂ *
        edgeGen isUnif S (χGen isUnif T₁) (χGen isUnif T₂) := by
    calc
      ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y)
        = ∑ x ∈ cubeOn S, ∑ T₁ ∈ S.powerset, ∑ y ∈ cubeOn S, ∑ T₂ ∈ S.powerset,
            fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ T₁ ∈ S.powerset, ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, ∑ T₂ ∈ S.powerset,
            fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
          exact Finset.sum_comm
      _ = ∑ T₁ ∈ S.powerset, ∑ x ∈ cubeOn S, ∑ T₂ ∈ S.powerset, ∑ y ∈ cubeOn S,
            fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
      _ = ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset, ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S,
            fhat isUnif S f T₁ * fhat isUnif S g T₂ * (wGen isUnif S x y * χGen isUnif T₁ x * χGen isUnif T₂ y) := by
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.sum_comm)
      _ = ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset, fhat isUnif S f T₁ * fhat isUnif S g T₂ *
            edgeGen isUnif S (χGen isUnif T₁) (χGen isUnif T₂) := by
          refine Finset.sum_congr rfl (fun T₁ _ => Finset.sum_congr rfl (fun T₂ _ => ?_))
          simp [edgeGen, Finset.mul_sum, mul_assoc]
  rw [h1]
  simp_rw [hswap]
  rw [hrearr]
  refine Finset.sum_congr rfl (fun T₁ hT₁ => ?_)
  have hT₁' : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hinner : ∀ T₂ ∈ S.powerset,
      fhat isUnif S f T₁ * fhat isUnif S g T₂ * edgeGen isUnif S (χGen isUnif T₁) (χGen isUnif T₂) =
      if T₂ = T₁ then (-(1/3 : ℝ)) ^ T₁.card * fhat isUnif S f T₁ * fhat isUnif S g T₁ else 0 := by
    intro T₂ hT₂
    rw [edgeGen_χGen isUnif S hT₁' (Finset.mem_powerset.mp hT₂)]
    by_cases h : T₁ = T₂
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hinner]
  simp [hT₁]

lemma kNGen_nonneg {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (x y : Fin n → Bool) :
    0 ≤ kNGen isUnif S η x y :=
  Finset.prod_nonneg (fun _ _ => n₁_nonneg h0 h1 _ _ _)

lemma kNGen_sum_right {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    (x : Fin n → Bool) :
    ∑ y ∈ cubeOn S, kNGen isUnif S η x y = 1 := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [cubeOn_empty, kNGen]
  | insert a S ha ih =>
    rw [sum_cubeOn_insert ha]
    have hfac : ∀ y0,
        kNGen isUnif (insert a S) η x (setBit a false y0) +
        kNGen isUnif (insert a S) η x (setBit a true y0) =
        (n₁ (isUnif a) η (x a) false + n₁ (isUnif a) η (x a) true) * kNGen isUnif S η x y0 := by
      intro y0
      have hsub : ∀ b, kNGen isUnif (insert a S) η x (setBit a b y0) =
          n₁ (isUnif a) η (x a) b * kNGen isUnif S η x y0 := by
        intro b
        rw [kNGen, Finset.prod_insert ha, kNGen]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [setBit, hia]
      rw [hsub false, hsub true]
      ring
    simp_rw [hfac, n₁_sum_right, one_mul, ih]

lemma NGen_bounds {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ y ∈ cubeOn S, 0 ≤ f y ∧ f y ≤ 1) (x : Fin n → Bool) :
    0 ≤ NGen isUnif S η f x ∧ NGen isUnif S η f x ≤ 1 := by
  constructor
  · refine Finset.sum_nonneg (fun y hy => ?_)
    exact mul_nonneg (kNGen_nonneg isUnif S h0 h1 x y) (hf y hy).1
  · calc
      ∑ y ∈ cubeOn S, kNGen isUnif S η x y * f y
        ≤ ∑ y ∈ cubeOn S, kNGen isUnif S η x y * 1 := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          exact mul_le_mul_of_nonneg_left (hf y hy).2 (kNGen_nonneg isUnif S h0 h1 x y)
      _ = 1 := by simp [kNGen_sum_right]

lemma μGen_mul_kNGen_symm {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    (x y : Fin n → Bool) :
    μGen isUnif S x * kNGen isUnif S η x y = μGen isUnif S y * kNGen isUnif S η y x := by
  simp only [μGen, kNGen, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => μ₁_mul_n₁_symm (isUnif i) η (x i) (y i))

lemma NGen_symm {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    (f g : (Fin n → Bool) → ℝ) :
    ipGen isUnif S f (NGen isUnif S η g) = ipGen isUnif S (NGen isUnif S η f) g := by
  simp only [ipGen, NGen, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  have hsym := μGen_mul_kNGen_symm isUnif S η x y
  calc
    μGen isUnif S x * f x * (kNGen isUnif S η x y * g y)
      = (μGen isUnif S x * kNGen isUnif S η x y) * f x * g y := by ring
    _ = (μGen isUnif S y * kNGen isUnif S η y x) * f x * g y := by rw [hsym]
    _ = μGen isUnif S y * (kNGen isUnif S η y x * f x) * g y := by ring

lemma NGen_χGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    {T : Finset (Fin n)} (hT : T ⊆ S) (x : Fin n → Bool) :
    NGen isUnif S η (χGen isUnif T) x = η ^ T.card * χGen isUnif T x := by
  induction S using Finset.induction_on generalizing T x with
  | empty =>
    rw [Finset.subset_empty] at hT; subst hT
    simp [NGen, cubeOn_empty, kNGen, χGen]
  | insert a S ha ih =>
    have hsplit : ∀ z b, χGen isUnif T (setBit a b z) =
        (if a ∈ T then φ₁ (isUnif a) b else 1) * χGen isUnif (T.erase a) z := by
      intro z b
      by_cases haT : a ∈ T
      · rw [if_pos haT, χGen, χGen, ← Finset.mul_prod_erase T _ haT]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          simp [setBit, (Finset.mem_erase.mp hi).1]
      · rw [if_neg haT, one_mul, Finset.erase_eq_of_notMem haT, χGen, χGen]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have hia : i ≠ a := fun h => haT (h ▸ hi)
        simp [setBit, hia]
    have hT' : T.erase a ⊆ S := fun i hi =>
      (Finset.mem_insert.mp (hT (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
    rw [NGen, sum_cubeOn_insert ha]
    have hsub : ∀ b y0, kNGen isUnif (insert a S) η x (setBit a b y0) =
        n₁ (isUnif a) η (x a) b * kNGen isUnif S η x y0 := by
      intro b y0
      rw [kNGen, Finset.prod_insert ha, kNGen]
      congr 1
      · simp [setBit]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [setBit, hia]
    simp_rw [hsub, hsplit]
    have hfac : ∀ y0,
        (n₁ (isUnif a) η (x a) false * kNGen isUnif S η x y0 *
          ((if a ∈ T then φ₁ (isUnif a) false else 1) * χGen isUnif (T.erase a) y0) +
         n₁ (isUnif a) η (x a) true * kNGen isUnif S η x y0 *
          ((if a ∈ T then φ₁ (isUnif a) true else 1) * χGen isUnif (T.erase a) y0)) =
        (n₁ (isUnif a) η (x a) false * (if a ∈ T then φ₁ (isUnif a) false else 1) +
         n₁ (isUnif a) η (x a) true * (if a ∈ T then φ₁ (isUnif a) true else 1)) *
        (kNGen isUnif S η x y0 * χGen isUnif (T.erase a) y0) := fun y0 => by ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hih := ih hT' x
    simp only [NGen] at hih
    rw [hih]
    by_cases haT : a ∈ T
    · simp only [haT, ↓reduceIte]
      rw [n₁_φ₁]
      have hcard : T.card = (T.erase a).card + 1 := (Finset.card_erase_add_one haT).symm
      rw [hcard, pow_succ']
      have hχ : χGen isUnif T x = φ₁ (isUnif a) (x a) * χGen isUnif (T.erase a) x := by
        rw [χGen, ← Finset.mul_prod_erase T _ haT, χGen]
      rw [hχ]; ring
    · simp only [haT, ↓reduceIte, mul_one]
      rw [n₁_sum_right, one_mul, Finset.erase_eq_of_notMem haT]

lemma fhat_NGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    (f : (Fin n → Bool) → ℝ) {T : Finset (Fin n)} (hT : T ⊆ S) :
    fhat isUnif S (NGen isUnif S η f) T = η ^ T.card * fhat isUnif S f T := by
  rw [fhat, ← NGen_symm]
  simp only [ipGen]
  rw [Finset.sum_congr rfl (fun x _ => by rw [NGen_χGen isUnif S η hT x])]
  simp only [fhat, ipGen, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma EGen_NGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (η : ℝ)
    (f : (Fin n → Bool) → ℝ) :
    EGen isUnif S (NGen isUnif S η f) = EGen isUnif S f := by
  have h0 : (∅ : Finset (Fin n)) ⊆ S := Finset.empty_subset S
  have h := fhat_NGen isUnif S η f h0
  simpa [fhat, ipGen, EGen, χGen] using h

lemma sum_InfGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    ∑ i ∈ S, InfGen isUnif S i f = ∑ T ∈ S.powerset, (T.card : ℝ) * (fhat isUnif S f T)^2 := by
  simp only [InfGen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hT' : T ⊆ S := Finset.mem_powerset.mp hT
  have : ∑ i ∈ S, (if i ∈ T then (fhat isUnif S f T) ^ 2 else 0) =
      ((S.filter (· ∈ T)).card : ℝ) * (fhat isUnif S f T) ^ 2 := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    simp [Finset.filter_mem_eq_inter]
  rw [this, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT']

lemma nat_mul_pow_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    (m : ℝ) * x ^ m ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ hpos]
  cases m with
  | zero => simp
  | succ k =>
    have hsum : ∑ j ∈ Finset.range (k + 1), x ^ j ≥ ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) := by
      have h1 : ∀ j ∈ Finset.range (k + 1), x ^ (k + 1) ≤ x ^ j := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact pow_le_pow_of_le_one hx0 hx1.le (Nat.le_succ_of_le hjk)
      have h2 := Finset.sum_le_sum h1
      simpa using h2
    have hgeom : (∑ j ∈ Finset.range (k + 1), x ^ j) * (1 - x) = 1 - x ^ (k + 1) :=
      geom_sum_mul_neg x (k + 1)
    nlinarith [pow_nonneg hx0 (k + 1)]

lemma sum_InfGen_NGen {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η < 1) (f : (Fin n → Bool) → ℝ) :
    ∑ i ∈ S, InfGen isUnif S i (NGen isUnif S η f) ≤ (1 - η ^ 2)⁻¹ * ipGen isUnif S f f := by
  rw [sum_InfGen, parseval]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun T hT => ?_)
  have hT' : T ⊆ S := Finset.mem_powerset.mp hT
  rw [fhat_NGen isUnif S η f hT']
  have hmul : (T.card : ℝ) * (η ^ T.card * fhat isUnif S f T) ^ 2 =
      ((T.card : ℝ) * (η ^ 2) ^ T.card) * (fhat isUnif S f T * fhat isUnif S f T) := by
    ring
  rw [hmul]
  have hx0 : 0 ≤ η ^ 2 := sq_nonneg η
  have hx1 : η ^ 2 < 1 := by nlinarith
  exact mul_le_mul_of_nonneg_right (nat_mul_pow_le_inv_one_sub hx0 hx1 T.card) (mul_self_nonneg _)

lemma InfGen_NGen_le {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    InfGen isUnif S i (NGen isUnif S η f) ≤ InfGen isUnif S i f := by
  simp only [InfGen]
  refine Finset.sum_le_sum (fun T hT => ?_)
  split_ifs
  · rw [fhat_NGen isUnif S η f (Finset.mem_powerset.mp hT), mul_pow]
    have hpow : (η ^ T.card) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
    calc
      (η ^ T.card) ^ 2 * (fhat isUnif S f T) ^ 2 ≤ 1 * (fhat isUnif S f T) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (fhat isUnif S f T) ^ 2 := one_mul _
  · exact le_rfl

lemma one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - x ^ m ≤ (m : ℝ) * (1 - x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by ring
    have h2 : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
    rw [h1]
    push_cast
    nlinarith [sub_nonneg.mpr hx1]

lemma edgeGen_NGen_diff {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (K₀ : ℕ) (f₁ f₂ : (Fin n → Bool) → ℝ)
    (hf₁ : ∀ x ∈ cubeOn S, 0 ≤ f₁ x ∧ f₁ x ≤ 1)
    (hf₂ : ∀ x ∈ cubeOn S, 0 ≤ f₂ x ∧ f₂ x ≤ 1) :
    |edgeGen isUnif S f₁ f₂ - edgeGen isUnif S (NGen isUnif S η f₁) (NGen isUnif S η f₂)| ≤
      2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by
  rw [edgeGen_fourier, edgeGen_fourier, ← Finset.sum_sub_distrib]
  have hterm : ∀ T ∈ S.powerset,
      (-(1 / 3 : ℝ)) ^ T.card * fhat isUnif S f₁ T * fhat isUnif S f₂ T -
        (-(1 / 3 : ℝ)) ^ T.card * fhat isUnif S (NGen isUnif S η f₁) T *
          fhat isUnif S (NGen isUnif S η f₂) T =
      (-(1 / 3 : ℝ)) ^ T.card * (1 - η ^ (2 * T.card)) *
        (fhat isUnif S f₁ T * fhat isUnif S f₂ T) := by
    intro T hT
    have hT' := Finset.mem_powerset.mp hT
    rw [fhat_NGen isUnif S η f₁ hT', fhat_NGen isUnif S η f₂ hT', two_mul, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm]
  have habs_coeff : ∀ T : Finset (Fin n),
      |(-(1 / 3 : ℝ)) ^ T.card * (1 - η ^ (2 * T.card))| ≤
        2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by
    intro T
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hη2 : 0 ≤ η ^ (2 * T.card) ∧ η ^ (2 * T.card) ≤ 1 :=
      ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩
    have h1η : 0 ≤ 1 - η ^ (2 * T.card) := sub_nonneg.mpr hη2.2
    rw [abs_of_nonneg h1η]
    by_cases hle : T.card ≤ K₀
    · have ha : (1 / 3 : ℝ) ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb : 1 - η ^ (2 * T.card) ≤ (2 * T.card : ℕ) * (1 - η) := one_sub_pow_le h0 h1 (2 * T.card)
      have hc : ((2 * T.card : ℕ) : ℝ) * (1 - η) ≤ 2 * (K₀ : ℝ) * (1 - η) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 hle) (sub_nonneg.mpr h1)
      have hpos : 0 ≤ (1 / 3 : ℝ) ^ K₀ := pow_nonneg (by norm_num) _
      calc
        (1 / 3 : ℝ) ^ T.card * (1 - η ^ (2 * T.card)) ≤ 1 * (2 * (K₀ : ℝ) * (1 - η)) :=
          mul_le_mul ha (hb.trans hc) h1η (by norm_num)
        _ ≤ 2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by linarith
    · have hgt : K₀ ≤ T.card := Nat.le_of_not_ge hle
      have ha : (1 / 3 : ℝ) ^ T.card ≤ (1 / 3 : ℝ) ^ K₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      have hb : 1 - η ^ (2 * T.card) ≤ 1 := by linarith [hη2.1]
      have hpos : 0 ≤ 2 * (K₀ : ℝ) * (1 - η) := by
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sub_nonneg.mpr h1)
      calc
        (1 / 3 : ℝ) ^ T.card * (1 - η ^ (2 * T.card)) ≤ (1 / 3 : ℝ) ^ K₀ * 1 :=
          mul_le_mul ha hb h1η (pow_nonneg (by norm_num) _)
        _ ≤ 2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by linarith
  have hcs : ∑ T ∈ S.powerset, |fhat isUnif S f₁ T * fhat isUnif S f₂ T| ≤ 1 := by
    have hsq : (∑ T ∈ S.powerset, |fhat isUnif S f₁ T * fhat isUnif S f₂ T|) ^ 2 ≤
        (∑ T ∈ S.powerset, (fhat isUnif S f₁ T) ^ 2) *
          (∑ T ∈ S.powerset, (fhat isUnif S f₂ T) ^ 2) := by
      have h1 : ∀ T, |fhat isUnif S f₁ T * fhat isUnif S f₂ T| =
          |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T| := fun T => abs_mul _ _
      simp_rw [h1]
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq S.powerset
        (fun T => |fhat isUnif S f₁ T|) (fun T => |fhat isUnif S f₂ T|)
    have hn1 : ∑ T ∈ S.powerset, (fhat isUnif S f₁ T) ^ 2 ≤ 1 := by
      have hp := parseval isUnif S f₁ f₁
      simp_rw [sq, ← hp]
      calc
        ipGen isUnif S f₁ f₁ = ∑ x ∈ cubeOn S, μGen isUnif S x * f₁ x * f₁ x := rfl
        _ ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * 1 * 1 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have h01 := hf₁ x hx
          have hsqf : f₁ x * f₁ x ≤ 1 := mul_le_one₀ h01.2 h01.1 h01.2
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa using hsqf) (μGen_nonneg isUnif S x)
        _ = 1 := by simp [μGen_sum_one]
    have hn2 : ∑ T ∈ S.powerset, (fhat isUnif S f₂ T) ^ 2 ≤ 1 := by
      have hp := parseval isUnif S f₂ f₂
      simp_rw [sq, ← hp]
      calc
        ipGen isUnif S f₂ f₂ = ∑ x ∈ cubeOn S, μGen isUnif S x * f₂ x * f₂ x := rfl
        _ ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * 1 * 1 := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have h01 := hf₂ x hx
          have hsqf : f₂ x * f₂ x ≤ 1 := mul_le_one₀ h01.2 h01.1 h01.2
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa using hsqf) (μGen_nonneg isUnif S x)
        _ = 1 := by simp [μGen_sum_one]
    have hpos1 : 0 ≤ ∑ T ∈ S.powerset, (fhat isUnif S f₁ T) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq1 : (∑ T ∈ S.powerset, |fhat isUnif S f₁ T * fhat isUnif S f₂ T|) ^ 2 ≤ 1 ^ 2 :=
      hsq.trans (by nlinarith)
    exact (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)).mp hsq1
  calc
    |∑ T ∈ S.powerset, (-(1 / 3 : ℝ)) ^ T.card * (1 - η ^ (2 * T.card)) *
        (fhat isUnif S f₁ T * fhat isUnif S f₂ T)|
      ≤ ∑ T ∈ S.powerset, |(-(1 / 3 : ℝ)) ^ T.card * (1 - η ^ (2 * T.card)) *
          (fhat isUnif S f₁ T * fhat isUnif S f₂ T)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ S.powerset, |(-(1 / 3 : ℝ)) ^ T.card * (1 - η ^ (2 * T.card))| *
          |fhat isUnif S f₁ T * fhat isUnif S f₂ T| := by
        refine Finset.sum_congr rfl (fun T _ => abs_mul _ _)
    _ ≤ ∑ T ∈ S.powerset, (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀) *
          |fhat isUnif S f₁ T * fhat isUnif S f₂ T| := by
        refine Finset.sum_le_sum (fun T _ => mul_le_mul_of_nonneg_right (habs_coeff T) (abs_nonneg _))
    _ = (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀) *
          ∑ T ∈ S.powerset, |fhat isUnif S f₁ T * fhat isUnif S f₂ T| := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀) * 1 := by
        refine mul_le_mul_of_nonneg_left hcs ?_
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sub_nonneg.mpr h1))
          (pow_nonneg (by norm_num) _)
    _ = 2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := mul_one _

lemma merge_insert_setBit' {n : ℕ} {S₁ : Finset (Fin n)} {a : Fin n}
    (b : Bool) (w x : Fin n → Bool) :
    merge (insert a S₁) (setBit a b w) x = setBit a b (merge S₁ w x) := by
  ext i
  by_cases hia : i = a
  · subst hia; simp [merge, setBit]
  · simp [merge, setBit, hia]

lemma sum_cubeOn_union {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    (F : (Fin n → Bool) → ℝ) :
    ∑ z ∈ cubeOn (S₁ ∪ S₂), F z =
      ∑ w ∈ cubeOn S₁, ∑ x ∈ cubeOn S₂, F (merge S₁ w x) := by
  induction S₁ using Finset.induction_on generalizing F with
  | empty =>
    have hm : ∀ x : Fin n → Bool, merge (∅ : Finset (Fin n)) (fun _ => false) x = x := by
      intro x; ext i; simp [merge]
    simp [cubeOn_empty, hm]
  | insert a S₁ ha1 ih =>
    have ha2 : a ∉ S₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a S₁)
    have hdisj' : Disjoint S₁ S₂ := Finset.disjoint_of_subset_left (Finset.subset_insert a S₁) hdisj
    have ha12 : a ∉ S₁ ∪ S₂ := by simp [Finset.mem_union, ha1, ha2]
    rw [Finset.insert_union, sum_cubeOn_insert ha12, sum_cubeOn_insert ha1]
    simp_rw [Finset.sum_add_distrib]
    have hfalse : ∑ z ∈ cubeOn (S₁ ∪ S₂), F (setBit a false z) =
        ∑ w ∈ cubeOn S₁, ∑ x ∈ cubeOn S₂, F (merge (insert a S₁) (setBit a false w) x) := by
      rw [ih hdisj' (fun z => F (setBit a false z))]
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
      rw [merge_insert_setBit']
    have htrue : ∑ z ∈ cubeOn (S₁ ∪ S₂), F (setBit a true z) =
        ∑ w ∈ cubeOn S₁, ∑ x ∈ cubeOn S₂, F (merge (insert a S₁) (setBit a true w) x) := by
      rw [ih hdisj' (fun z => F (setBit a true z))]
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
      rw [merge_insert_setBit']
    rw [hfalse, htrue, ← Finset.sum_add_distrib]

lemma sum_cubeOn_split {n : ℕ} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (F : (Fin n → Bool) → ℝ) :
    ∑ z ∈ cubeOn S, F z =
      ∑ w ∈ cubeOn J, ∑ x ∈ cubeOn (S \ J), F (merge J w x) := by
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  nth_rw 1 [← hunion]
  exact sum_cubeOn_union disjoint_sdiff_self_right F

lemma μGen_union {n : ℕ} (isUnif : Fin n → Bool) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (w x : Fin n → Bool) :
    μGen isUnif (S₁ ∪ S₂) (merge S₁ w x) = μGen isUnif S₁ w * μGen isUnif S₂ x := by
  rw [μGen, Finset.prod_union hdisj, μGen, μGen]
  congr 1
  · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
    simp [merge, hi1]

lemma wGen_union {n : ℕ} (isUnif : Fin n → Bool) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (w₁ w₂ x₁ x₂ : Fin n → Bool) :
    wGen isUnif (S₁ ∪ S₂) (merge S₁ w₁ x₁) (merge S₁ w₂ x₂) =
      wGen isUnif S₁ w₁ w₂ * wGen isUnif S₂ x₁ x₂ := by
  rw [wGen, Finset.prod_union hdisj, wGen, wGen]
  congr 1
  · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
    simp [merge, hi1]

lemma kNGen_union {n : ℕ} (isUnif : Fin n → Bool) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (η : ℝ) (w₁ w₂ x₁ x₂ : Fin n → Bool) :
    kNGen isUnif (S₁ ∪ S₂) η (merge S₁ w₁ x₁) (merge S₁ w₂ x₂) =
      kNGen isUnif S₁ η w₁ w₂ * kNGen isUnif S₂ η x₁ x₂ := by
  rw [kNGen, Finset.prod_union hdisj, kNGen, kNGen]
  congr 1
  · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
    simp [merge, hi1]

lemma EGen_split {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) :
    EGen isUnif S f =
      EGen isUnif J (fun w => EGen isUnif (S \ J) (fun x => f (merge J w x))) := by
  simp only [EGen]
  rw [sum_cubeOn_split hJS]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  have hμ := μGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w x
  rw [hunion] at hμ
  rw [hμ]; ring

lemma edgeGen_split {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f g : (Fin n → Bool) → ℝ) :
    edgeGen isUnif S f g =
      ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
        edgeGen isUnif (S \ J) (fun x => f (merge J w₁ x)) (fun y => g (merge J w₂ y)) := by
  simp only [edgeGen]
  rw [sum_cubeOn_split hJS]
  simp_rw [sum_cubeOn_split hJS]
  have h1 : ∀ w₁ ∈ cubeOn J,
      (∑ x ∈ cubeOn (S \ J), ∑ w₂ ∈ cubeOn J, ∑ y ∈ cubeOn (S \ J),
        wGen isUnif S (merge J w₁ x) (merge J w₂ y) * f (merge J w₁ x) * g (merge J w₂ y)) =
      ∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
        ∑ x ∈ cubeOn (S \ J), ∑ y ∈ cubeOn (S \ J),
          wGen isUnif (S \ J) x y * f (merge J w₁ x) * g (merge J w₂ y) := by
    intro w₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w₂ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hw := wGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w₁ w₂ x y
    rw [Finset.union_sdiff_of_subset hJS] at hw
    rw [hw]; ring
  exact Finset.sum_congr rfl h1

lemma EGen_NGen_restrict {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (η : ℝ) (f : (Fin n → Bool) → ℝ) (w : Fin n → Bool) :
    EGen isUnif (S \ J) (fun x => NGen isUnif S η f (merge J w x)) =
      NGen isUnif J η (fun w' => EGen isUnif (S \ J) (fun x => f (merge J w' x))) w := by
  simp only [EGen, NGen]
  simp_rw [sum_cubeOn_split hJS]
  have hdisj : Disjoint J (S \ J) := disjoint_sdiff_self_right
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  have hswap : ∀ x ∈ cubeOn (S \ J),
      μGen isUnif (S \ J) x * ∑ w' ∈ cubeOn J, ∑ y ∈ cubeOn (S \ J),
        kNGen isUnif S η (merge J w x) (merge J w' y) * f (merge J w' y) =
      ∑ w' ∈ cubeOn J, ∑ y ∈ cubeOn (S \ J),
        kNGen isUnif J η w w' * (μGen isUnif (S \ J) x * kNGen isUnif (S \ J) η x y) * f (merge J w' y) := by
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hk := kNGen_union isUnif hdisj η w w' x y
    rw [hunion] at hk
    rw [hk]; ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w' _ => ?_)
  rw [Finset.sum_comm]
  have hinner : ∑ y ∈ cubeOn (S \ J), ∑ x ∈ cubeOn (S \ J),
      kNGen isUnif J η w w' * (μGen isUnif (S \ J) x * kNGen isUnif (S \ J) η x y) * f (merge J w' y) =
      kNGen isUnif J η w w' * ∑ y ∈ cubeOn (S \ J), μGen isUnif (S \ J) y * f (merge J w' y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hsym : ∀ x ∈ cubeOn (S \ J),
        kNGen isUnif J η w w' * (μGen isUnif (S \ J) x * kNGen isUnif (S \ J) η x y) * f (merge J w' y) =
        (kNGen isUnif J η w w' * μGen isUnif (S \ J) y * f (merge J w' y)) *
          kNGen isUnif (S \ J) η y x := by
      intro x _
      have hs := μGen_mul_kNGen_symm isUnif (S \ J) η x y
      calc
        kNGen isUnif J η w w' * (μGen isUnif (S \ J) x * kNGen isUnif (S \ J) η x y) * f (merge J w' y)
          = kNGen isUnif J η w w' * (μGen isUnif (S \ J) y * kNGen isUnif (S \ J) η y x) * f (merge J w' y) := by rw [hs]
        _ = (kNGen isUnif J η w w' * μGen isUnif (S \ J) y * f (merge J w' y)) * kNGen isUnif (S \ J) η y x := by ring
    rw [Finset.sum_congr rfl hsym, ← Finset.mul_sum, kNGen_sum_right, mul_one]
    ring
  exact hinner

lemma χGen_union_merge {n : ℕ} (isUnif : Fin n → Bool) {J : Finset (Fin n)}
    {T₁ T₂ : Finset (Fin n)} (hT₁ : T₁ ⊆ J) (hT₂ : Disjoint T₂ J) (w x : Fin n → Bool) :
    χGen isUnif (T₁ ∪ T₂) (merge J w x) = χGen isUnif T₁ w * χGen isUnif T₂ x := by
  have hdisjT : Disjoint T₁ T₂ := Finset.disjoint_of_subset_left hT₁ hT₂.symm
  rw [χGen, Finset.prod_union hdisjT, χGen, χGen]
  congr 1
  · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hT₁ hi])
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hiJ : i ∉ J := Finset.disjoint_left.mp hT₂ hi
    simp [merge, hiJ]

lemma EGen_InfGen_split {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {i : Fin n} (hi : i ∈ S \ J) (f : (Fin n → Bool) → ℝ) :
    EGen isUnif J (fun w => InfGen isUnif (S \ J) i (fun x => f (merge J w x))) =
      InfGen isUnif S i f := by
  simp only [InfGen, EGen]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ T₂ ∈ (S \ J).powerset,
      (∑ w ∈ cubeOn J, μGen isUnif J w *
        if i ∈ T₂ then (fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) ^ 2 else 0) =
      if i ∈ T₂ then ∑ T₁ ∈ J.powerset, (fhat isUnif S f (T₁ ∪ T₂)) ^ 2 else 0 := by
    intro T₂ hT₂
    by_cases hi2 : i ∈ T₂
    · simp only [hi2, ↓reduceIte]
      have hT₂' := Finset.mem_powerset.mp hT₂
      have hT₂_disj : Disjoint T₂ J := Finset.disjoint_of_subset_left hT₂' disjoint_sdiff_self_left
      have hpow : ∀ (T₁ : Finset (Fin n)), T₁ ∈ J.powerset →
          fhat isUnif S f (T₁ ∪ T₂) =
            fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ := by
        intro T₁ hT₁
        have hT₁J : T₁ ⊆ J := Finset.mem_powerset.mp hT₁
        simp only [fhat, ipGen]
        rw [sum_cubeOn_split hJS]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
        have hμ := μGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w x
        rw [Finset.union_sdiff_of_subset hJS] at hμ
        rw [hμ, χGen_union_merge isUnif hT₁J hT₂_disj]
        ring
      have hpowsq : ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2 =
          ∑ T₁ ∈ J.powerset,
            fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ ^ 2 :=
        Finset.sum_congr rfl (fun T₁ hT₁ => by rw [hpow T₁ hT₁])
      have hp := parseval isUnif J
        (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂)
        (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂)
      simp only [ipGen] at hp
      calc
        ∑ w ∈ cubeOn J, μGen isUnif J w * fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ ^ 2
          = ∑ w ∈ cubeOn J, μGen isUnif J w *
              fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ *
              fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ := by
            refine Finset.sum_congr rfl (fun w _ => by ring)
        _ = ∑ T₁ ∈ J.powerset,
              fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ *
              fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ := hp
        _ = ∑ T₁ ∈ J.powerset,
              fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ ^ 2 := by
            refine Finset.sum_congr rfl (fun T₁ _ => (sq _).symm)
        _ = ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2 := hpowsq.symm
    · simp only [hi2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hterm]
  have hbi : ∑ T₂ ∈ (S \ J).powerset, (if i ∈ T₂ then ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2 else 0) =
      ∑ T ∈ S.powerset, if i ∈ T then fhat isUnif S f T ^ 2 else 0 := by
    have hsplit_sum : ∀ F : Finset (Fin n) → ℝ,
        ∑ T ∈ S.powerset, F T =
          ∑ T₂ ∈ (S \ J).powerset, ∑ T₁ ∈ J.powerset, F (T₁ ∪ T₂) := by
      intro F
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.2 ∪ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp2, hp1⟩
        rw [Finset.mem_powerset] at hp1 hp2 ⊢
        exact Finset.union_subset (hp1.trans hJS) (hp2.trans Finset.sdiff_subset)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hp1_rest, hp1_J⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hp2_rest, hp2_J⟩
        rw [Finset.mem_powerset] at hp1_rest hp1_J hp2_rest hp2_J
        ext1
        · ext x
          have hx : x ∈ p₁.2 ∪ p₁.1 ↔ x ∈ p₂.2 ∪ p₂.1 := by rw [heq]
          by_cases hxJ : x ∈ J
          · exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (hp1_rest h)).2 hxJ),
                   fun h => False.elim ((Finset.mem_sdiff.mp (hp2_rest h)).2 hxJ)⟩
          · have h1 : x ∉ p₁.2 := fun h => hxJ (hp1_J h)
            have h2 : x ∉ p₂.2 := fun h => hxJ (hp2_J h)
            simp only [Finset.mem_union, h1, h2, false_or] at hx
            exact hx
        · ext x
          have hx : x ∈ p₁.2 ∪ p₁.1 ↔ x ∈ p₂.2 ∪ p₂.1 := by rw [heq]
          by_cases hxJ : x ∈ J
          · have h1 : x ∉ p₁.1 := fun h => (Finset.mem_sdiff.mp (hp1_rest h)).2 hxJ
            have h2 : x ∉ p₂.1 := fun h => (Finset.mem_sdiff.mp (hp2_rest h)).2 hxJ
            simp only [Finset.mem_union, h1, h2, or_false] at hx
            exact hx
          · exact ⟨fun h => False.elim (hxJ (hp1_J h)), fun h => False.elim (hxJ (hp2_J h))⟩
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨⟨T \ J, T ∩ J⟩, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          (fun x hx => Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩),
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · intro p _
        rfl
    rw [hsplit_sum (fun T => if i ∈ T then fhat isUnif S f T ^ 2 else 0)]
    refine Finset.sum_congr rfl (fun T₂ hT₂ => ?_)
    have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
    by_cases hi2 : i ∈ T₂
    · simp only [hi2, ↓reduceIte]
      refine Finset.sum_congr rfl (fun T₁ _ => ?_)
      simp [Finset.mem_union, hi2]
    · simp only [hi2, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero (fun T₁ hT₁ => ?_)
      have hi1 : i ∉ T₁ := fun h => hiJ (Finset.mem_powerset.mp hT₁ h)
      simp [Finset.mem_union, hi1, hi2]
  exact hbi

noncomputable def avgOver {n : ℕ} (isUnif : Fin n → Bool) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun z => EGen isUnif J (fun w => f (merge J w z))

lemma avgOver_bounds {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ z ∈ cubeOn S, 0 ≤ f z ∧ f z ≤ 1)
    {z : Fin n → Bool} (hz : z ∈ cubeOn S) :
    0 ≤ avgOver isUnif J f z ∧ avgOver isUnif J f z ≤ 1 := by
  have hmem : ∀ w ∈ cubeOn J, merge J w z ∈ cubeOn S := by
    intro w hw
    rw [mem_cubeOn]
    intro i hi
    by_cases hiJ : i ∈ J
    · exact absurd (hJS hiJ) hi
    · simp [merge, hiJ, mem_cubeOn.mp hz i hi]
  simp only [avgOver, EGen]
  constructor
  · refine Finset.sum_nonneg (fun w hw => mul_nonneg (μGen_nonneg isUnif J w) (hf _ (hmem w hw)).1)
  · calc
      ∑ w ∈ cubeOn J, μGen isUnif J w * f (merge J w z)
        ≤ ∑ w ∈ cubeOn J, μGen isUnif J w * 1 := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          exact mul_le_mul_of_nonneg_left (hf _ (hmem w hw)).2 (μGen_nonneg isUnif J w)
      _ = 1 := by simp [μGen_sum_one]

lemma avgOver_merge {n : ℕ} (isUnif : Fin n → Bool) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) (w x : Fin n → Bool) :
    avgOver isUnif J f (merge J w x) = avgOver isUnif J f x := by
  simp only [avgOver, EGen]
  refine Finset.sum_congr rfl (fun w' _ => ?_)
  have hm : merge J w' (merge J w x) = merge J w' x := by
    ext i; by_cases hi : i ∈ J <;> simp [merge, hi]
  rw [hm]

lemma fhat_avgOver {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) {T : Finset (Fin n)} (_hT : T ⊆ S) :
    fhat isUnif S (avgOver isUnif J f) T =
      if Disjoint T J then fhat isUnif S f T else 0 := by
  simp only [fhat, ipGen]
  rw [sum_cubeOn_split hJS]
  have hT_split : T = (T ∩ J) ∪ (T \ J) := by ext y; simp; tauto
  have hTJ_sub : T ∩ J ⊆ J := Finset.inter_subset_right
  have hT_rest_disj : Disjoint (T \ J) J := disjoint_sdiff_self_left
  have hinner : ∀ w ∈ cubeOn J,
      (∑ x ∈ cubeOn (S \ J), μGen isUnif S (merge J w x) *
        avgOver isUnif J f (merge J w x) * χGen isUnif T (merge J w x)) =
      (μGen isUnif J w * χGen isUnif (T ∩ J) w) *
        ∑ x ∈ cubeOn (S \ J), μGen isUnif (S \ J) x * avgOver isUnif J f x * χGen isUnif (T \ J) x := by
    intro w _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hμ := μGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w x
    rw [Finset.union_sdiff_of_subset hJS] at hμ
    have hχ := χGen_union_merge isUnif hTJ_sub hT_rest_disj w x
    rw [← hT_split] at hχ
    rw [hμ, hχ, avgOver_merge]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hJ_ip : ∑ w ∈ cubeOn J, μGen isUnif J w * χGen isUnif (T ∩ J) w =
      if T ∩ J = ∅ then 1 else 0 := by
    have h0 := χGen_orthonormal isUnif J hTJ_sub (Finset.empty_subset J)
    simpa [ipGen, χGen] using h0
  rw [hJ_ip]
  by_cases hdisj : Disjoint T J
  · have heq : T ∩ J = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    have hTs : T \ J = T := Finset.sdiff_eq_self_of_disjoint hdisj
    simp only [heq, ↓reduceIte, one_mul, hdisj, hTs]
    simp only [avgOver, EGen]
    rw [sum_cubeOn_split hJS]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
    have hμ := μGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w x
    rw [Finset.union_sdiff_of_subset hJS] at hμ
    have hχ : χGen isUnif T (merge J w x) = χGen isUnif T x := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hiJ : i ∉ J := Finset.disjoint_left.mp hdisj hi
      simp [merge, hiJ]
    rw [hμ, hχ]; ring
  · have hne : T ∩ J ≠ ∅ := by
      intro h; exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)
    simp [hne, hdisj]

lemma EGen_avgOver {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) :
    EGen isUnif S (avgOver isUnif J f) = EGen isUnif S f := by
  have h := fhat_avgOver isUnif hJS f (Finset.empty_subset S)
  simpa [fhat, ipGen, EGen, χGen] using h

lemma InfGen_avgOver_le {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    InfGen isUnif S i (avgOver isUnif J f) ≤ InfGen isUnif S i f := by
  simp only [InfGen]
  refine Finset.sum_le_sum (fun T hT => ?_)
  split_ifs with hi
  · rw [fhat_avgOver isUnif hJS f (Finset.mem_powerset.mp hT)]
    by_cases hdisj : Disjoint T J
    · simp [hdisj]
    · simp [hdisj, sq_nonneg]
  · exact le_rfl

lemma InfGen_avgOver_eq_zero {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {i : Fin n} (hiJ : i ∈ J) (f : (Fin n → Bool) → ℝ) :
    InfGen isUnif S i (avgOver isUnif J f) = 0 := by
  simp only [InfGen]
  refine Finset.sum_eq_zero (fun T hT => ?_)
  split_ifs with hi
  · rw [fhat_avgOver isUnif hJS f (Finset.mem_powerset.mp hT)]
    have hnot : ¬ Disjoint T J := fun h => Finset.disjoint_left.mp h hi hiJ
    simp [hnot]
  · rfl

lemma fhat_sub {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ)
    (T : Finset (Fin n)) :
    fhat isUnif S (fun z => f z - g z) T = fhat isUnif S f T - fhat isUnif S g T := by
  simp only [fhat, ipGen, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma ipGen_sub_avgOver {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) :
    ipGen isUnif S (fun z => f z - avgOver isUnif J f z) (fun z => f z - avgOver isUnif J f z) ≤
      ∑ i ∈ J, InfGen isUnif S i f := by
  rw [parseval]
  have h1 : ∀ T ∈ S.powerset,
      fhat isUnif S (fun z => f z - avgOver isUnif J f z) T *
        fhat isUnif S (fun z => f z - avgOver isUnif J f z) T =
      if Disjoint T J then 0 else (fhat isUnif S f T) ^ 2 := by
    intro T hT
    rw [fhat_sub, fhat_avgOver isUnif hJS f (Finset.mem_powerset.mp hT)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ T ∈ S.powerset, (if Disjoint T J then (0 : ℝ) else fhat isUnif S f T ^ 2) ≤
      ∑ T ∈ S.powerset, (∑ i ∈ J, if i ∈ T then fhat isUnif S f T ^ 2 else 0) := by
    refine Finset.sum_le_sum (fun T _ => ?_)
    by_cases hdisj : Disjoint T J
    · simp only [hdisj, ↓reduceIte]
      exact Finset.sum_nonneg (fun i _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
    · simp only [hdisj, ↓reduceIte]
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨i, hiT, hiJ⟩
      have hle : (if i ∈ T then fhat isUnif S f T ^ 2 else 0) ≤
          ∑ j ∈ J, if j ∈ T then fhat isUnif S f T ^ 2 else 0 :=
        Finset.single_le_sum (f := fun j => if j ∈ T then fhat isUnif S f T ^ 2 else 0)
          (fun j _ => by split_ifs; exact sq_nonneg _; exact le_rfl) hiJ
      simpa [hiT] using hle
  calc
    ∑ T ∈ S.powerset, (if Disjoint T J then (0 : ℝ) else fhat isUnif S f T ^ 2)
      ≤ ∑ T ∈ S.powerset, (∑ i ∈ J, if i ∈ T then fhat isUnif S f T ^ 2 else 0) := h2
    _ = ∑ i ∈ J, InfGen isUnif S i f := by
        rw [Finset.sum_comm]
        rfl

lemma n₁_one_third_hyper (u : Bool) (f0 f1 : ℝ) :
    μ₁ u false * (n₁ u (1/3) false false * f0 + n₁ u (1/3) false true * f1) ^ 4 +
      μ₁ u true * (n₁ u (1/3) true false * f0 + n₁ u (1/3) true true * f1) ^ 4 ≤
      (μ₁ u false * f0 ^ 2 + μ₁ u true * f1 ^ 2) ^ 2 := by
  cases u
  · simp only [μ₁, n₁, beq_self_eq_true, ↓reduceIte, Bool.false_beq, Bool.true_beq, Bool.false_eq_true,
      Bool.not_true]
    have hsos : 0 ≤ (f0 - f1) ^ 2 * ((f0 + f1) ^ 2 + 19 * f0 ^ 2 + 4 * f1 ^ 2) := by positivity
    have hid : (3 / 4 * f0 ^ 2 + 1 / 4 * f1 ^ 2) ^ 2 -
        (3 / 4 * ((1 / 3 + (1 - 1 / 3) * (3 / 4)) * f0 + (1 - 1 / 3) * (1 / 4) * f1) ^ 4 +
         1 / 4 * ((1 - 1 / 3) * (3 / 4) * f0 + (1 / 3 + (1 - 1 / 3) * (1 / 4)) * f1) ^ 4) =
        (1 / 108 : ℝ) * ((f0 - f1) ^ 2 * ((f0 + f1) ^ 2 + 19 * f0 ^ 2 + 4 * f1 ^ 2)) := by ring
    linarith
  · simp only [μ₁, n₁, beq_self_eq_true, ↓reduceIte, Bool.false_beq, Bool.true_beq, Bool.false_eq_true,
      Bool.not_true]
    have hsos : 0 ≤ (f0 - f1) ^ 2 * (27 * (f0 + f1) ^ 2 + 20 * (f0 - f1) ^ 2) := by positivity
    have hid : (1 / 2 * f0 ^ 2 + 1 / 2 * f1 ^ 2) ^ 2 -
        (1 / 2 * ((1 / 3 + (1 - 1 / 3) * (1 / 2)) * f0 + (1 - 1 / 3) * (1 / 2) * f1) ^ 4 +
         1 / 2 * ((1 - 1 / 3) * (1 / 2) * f0 + (1 / 3 + (1 - 1 / 3) * (1 / 2)) * f1) ^ 4) =
        (1 / 324 : ℝ) * ((f0 - f1) ^ 2 * (27 * (f0 + f1) ^ 2 + 20 * (f0 - f1) ^ 2)) := by ring
    linarith

lemma hyper_NGen_one_third {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    EGen isUnif S (fun x => NGen isUnif S (1 / 3) f x ^ 4) ≤ ipGen isUnif S f f ^ 2 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp [EGen, ipGen, NGen, cubeOn_empty, μGen, kNGen]
    ring_nf; exact le_rfl
  | insert a S ha ih =>
    let f0 : (Fin n → Bool) → ℝ := fun y => f (setBit a false y)
    let f1 : (Fin n → Bool) → ℝ := fun y => f (setBit a true y)
    let g0 : (Fin n → Bool) → ℝ := NGen isUnif S (1 / 3) f0
    let g1 : (Fin n → Bool) → ℝ := NGen isUnif S (1 / 3) f1
    have ih0 := ih f0
    have ih1 := ih f1
    have hsplit_N : ∀ (b : Bool) (x : Fin n → Bool),
        NGen isUnif (insert a S) (1 / 3) f (setBit a b x) =
          n₁ (isUnif a) (1 / 3) b false * g0 x + n₁ (isUnif a) (1 / 3) b true * g1 x := by
      intro b x
      rw [NGen, sum_cubeOn_insert ha]
      have hterm : ∀ y0,
          kNGen isUnif (insert a S) (1 / 3) (setBit a b x) (setBit a false y0) * f (setBit a false y0) +
            kNGen isUnif (insert a S) (1 / 3) (setBit a b x) (setBit a true y0) * f (setBit a true y0) =
          n₁ (isUnif a) (1 / 3) b false * (kNGen isUnif S (1 / 3) x y0 * f0 y0) +
            n₁ (isUnif a) (1 / 3) b true * (kNGen isUnif S (1 / 3) x y0 * f1 y0) := by
        intro y0
        rw [kNGen_insert_setBit isUnif ha, kNGen_insert_setBit isUnif ha]
        dsimp only [f0, f1]; ring
      rw [Finset.sum_congr rfl (fun y0 _ => hterm y0), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    have h1d : EGen isUnif (insert a S) (fun x => NGen isUnif (insert a S) (1 / 3) f x ^ 4) ≤
        ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ (isUnif a) false * g0 x ^ 2 + μ₁ (isUnif a) true * g1 x ^ 2) ^ 2 := by
      rw [EGen, sum_cubeOn_insert ha]
      simp_rw [μGen_insert_setBit isUnif ha, hsplit_N]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have h1 := n₁_one_third_hyper (isUnif a) (g0 x) (g1 x)
      have hmul := mul_le_mul_of_nonneg_left h1 (μGen_nonneg isUnif S x)
      linarith
    have hcs : (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2 ≤
        EGen isUnif S (fun x => g0 x ^ 4) * EGen isUnif S (fun x => g1 x ^ 4) := by
      have hrew : ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 =
          ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) * (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hsq : Real.sqrt (μGen isUnif S x) * Real.sqrt (μGen isUnif S x) = μGen isUnif S x :=
          Real.mul_self_sqrt (μGen_nonneg isUnif S x)
        calc
          μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2
            = (Real.sqrt (μGen isUnif S x) * Real.sqrt (μGen isUnif S x)) * g0 x ^ 2 * g1 x ^ 2 := by rw [hsq]
          _ = (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) * (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) := by ring
      rw [hrew]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (cubeOn S)
        (fun x => Real.sqrt (μGen isUnif S x) * g0 x ^ 2)
        (fun x => Real.sqrt (μGen isUnif S x) * g1 x ^ 2)
      have hl : ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) ^ 2 = EGen isUnif S (fun x => g0 x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [mul_pow, Real.sq_sqrt (μGen_nonneg isUnif S x)]; ring
      have hr : ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) ^ 2 = EGen isUnif S (fun x => g1 x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [mul_pow, Real.sq_sqrt (μGen_nonneg isUnif S x)]; ring
      rwa [hl, hr] at hsq
    have hcross : ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 ≤
        ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1 := by
      have hp0 : 0 ≤ ipGen isUnif S f0 f0 :=
        Finset.sum_nonneg (fun x _ => by have := μGen_nonneg isUnif S x; nlinarith [sq_nonneg (f0 x)])
      have hp1 : 0 ≤ ipGen isUnif S f1 f1 :=
        Finset.sum_nonneg (fun x _ => by have := μGen_nonneg isUnif S x; nlinarith [sq_nonneg (f1 x)])
      have h0 : 0 ≤ EGen isUnif S (fun x => g0 x ^ 4) :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (μGen_nonneg isUnif S x) (by positivity))
      have h1 : 0 ≤ EGen isUnif S (fun x => g1 x ^ 4) :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (μGen_nonneg isUnif S x) (by positivity))
      have hsq_le : (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2 ≤
          (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) ^ 2 := by
        calc
          (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2
            ≤ EGen isUnif S (fun x => g0 x ^ 4) * EGen isUnif S (fun x => g1 x ^ 4) := hcs
          _ ≤ ipGen isUnif S f0 f0 ^ 2 * ipGen isUnif S f1 f1 ^ 2 := mul_le_mul ih0 ih1 h1 (sq_nonneg _)
          _ = (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) ^ 2 := by ring
      have hnonneg : 0 ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (μGen_nonneg isUnif S x) (sq_nonneg _)) (sq_nonneg _))
      exact (sq_le_sq₀ hnonneg (mul_nonneg hp0 hp1)).mp hsq_le
    have hrhs : ipGen isUnif (insert a S) f f =
        μ₁ (isUnif a) false * ipGen isUnif S f0 f0 + μ₁ (isUnif a) true * ipGen isUnif S f1 f1 := by
      rw [ipGen, sum_cubeOn_insert ha]
      simp_rw [μGen_insert_setBit isUnif ha]
      have : ∀ x, μ₁ (isUnif a) false * μGen isUnif S x * f (setBit a false x) * f (setBit a false x) +
          μ₁ (isUnif a) true * μGen isUnif S x * f (setBit a true x) * f (setBit a true x) =
          μ₁ (isUnif a) false * (μGen isUnif S x * f0 x * f0 x) +
          μ₁ (isUnif a) true * (μGen isUnif S x * f1 x * f1 x) := fun x => by dsimp only [f0, f1]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hexpand : ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ (isUnif a) false * g0 x ^ 2 + μ₁ (isUnif a) true * g1 x ^ 2) ^ 2 =
        μ₁ (isUnif a) false ^ 2 * EGen isUnif S (fun x => g0 x ^ 4) +
        2 * μ₁ (isUnif a) false * μ₁ (isUnif a) true * (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
        μ₁ (isUnif a) true ^ 2 * EGen isUnif S (fun x => g1 x ^ 4) := by
      have : ∀ x, μGen isUnif S x * (μ₁ (isUnif a) false * g0 x ^ 2 + μ₁ (isUnif a) true * g1 x ^ 2) ^ 2 =
          μ₁ (isUnif a) false ^ 2 * (μGen isUnif S x * g0 x ^ 4) +
          2 * μ₁ (isUnif a) false * μ₁ (isUnif a) true * (μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
          μ₁ (isUnif a) true ^ 2 * (μGen isUnif S x * g1 x ^ 4) := fun x => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    calc
      EGen isUnif (insert a S) (fun x => NGen isUnif (insert a S) (1 / 3) f x ^ 4)
        ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ (isUnif a) false * g0 x ^ 2 + μ₁ (isUnif a) true * g1 x ^ 2) ^ 2 := h1d
      _ = μ₁ (isUnif a) false ^ 2 * EGen isUnif S (fun x => g0 x ^ 4) +
          2 * μ₁ (isUnif a) false * μ₁ (isUnif a) true * (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
          μ₁ (isUnif a) true ^ 2 * EGen isUnif S (fun x => g1 x ^ 4) := hexpand
      _ ≤ μ₁ (isUnif a) false ^ 2 * ipGen isUnif S f0 f0 ^ 2 +
          2 * μ₁ (isUnif a) false * μ₁ (isUnif a) true * (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) +
          μ₁ (isUnif a) true ^ 2 * ipGen isUnif S f1 f1 ^ 2 := by
          have hc0 : 0 ≤ μ₁ (isUnif a) false := (μ₁_pos _ _).le
          have hc1 : 0 ≤ μ₁ (isUnif a) true := (μ₁_pos _ _).le
          gcongr
      _ = ipGen isUnif (insert a S) f f ^ 2 := by
          rw [hrhs]; ring

lemma a₁_hyper (f0 f1 : ℝ) :
    (3 / 4 : ℝ) * ((2 / 3 : ℝ) * f0 + (1 / 3 : ℝ) * f1) ^ 4 + (1 / 4 : ℝ) * f0 ^ 4 ≤
      ((3 / 4 : ℝ) * f0 ^ 2 + (1 / 4 : ℝ) * f1 ^ 2) ^ 2 := by
  have hsos : 0 ≤ (f0 - f1) ^ 2 * ((7 * f0 + f1) ^ 2 + 22 * f0 ^ 2 + 22 * f1 ^ 2) := by positivity
  have hid : ((3 / 4 : ℝ) * f0 ^ 2 + (1 / 4 : ℝ) * f1 ^ 2) ^ 2 -
      ((3 / 4 : ℝ) * ((2 / 3 : ℝ) * f0 + (1 / 3 : ℝ) * f1) ^ 4 + (1 / 4 : ℝ) * f0 ^ 4) =
      (1 / 432 : ℝ) * ((f0 - f1) ^ 2 * ((7 * f0 + f1) ^ 2 + 22 * f0 ^ 2 + 22 * f1 ^ 2)) := by ring
  linarith

lemma AOp_eq_prod {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    AOp (fun _ => false) S f x =
      ∑ y ∈ cubeOn S, (∏ i ∈ S, w₁ false (x i) (y i) / μ₁ false (x i)) * f y := by
  simp only [AOp, if_pos hx]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [wGen, μGen, ← Finset.prod_div_distrib]

lemma hyper_AOp {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    EGen (fun _ => false) S (fun x => AOp (fun _ => false) S f x ^ 4) ≤
      ipGen (fun _ => false) S f f ^ 2 := by
  let isUnif : Fin n → Bool := fun _ => false
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp [EGen, ipGen, AOp, cubeOn_empty, μGen, wGen]
    ring_nf; exact le_rfl
  | insert a S ha ih =>
    let f0 : (Fin n → Bool) → ℝ := fun y => f (setBit a false y)
    let f1 : (Fin n → Bool) → ℝ := fun y => f (setBit a true y)
    let g0 : (Fin n → Bool) → ℝ := AOp isUnif S f0
    let g1 : (Fin n → Bool) → ℝ := AOp isUnif S f1
    have ih0 := ih f0
    have ih1 := ih f1
    have hsplit_A : ∀ (b : Bool) {x : Fin n → Bool}, x ∈ cubeOn S →
        AOp isUnif (insert a S) f (setBit a b x) =
          (w₁ false b false / μ₁ false b) * g0 x + (w₁ false b true / μ₁ false b) * g1 x := by
      intro b x hx
      rw [AOp_eq_prod (insert a S) f (setBit_mem_cubeOn ha b hx), sum_cubeOn_insert ha]
      have hterm : ∀ y0 ∈ cubeOn S,
          (∏ i ∈ insert a S, w₁ false (setBit a b x i) (setBit a false y0 i) / μ₁ false (setBit a b x i)) * f (setBit a false y0) +
          (∏ i ∈ insert a S, w₁ false (setBit a b x i) (setBit a true y0 i) / μ₁ false (setBit a b x i)) * f (setBit a true y0) =
          (w₁ false b false / μ₁ false b) * ((∏ i ∈ S, w₁ false (x i) (y0 i) / μ₁ false (x i)) * f0 y0) +
          (w₁ false b true / μ₁ false b) * ((∏ i ∈ S, w₁ false (x i) (y0 i) / μ₁ false (x i)) * f1 y0) := by
        intro y0 _
        have hp : ∀ b', ∏ i ∈ insert a S, w₁ false (setBit a b x i) (setBit a b' y0 i) / μ₁ false (setBit a b x i) =
            (w₁ false b b' / μ₁ false b) * ∏ i ∈ S, w₁ false (x i) (y0 i) / μ₁ false (x i) := by
          intro b'
          rw [Finset.prod_insert ha]
          congr 1
          · simp [setBit]
          · refine Finset.prod_congr rfl (fun i hi => ?_)
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            simp [setBit, hia]
        rw [hp false, hp true]
        dsimp only [f0, f1]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [g0, g1]
      congr 2
      · rw [AOp_eq_prod S f0 hx]
      · rw [AOp_eq_prod S f1 hx]
    have h1d : EGen isUnif (insert a S) (fun x => AOp isUnif (insert a S) f x ^ 4) ≤
        ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ false false * g0 x ^ 2 + μ₁ false true * g1 x ^ 2) ^ 2 := by
      rw [EGen, sum_cubeOn_insert ha]
      refine Finset.sum_le_sum (fun x hx => ?_)
      rw [μGen_insert_setBit isUnif ha false x, μGen_insert_setBit isUnif ha true x,
        hsplit_A false hx, hsplit_A true hx]
      have ha1 : μ₁ false false * ((w₁ false false false / μ₁ false false) * g0 x +
          (w₁ false false true / μ₁ false false) * g1 x) ^ 4 +
          μ₁ false true * ((w₁ false true false / μ₁ false true) * g0 x +
          (w₁ false true true / μ₁ false true) * g1 x) ^ 4 ≤
          (μ₁ false false * g0 x ^ 2 + μ₁ false true * g1 x ^ 2) ^ 2 := by
        have hval := a₁_hyper (g0 x) (g1 x)
        simp only [w₁, μ₁, Bool.false_eq_true, ↓reduceIte] at hval ⊢
        norm_num at hval ⊢
        linarith
      have hmul := mul_le_mul_of_nonneg_left ha1 (μGen_nonneg isUnif S x)
      simpa [isUnif] using by linarith
    have hcs : (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2 ≤
        EGen isUnif S (fun x => g0 x ^ 4) * EGen isUnif S (fun x => g1 x ^ 4) := by
      have hrew : ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 =
          ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) * (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hsq := Real.mul_self_sqrt (μGen_nonneg isUnif S x)
        calc
          μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2
            = (Real.sqrt (μGen isUnif S x) * Real.sqrt (μGen isUnif S x)) * g0 x ^ 2 * g1 x ^ 2 := by rw [hsq]
          _ = (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) * (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) := by ring
      rw [hrew]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (cubeOn S)
        (fun x => Real.sqrt (μGen isUnif S x) * g0 x ^ 2)
        (fun x => Real.sqrt (μGen isUnif S x) * g1 x ^ 2)
      have hl : ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g0 x ^ 2) ^ 2 = EGen isUnif S (fun x => g0 x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [mul_pow, Real.sq_sqrt (μGen_nonneg isUnif S x)]; ring
      have hr : ∑ x ∈ cubeOn S, (Real.sqrt (μGen isUnif S x) * g1 x ^ 2) ^ 2 = EGen isUnif S (fun x => g1 x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [mul_pow, Real.sq_sqrt (μGen_nonneg isUnif S x)]; ring
      rwa [hl, hr] at hsq
    have hcross : ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 ≤
        ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1 := by
      have hp0 : 0 ≤ ipGen isUnif S f0 f0 :=
        Finset.sum_nonneg (fun x _ => by have := μGen_nonneg isUnif S x; nlinarith [sq_nonneg (f0 x)])
      have hp1 : 0 ≤ ipGen isUnif S f1 f1 :=
        Finset.sum_nonneg (fun x _ => by have := μGen_nonneg isUnif S x; nlinarith [sq_nonneg (f1 x)])
      have h1 : 0 ≤ EGen isUnif S (fun x => g1 x ^ 4) :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (μGen_nonneg isUnif S x) (by positivity))
      have hsq_le : (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2 ≤
          (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) ^ 2 := by
        calc
          (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) ^ 2
            ≤ EGen isUnif S (fun x => g0 x ^ 4) * EGen isUnif S (fun x => g1 x ^ 4) := hcs
          _ ≤ ipGen isUnif S f0 f0 ^ 2 * ipGen isUnif S f1 f1 ^ 2 := mul_le_mul ih0 ih1 h1 (sq_nonneg _)
          _ = (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) ^ 2 := by ring
      have hnonneg : 0 ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2 :=
        Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (μGen_nonneg isUnif S x) (sq_nonneg _)) (sq_nonneg _))
      exact (sq_le_sq₀ hnonneg (mul_nonneg hp0 hp1)).mp hsq_le
    have hrhs : ipGen isUnif (insert a S) f f =
        μ₁ false false * ipGen isUnif S f0 f0 + μ₁ false true * ipGen isUnif S f1 f1 := by
      rw [ipGen, sum_cubeOn_insert ha]
      simp_rw [μGen_insert_setBit isUnif ha]
      have : ∀ x, μ₁ (isUnif a) false * μGen isUnif S x * f (setBit a false x) * f (setBit a false x) +
          μ₁ (isUnif a) true * μGen isUnif S x * f (setBit a true x) * f (setBit a true x) =
          μ₁ false false * (μGen isUnif S x * f0 x * f0 x) +
          μ₁ false true * (μGen isUnif S x * f1 x * f1 x) := fun x => by dsimp only [f0, f1, isUnif]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hexpand : ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ false false * g0 x ^ 2 + μ₁ false true * g1 x ^ 2) ^ 2 =
        μ₁ false false ^ 2 * EGen isUnif S (fun x => g0 x ^ 4) +
        2 * μ₁ false false * μ₁ false true * (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
        μ₁ false true ^ 2 * EGen isUnif S (fun x => g1 x ^ 4) := by
      have : ∀ x, μGen isUnif S x * (μ₁ false false * g0 x ^ 2 + μ₁ false true * g1 x ^ 2) ^ 2 =
          μ₁ false false ^ 2 * (μGen isUnif S x * g0 x ^ 4) +
          2 * μ₁ false false * μ₁ false true * (μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
          μ₁ false true ^ 2 * (μGen isUnif S x * g1 x ^ 4) := fun x => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    calc
      EGen isUnif (insert a S) (fun x => AOp isUnif (insert a S) f x ^ 4)
        ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * (μ₁ false false * g0 x ^ 2 + μ₁ false true * g1 x ^ 2) ^ 2 := h1d
      _ = μ₁ false false ^ 2 * EGen isUnif S (fun x => g0 x ^ 4) +
          2 * μ₁ false false * μ₁ false true * (∑ x ∈ cubeOn S, μGen isUnif S x * g0 x ^ 2 * g1 x ^ 2) +
          μ₁ false true ^ 2 * EGen isUnif S (fun x => g1 x ^ 4) := hexpand
      _ ≤ μ₁ false false ^ 2 * ipGen isUnif S f0 f0 ^ 2 +
          2 * μ₁ false false * μ₁ false true * (ipGen isUnif S f0 f0 * ipGen isUnif S f1 f1) +
          μ₁ false true ^ 2 * ipGen isUnif S f1 f1 ^ 2 := by
          have hc0 : 0 ≤ μ₁ false false := (μ₁_pos _ _).le
          have hc1 : 0 ≤ μ₁ false true := (μ₁_pos _ _).le
          gcongr
      _ = ipGen isUnif (insert a S) f f ^ 2 := by
          rw [hrhs]; ring

lemma hyper_deg_four {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n)) (d : ℕ)
    (f : (Fin n → Bool) → ℝ)
    (hdeg : ∀ T ∈ S.powerset, d < T.card → fhat isUnif S f T = 0) :
    EGen isUnif S (fun x => f x ^ 4) ≤ (3 : ℝ) ^ (4 * d) * ipGen isUnif S f f ^ 2 := by
  let h : (Fin n → Bool) → ℝ := fun x =>
    ∑ T ∈ S.powerset, (3 : ℝ) ^ T.card * fhat isUnif S f T * χGen isUnif T x
  have hN : ∀ x ∈ cubeOn S, NGen isUnif S (1 / 3) h x = f x := by
    intro x hx
    simp only [NGen, h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ T ∈ S.powerset,
        (∑ y ∈ cubeOn S, kNGen isUnif S (1 / 3) x y * ((3 : ℝ) ^ T.card * fhat isUnif S f T * χGen isUnif T y)) =
        fhat isUnif S f T * χGen isUnif T x := by
      intro T hT
      have hfac : ∀ y ∈ cubeOn S,
          kNGen isUnif S (1 / 3) x y * ((3 : ℝ) ^ T.card * fhat isUnif S f T * χGen isUnif T y) =
          (3 : ℝ) ^ T.card * fhat isUnif S f T * (kNGen isUnif S (1 / 3) x y * χGen isUnif T y) :=
        fun y _ => by ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hNT := NGen_χGen isUnif S (1 / 3) (Finset.mem_powerset.mp hT) x
      simp only [NGen] at hNT
      rw [hNT]
      calc
        (3 : ℝ) ^ T.card * fhat isUnif S f T * ((1 / 3 : ℝ) ^ T.card * χGen isUnif T x)
          = ((3 : ℝ) * (1 / 3 : ℝ)) ^ T.card * fhat isUnif S f T * χGen isUnif T x := by
            rw [mul_pow]; ring
        _ = fhat isUnif S f T * χGen isUnif T x := by norm_num
    rw [Finset.sum_congr rfl hterm, fourier_expansion isUnif S f hx]
  have hE : EGen isUnif S (fun x => f x ^ 4) = EGen isUnif S (fun x => NGen isUnif S (1 / 3) h x ^ 4) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    dsimp only; rw [hN x hx]
  have hfhat_h : ∀ T ∈ S.powerset, fhat isUnif S h T = (3 : ℝ) ^ T.card * fhat isUnif S f T := by
    intro T hT
    change ipGen isUnif S h (χGen isUnif T) = (3 : ℝ) ^ T.card * fhat isUnif S f T
    rw [ipGen]
    dsimp only [h]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ U ∈ S.powerset,
        (∑ x ∈ cubeOn S, μGen isUnif S x * ((3 : ℝ) ^ U.card * fhat isUnif S f U * χGen isUnif U x) * χGen isUnif T x) =
        if U = T then (3 : ℝ) ^ T.card * fhat isUnif S f T else 0 := by
      intro U hU
      have hfac : ∀ x ∈ cubeOn S,
          μGen isUnif S x * ((3 : ℝ) ^ U.card * fhat isUnif S f U * χGen isUnif U x) * χGen isUnif T x =
          (3 : ℝ) ^ U.card * fhat isUnif S f U * (μGen isUnif S x * χGen isUnif U x * χGen isUnif T x) :=
        fun x _ => by ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hor := χGen_orthonormal isUnif S (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hT)
      simp only [ipGen] at hor
      rw [hor]
      by_cases heq : U = T
      · subst heq; simp
      · simp [heq]
    rw [Finset.sum_congr rfl hterm]
    simp [hT]
  have h2_h : ipGen isUnif S h h ≤ (3 : ℝ) ^ (2 * d) * ipGen isUnif S f f := by
    rw [parseval, parseval, Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hT => ?_)
    rw [hfhat_h T hT]
    by_cases hd : T.card ≤ d
    · have hpow : (3 : ℝ) ^ T.card * (3 : ℝ) ^ T.card ≤ (3 : ℝ) ^ (2 * d) := by
        rw [← pow_add, ← two_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hd)
      have hmul : ((3 : ℝ) ^ T.card * fhat isUnif S f T) * ((3 : ℝ) ^ T.card * fhat isUnif S f T) =
          ((3 : ℝ) ^ T.card * (3 : ℝ) ^ T.card) * (fhat isUnif S f T * fhat isUnif S f T) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hpow (mul_self_nonneg _)
    · have hzero := hdeg T hT (Nat.lt_of_not_ge hd)
      simp [hzero]
  have hnonneg_h : 0 ≤ ipGen isUnif S h h :=
    Finset.sum_nonneg (fun x _ => by have := μGen_nonneg isUnif S x; nlinarith [sq_nonneg (h x)])
  calc
    EGen isUnif S (fun x => f x ^ 4)
      = EGen isUnif S (fun x => NGen isUnif S (1 / 3) h x ^ 4) := hE
    _ ≤ ipGen isUnif S h h ^ 2 := hyper_NGen_one_third isUnif S h
    _ ≤ ((3 : ℝ) ^ (2 * d) * ipGen isUnif S f f) ^ 2 := pow_le_pow_left₀ hnonneg_h h2_h 2
    _ = (3 : ℝ) ^ (4 * d) * ipGen isUnif S f f ^ 2 := by rw [mul_pow, ← pow_mul]; ring_nf


section SplineRH


/-!
Self-contained lemmas for:
Part 1: Smooth softplus clamp zeta and 1D / 2D Taylor remainder bounds.
Part 2: Reverse hypercontractivity on the uniform cube with correlation -1/3.
-/

section Part1

noncomputable def sp (b t : Real) : Real := b * Real.log (1 + Real.exp (t / b))

noncomputable def zeta (b t : Real) : Real := sp b t - sp b (t - 1)

noncomputable def sigma (u : Real) : Real := (1 + Real.exp (-u))⁻¹

noncomputable def sigma1 (u : Real) : Real := sigma u * (1 - sigma u)

noncomputable def sigma2 (u : Real) : Real := sigma u * (1 - sigma u) * (1 - 2 * sigma u)

noncomputable def zp (b t : Real) : Real := sigma (t / b) - sigma ((t - 1) / b)

noncomputable def zpp (b t : Real) : Real := b⁻¹ * (sigma1 (t / b) - sigma1 ((t - 1) / b))

noncomputable def zppp (b t : Real) : Real := (b ^ 2)⁻¹ * (sigma2 (t / b) - sigma2 ((t - 1) / b))

noncomputable def Psi (beta a b : Real) : Real := zeta beta a * zeta beta b

lemma sigma_pos (u : Real) : 0 < sigma u := by
  unfold sigma
  positivity

lemma sigma_lt_one (u : Real) : sigma u < 1 := by
  unfold sigma
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-u)]

lemma sigma_nonneg (u : Real) : 0 ≤ sigma u := (sigma_pos u).le

lemma sigma_le_one (u : Real) : sigma u ≤ 1 := (sigma_lt_one u).le

lemma sigma1_nonneg (u : Real) : 0 ≤ sigma1 u := by
  unfold sigma1
  have h0 : 0 ≤ sigma u := sigma_nonneg u
  have h1 : sigma u ≤ 1 := sigma_le_one u
  nlinarith

lemma sigma1_le_quarter (u : Real) : sigma1 u ≤ 1 / 4 := by
  unfold sigma1
  have hsq : 0 ≤ (sigma u - 1 / 2) ^ 2 := sq_nonneg _
  nlinarith

lemma abs_sigma1_le (u : Real) : |sigma1 u| ≤ 1 / 4 := by
  rw [abs_of_nonneg (sigma1_nonneg u)]
  exact sigma1_le_quarter u

lemma abs_sigma2_le (u : Real) : |sigma2 u| ≤ 1 / 4 := by
  have h0 : 0 ≤ sigma u := sigma_nonneg u
  have h1 : sigma u ≤ 1 := sigma_le_one u
  have h12 : |1 - 2 * sigma u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |sigma2 u|
      = |sigma1 u| * |1 - 2 * sigma u| := by unfold sigma2 sigma1; rw [abs_mul]
    _ ≤ (1 / 4) * 1 := mul_le_mul (abs_sigma1_le u) h12 (abs_nonneg _) (by norm_num)
    _ = 1 / 4 := by ring

lemma sp_contDiff (b : Real) : ContDiff Real ⊤ (sp b) := by
  unfold sp
  fun_prop (disch := intro x; positivity)

lemma zeta_contDiff (b : Real) : ContDiff Real ⊤ (zeta b) :=
  (sp_contDiff b).sub ((sp_contDiff b).comp (contDiff_id.sub contDiff_const))

lemma hasDerivAt_sigma (u : Real) : HasDerivAt sigma (sigma1 u) u := by
  have hpos : 1 + Real.exp (-u) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using ((hasDerivAt_neg u).exp).const_add 1
  refine (hd.inv hpos).congr_deriv ?_
  unfold sigma1 sigma
  have h2 : Real.exp (-u) = (1 + Real.exp (-u)) - 1 := by ring
  field_simp
  ring

lemma hasDerivAt_sigma1 (u : Real) : HasDerivAt sigma1 (sigma2 u) u := by
  have hd : HasDerivAt (fun x => sigma x * (1 - sigma x))
      (sigma1 u * (1 - sigma u) + sigma u * (0 - sigma1 u)) u :=
    (hasDerivAt_sigma u).mul ((hasDerivAt_const u 1).sub (hasDerivAt_sigma u))
  refine hd.congr_deriv ?_
  unfold sigma1 sigma2
  ring

lemma hasDerivAt_sp {b : Real} (hb : b ≠ 0) (t : Real) :
    HasDerivAt (sp b) (sigma (t / b)) t := by
  unfold sp
  have h1 : 1 + Real.exp (t / b) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun x => x / b) (1 / b) t := (hasDerivAt_id t).div_const b
  have hexp : HasDerivAt (fun x => 1 + Real.exp (x / b)) (Real.exp (t / b) * (1 / b)) t := by
    simpa using (hdiv.exp).const_add 1
  have hlog : HasDerivAt (fun x => b * Real.log (1 + Real.exp (x / b)))
      (b * (Real.exp (t / b) * (1 / b) / (1 + Real.exp (t / b)))) t :=
    (hexp.log h1).const_mul b
  refine hlog.congr_deriv ?_
  unfold sigma
  have hprod : Real.exp (t / b) * Real.exp (-(t / b)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : 1 + Real.exp (-(t / b)) ≠ 0 := by positivity
  field_simp [hb, h1, hne]
  nlinarith [hprod]

lemma hasDerivAt_zeta {b : Real} (hb : b ≠ 0) (t : Real) :
    HasDerivAt (zeta b) (zp b t) t := by
  have h1 := hasDerivAt_sp hb t
  have hsub : HasDerivAt (fun x => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 := (hasDerivAt_sp hb (t - 1)).comp t hsub
  have hd : HasDerivAt (fun x => sp b x - sp b (x - 1)) (sigma (t / b) - sigma ((t - 1) / b) * 1) t :=
    h1.sub h2
  exact hd.congr_deriv (by unfold zp; ring)

lemma hasDerivAt_zp (b t : Real) :
    HasDerivAt (zp b) (zpp b t) t := by
  have h1 := (hasDerivAt_sigma (t / b)).comp t ((hasDerivAt_id t).div_const b)
  have h2 := (hasDerivAt_sigma ((t - 1) / b)).comp t (((hasDerivAt_id t).sub_const 1).div_const b)
  have hd : HasDerivAt (fun x => sigma (x / b) - sigma ((x - 1) / b))
      (sigma1 (t / b) * (1 / b) - sigma1 ((t - 1) / b) * (1 / b)) t := h1.sub h2
  exact hd.congr_deriv (by unfold zpp; ring)

lemma hasDerivAt_zpp (b t : Real) :
    HasDerivAt (zpp b) (zppp b t) t := by
  have h1 := (hasDerivAt_sigma1 (t / b)).comp t ((hasDerivAt_id t).div_const b)
  have h2 := (hasDerivAt_sigma1 ((t - 1) / b)).comp t (((hasDerivAt_id t).sub_const 1).div_const b)
  have hd : HasDerivAt (fun x => b⁻¹ * (sigma1 (x / b) - sigma1 ((x - 1) / b)))
      (b⁻¹ * (sigma2 (t / b) * (1 / b) - sigma2 ((t - 1) / b) * (1 / b))) t :=
    (h1.sub h2).const_mul b⁻¹
  exact hd.congr_deriv (by unfold zppp; ring)

lemma deriv_zeta_eq {b : Real} (hb : b ≠ 0) : deriv (zeta b) = zp b := by
  ext t
  exact (hasDerivAt_zeta hb t).deriv

lemma iteratedDeriv2_zeta_eq {b : Real} (hb : b ≠ 0) : iteratedDeriv 2 (zeta b) = zpp b := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_zeta_eq hb]
  ext t
  exact (hasDerivAt_zp b t).deriv

lemma iteratedDeriv3_zeta_eq {b : Real} (hb : b ≠ 0) : iteratedDeriv 3 (zeta b) = zppp b := by
  rw [iteratedDeriv_succ, iteratedDeriv2_zeta_eq hb]
  ext t
  exact (hasDerivAt_zpp b t).deriv

lemma zeta_nonneg_le_one {b : Real} (hb : 0 < b) (t : Real) :
    0 ≤ zeta b t ∧ zeta b t ≤ 1 := by
  unfold zeta sp
  have hlt : (t - 1) / b ≤ t / b := div_le_div_of_nonneg_right (by linarith) hb.le
  have hexp_le : 1 + Real.exp ((t - 1) / b) ≤ 1 + Real.exp (t / b) :=
    add_le_add_right (Real.exp_le_exp.mpr hlt) 1
  have hpos1 : 0 < 1 + Real.exp ((t - 1) / b) := by positivity
  have hpos2 : 0 < 1 + Real.exp (t / b) := by positivity
  have hnonneg : 0 ≤ b * Real.log (1 + Real.exp (t / b)) - b * Real.log (1 + Real.exp ((t - 1) / b)) := by
    have hlog : Real.log (1 + Real.exp ((t - 1) / b)) ≤ Real.log (1 + Real.exp (t / b)) :=
      Real.log_le_log hpos1 hexp_le
    nlinarith
  have hone_le : 1 ≤ Real.exp (1 / b) := Real.one_le_exp (div_nonneg zero_le_one hb.le)
  have hmul_exp : Real.exp (t / b) = Real.exp (1 / b) * Real.exp ((t - 1) / b) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hb.ne']
    ring
  have hupper_arg : 1 + Real.exp (t / b) ≤ Real.exp (1 / b) * (1 + Real.exp ((t - 1) / b)) := by
    rw [hmul_exp]
    nlinarith [Real.exp_pos ((t - 1) / b)]
  have hlog_upper : Real.log (1 + Real.exp (t / b)) ≤ 1 / b + Real.log (1 + Real.exp ((t - 1) / b)) := by
    calc Real.log (1 + Real.exp (t / b))
        ≤ Real.log (Real.exp (1 / b) * (1 + Real.exp ((t - 1) / b))) :=
          Real.log_le_log hpos2 hupper_arg
      _ = Real.log (Real.exp (1 / b)) + Real.log (1 + Real.exp ((t - 1) / b)) :=
          Real.log_mul (Real.exp_pos _).ne' hpos1.ne'
      _ = 1 / b + Real.log (1 + Real.exp ((t - 1) / b)) := by rw [Real.log_exp]
  have hle_one : b * Real.log (1 + Real.exp (t / b)) - b * Real.log (1 + Real.exp ((t - 1) / b)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_upper hb.le
    rw [mul_add, mul_div_cancel₀ 1 hb.ne'] at hmul
    linarith
  exact ⟨hnonneg, hle_one⟩

lemma zeta_approx_unit {b : Real} (hb : 0 < b) {t : Real} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |zeta b t - t| ≤ b := by
  have hsp_rewrite : sp b t = t + b * Real.log (1 + Real.exp (-(t / b))) := by
    unfold sp
    have hprod : 1 + Real.exp (t / b) = Real.exp (t / b) * (1 + Real.exp (-(t / b))) := by
      have h1 : Real.exp (t / b) * Real.exp (-(t / b)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hpos : 0 < 1 + Real.exp (-(t / b)) := by positivity
    rw [hprod, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, mul_add]
    congr 1
    field_simp [hb.ne']
  have hdiff : zeta b t - t = b * (Real.log (1 + Real.exp (-(t / b))) - Real.log (1 + Real.exp ((t - 1) / b))) := by
    unfold zeta
    rw [hsp_rewrite]
    unfold sp
    ring
  have hlog_bound : ∀ u : Real, u ≤ 0 → 0 ≤ Real.log (1 + Real.exp u) ∧ Real.log (1 + Real.exp u) ≤ Real.log 2 := by
    intro u hu
    have hexp1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have hpos : 0 < 1 + Real.exp u := by positivity
    refine ⟨Real.log_nonneg (by linarith [Real.exp_pos u]), Real.log_le_log hpos (by linarith)⟩
  have hA := hlog_bound (-(t / b)) (neg_nonpos.mpr (div_nonneg ht0 hb.le))
  have hB := hlog_bound ((t - 1) / b) (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  have habs_log : |Real.log (1 + Real.exp (-(t / b))) - Real.log (1 + Real.exp ((t - 1) / b))| ≤ Real.log 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_two_lt_d9]
  rw [hdiff, abs_mul, abs_of_pos hb]
  calc b * |Real.log (1 + Real.exp (-(t / b))) - Real.log (1 + Real.exp ((t - 1) / b))|
      ≤ b * Real.log 2 := mul_le_mul_of_nonneg_left habs_log hb.le
    _ ≤ b * 1 := mul_le_mul_of_nonneg_left hlog2_le_one hb.le
    _ = b := mul_one b

lemma zp_abs_le_one (b t : Real) : |zp b t| ≤ 1 := by
  unfold zp
  have h1 := sigma_nonneg (t / b)
  have h2 := sigma_le_one (t / b)
  have h3 := sigma_nonneg ((t - 1) / b)
  have h4 := sigma_le_one ((t - 1) / b)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma zpp_abs_le_half {b : Real} (hb : 0 < b) (t : Real) : |zpp b t| ≤ 1 / (2 * b) := by
  unfold zpp
  rw [abs_mul, abs_inv, abs_of_pos hb]
  have hdiff : |sigma1 (t / b) - sigma1 ((t - 1) / b)| ≤ 1 / 2 := by
    calc |sigma1 (t / b) - sigma1 ((t - 1) / b)|
        ≤ |sigma1 (t / b)| + |sigma1 ((t - 1) / b)| := abs_sub _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (abs_sigma1_le _) (abs_sigma1_le _)
      _ = 1 / 2 := by ring
  calc b⁻¹ * |sigma1 (t / b) - sigma1 ((t - 1) / b)|
      ≤ b⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hb.le)
    _ = 1 / (2 * b) := by ring

lemma zpp_abs_le {b : Real} (hb : 0 < b) (t : Real) : |zpp b t| ≤ 2 / b := by
  have h := zpp_abs_le_half hb t
  have hle : 1 / (2 * b) ≤ 2 / b := by
    have : 0 < b := hb
    nlinarith [div_mul_cancel₀ (1 : Real) (by positivity : 2 * b ≠ 0),
      div_mul_cancel₀ (2 : Real) hb.ne']
  exact h.trans hle

lemma zppp_abs_le {b : Real} (hb : 0 < b) (t : Real) : |zppp b t| ≤ 1 / (2 * b ^ 2) := by
  unfold zppp
  rw [abs_mul, abs_inv, abs_of_pos (sq_pos_of_pos hb)]
  have hdiff : |sigma2 (t / b) - sigma2 ((t - 1) / b)| ≤ 1 / 2 := by
    calc |sigma2 (t / b) - sigma2 ((t - 1) / b)|
        ≤ |sigma2 (t / b)| + |sigma2 ((t - 1) / b)| := abs_sub _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (abs_sigma2_le _) (abs_sigma2_le _)
      _ = 1 / 2 := by ring
  calc (b ^ 2)⁻¹ * |sigma2 (t / b) - sigma2 ((t - 1) / b)|
      ≤ (b ^ 2)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (sq_nonneg b))
    _ = 1 / (2 * b ^ 2) := by ring

lemma zeta_lipschitz {b : Real} (hb : 0 < b) (x y : Real) :
    |zeta b x - zeta b y| ≤ |x - y| := by
  have hdiff : ∀ z ∈ (Set.univ : Set Real), DifferentiableAt Real (zeta b) z := fun z _ =>
    (hasDerivAt_zeta hb.ne' z).differentiableAt
  have hbound : ∀ z ∈ (Set.univ : Set Real), ‖deriv (zeta b) z‖ ≤ (1 : Real) := by
    intro z _
    rw [deriv_zeta_eq hb.ne', Real.norm_eq_abs]
    exact zp_abs_le_one b z
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

lemma taylor1_bound_of_contDiff {f : Real → Real} (hf : ContDiff Real ⊤ f) {C2 : Real}
    (hC2 : ∀ y, |iteratedDeriv 2 f y| ≤ C2) (t h : Real) :
    |f (t + h) - (f t + deriv f t * h)| ≤ C2 / 2 * |h| ^ 2 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · have hne : t ≠ t + h := by intro h'; exact hh (by linarith)
    have hdiff : UniqueDiffOn Real (Set.uIcc t (t + h)) :=
      uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hf1 : ContDiffOn Real (1 : ℕ) f (Set.uIcc t (t + h)) :=
      hf.contDiffOn.of_le (by simp)
    have hf1' : DifferentiableOn Real (iteratedDerivWithin 1 f (Set.uIcc t (t + h)))
        (Set.uIoo t (t + h)) := by
      refine DifferentiableOn.congr
        ((hf.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top _)).differentiableOn) ?_
      intro y hy
      exact iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp))
        (Set.Ioo_subset_Icc_self hy)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hf1 hf1'
    have htw : taylorWithinEval f 1 (Set.uIcc t (t + h)) t (t + h) =
        f t + deriv f t * h := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have ht_in : t ∈ Set.uIcc t (t + h) := Set.left_mem_uIcc
      rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp)) ht_in,
        iteratedDeriv_one]
      simp [smul_eq_mul]
      ring
    rw [htw] at hrem
    rw [hrem]
    have hx'2 : iteratedDerivWithin 2 f (Set.uIcc t (t + h)) x' = iteratedDeriv 2 f x' :=
      iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp))
        (Set.Ioo_subset_Icc_self hx')
    rw [hx'2]
    have habs : |iteratedDeriv 2 f x' * (t + h - t) ^ 2 / ↑(2 : ℕ).factorial| ≤
        C2 * |h| ^ 2 / 2 := by
      rw [show (t + h - t : Real) = h by ring, abs_div, abs_mul, abs_pow,
        show (↑(2 : ℕ).factorial : Real) = 2 by norm_num, abs_of_pos (by norm_num : (0 : Real) < 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC2 x') (by positivity))
        (by norm_num)
    linarith

lemma taylor2_bound_of_contDiff {f : Real → Real} (hf : ContDiff Real ⊤ f) {C3 : Real}
    (hC3 : ∀ y, |iteratedDeriv 3 f y| ≤ C3) (t h : Real) :
    |f (t + h) - (f t + deriv f t * h + (1 / 2) * iteratedDeriv 2 f t * h ^ 2)| ≤
      C3 / 6 * |h| ^ 3 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · have hne : t ≠ t + h := by intro h'; exact hh (by linarith)
    have hdiff : UniqueDiffOn Real (Set.uIcc t (t + h)) :=
      uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hf2 : ContDiffOn Real (2 : ℕ) f (Set.uIcc t (t + h)) :=
      hf.contDiffOn.of_le (by simp)
    have hf2' : DifferentiableOn Real (iteratedDerivWithin 2 f (Set.uIcc t (t + h)))
        (Set.uIoo t (t + h)) := by
      refine DifferentiableOn.congr
        ((hf.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _)).differentiableOn) ?_
      intro y hy
      exact iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp))
        (Set.Ioo_subset_Icc_self hy)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne hf2 hf2'
    have htw : taylorWithinEval f 2 (Set.uIcc t (t + h)) t (t + h) =
        f t + deriv f t * h + (1 / 2) * iteratedDeriv 2 f t * h ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      have ht_in : t ∈ Set.uIcc t (t + h) := Set.left_mem_uIcc
      rw [iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp)) ht_in,
          iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp)) ht_in,
          iteratedDeriv_one]
      simp [smul_eq_mul]
      ring
    rw [htw] at hrem
    rw [hrem]
    have hx'3 : iteratedDerivWithin 3 f (Set.uIcc t (t + h)) x' = iteratedDeriv 3 f x' :=
      iteratedDerivWithin_eq_iteratedDeriv hdiff (hf.contDiffAt.of_le (by simp))
        (Set.Ioo_subset_Icc_self hx')
    rw [hx'3]
    have habs : |iteratedDeriv 3 f x' * (t + h - t) ^ 3 / ↑(3 : ℕ).factorial| ≤
        C3 * |h| ^ 3 / 6 := by
      rw [show (t + h - t : Real) = h by ring, abs_div, abs_mul, abs_pow,
        show (↑(3 : ℕ).factorial : Real) = 6 by norm_num, abs_of_pos (by norm_num : (0 : Real) < 6)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC3 x') (by positivity))
        (by norm_num)
    linarith

lemma zeta_taylor1_bound {b : Real} (hb : 0 < b) (t h : Real) :
    |zeta b (t + h) - (zeta b t + zp b t * h)| ≤ (1 / b) * |h| ^ 2 := by
  have hC2 : ∀ y, |iteratedDeriv 2 (zeta b) y| ≤ 2 / b := by
    intro y
    rw [iteratedDeriv2_zeta_eq hb.ne']
    exact zpp_abs_le hb y
  have ht := taylor1_bound_of_contDiff (zeta_contDiff b) hC2 t h
  rw [deriv_zeta_eq hb.ne'] at ht
  convert ht using 2
  ring

lemma zeta_taylor2_remainder {b : Real} (hb : 0 < b) (t h : Real) :
    |zeta b (t + h) - (zeta b t + zp b t * h + (1 / 2) * zpp b t * h ^ 2)| ≤
      (4 / b ^ 2) * |h| ^ 3 := by
  have hC3 : ∀ y, |iteratedDeriv 3 (zeta b) y| ≤ 1 / (2 * b ^ 2) := by
    intro y
    rw [iteratedDeriv3_zeta_eq hb.ne']
    exact zppp_abs_le hb y
  have ht := taylor2_bound_of_contDiff (zeta_contDiff b) hC3 t h
  rw [deriv_zeta_eq hb.ne', iteratedDeriv2_zeta_eq hb.ne'] at ht
  have hle : (1 / (2 * b ^ 2)) / 6 ≤ 4 / b ^ 2 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have hmul : (1 / (2 * b ^ 2)) / 6 = 1 / (12 * b ^ 2) := by ring
    rw [hmul]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by nlinarith)
  exact ht.trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem zeta_taylor2_bound {b : Real} (hb : 0 < b) :
    (∀ t, |zp b t| ≤ 1 ∧ |zpp b t| ≤ 2 / b) ∧
    (∀ t h, |zeta b (t + h) - (zeta b t + zp b t * h + (1 / 2) * zpp b t * h ^ 2)| ≤
      (4 / b ^ 2) * |h| ^ 3) :=
  ⟨fun t => ⟨zp_abs_le_one b t, zpp_abs_le hb t⟩, fun t h => zeta_taylor2_remainder hb t h⟩

private lemma sq_mul_le_cube_add_cube {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 * y ≤ x ^ 3 + y ^ 3 := by
  rcases le_total x y with hxy | hyx
  · have h1 : x ^ 2 * y ≤ y ^ 2 * y :=
      mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxy) hy
    have h2 : y ^ 2 * y = y ^ 3 := by ring
    linarith [pow_nonneg hx 3]
  · have h1 : x ^ 2 * y ≤ x ^ 2 * x :=
      mul_le_mul_of_nonneg_left hyx (sq_nonneg x)
    have h2 : x ^ 2 * x = x ^ 3 := by ring
    linarith [pow_nonneg hy 3]

theorem psi_taylor2_bound {beta : Real} (hb : 0 < beta) (a b da db : Real) :
    |Psi beta (a + da) (b + db) -
      (Psi beta a b + zp beta a * zeta beta b * da + zeta beta a * zp beta b * db +
        (1 / 2) * zpp beta a * zeta beta b * da ^ 2 + zp beta a * zp beta b * da * db +
        (1 / 2) * zeta beta a * zpp beta b * db ^ 2)| ≤
      (4 / beta ^ 2 + 2 / beta) * (|da| ^ 3 + |db| ^ 3 + |da| ^ 4 + |db| ^ 4) := by
  set A := zeta beta a
  set B := zeta beta b
  set dA := zeta beta (a + da) - A
  set dB := zeta beta (b + db) - B
  set P1 := zp beta a * da + (1 / 2) * zpp beta a * da ^ 2
  set P2 := zp beta b * db + (1 / 2) * zpp beta b * db ^ 2
  have hid : Psi beta (a + da) (b + db) -
      (Psi beta a b + zp beta a * B * da + A * zp beta b * db +
        (1 / 2) * zpp beta a * B * da ^ 2 + zp beta a * zp beta b * da * db +
        (1 / 2) * A * zpp beta b * db ^ 2) =
      A * (dB - P2) + B * (dA - P1) + (dA - zp beta a * da) * dB +
        (zp beta a * da) * (dB - zp beta b * db) := by
    unfold Psi
    dsimp only [A, B, dA, dB, P1, P2]
    ring
  have hA_bound : |A| ≤ 1 := by
    have h := zeta_nonneg_le_one hb a
    exact abs_le.mpr ⟨by linarith, h.2⟩
  have hB_bound : |B| ≤ 1 := by
    have h := zeta_nonneg_le_one hb b
    exact abs_le.mpr ⟨by linarith, h.2⟩
  have hR1 : |dA - P1| ≤ (4 / beta ^ 2) * |da| ^ 3 := by
    rw [show dA - P1 = zeta beta (a + da) - (zeta beta a + zp beta a * da + (1 / 2) * zpp beta a * da ^ 2) by
      dsimp only [dA, P1, A]; ring]
    exact zeta_taylor2_remainder hb a da
  have hR2 : |dB - P2| ≤ (4 / beta ^ 2) * |db| ^ 3 := by
    rw [show dB - P2 = zeta beta (b + db) - (zeta beta b + zp beta b * db + (1 / 2) * zpp beta b * db ^ 2) by
      dsimp only [dB, P2, B]; ring]
    exact zeta_taylor2_remainder hb b db
  have hT1A : |dA - zp beta a * da| ≤ (1 / beta) * |da| ^ 2 := by
    simpa [dA, A, sub_sub] using zeta_taylor1_bound hb a da
  have hT1B : |dB - zp beta b * db| ≤ (1 / beta) * |db| ^ 2 := by
    simpa [dB, B, sub_sub] using zeta_taylor1_bound hb b db
  have hdB_lip : |dB| ≤ |db| := by
    simpa [dB, B] using zeta_lipschitz hb (b + db) b
  have hzpA : |zp beta a| ≤ 1 := zp_abs_le_one beta a
  have h1 : |A * (dB - P2)| ≤ (4 / beta ^ 2) * |db| ^ 3 := by
    rw [abs_mul]
    calc |A| * |dB - P2|
        ≤ 1 * ((4 / beta ^ 2) * |db| ^ 3) :=
          mul_le_mul hA_bound hR2 (abs_nonneg _) (by norm_num)
      _ = (4 / beta ^ 2) * |db| ^ 3 := one_mul _
  have h2 : |B * (dA - P1)| ≤ (4 / beta ^ 2) * |da| ^ 3 := by
    rw [abs_mul]
    calc |B| * |dA - P1|
        ≤ 1 * ((4 / beta ^ 2) * |da| ^ 3) :=
          mul_le_mul hB_bound hR1 (abs_nonneg _) (by norm_num)
      _ = (4 / beta ^ 2) * |da| ^ 3 := one_mul _
  have h3 : |(dA - zp beta a * da) * dB| ≤ (1 / beta) * (|da| ^ 3 + |db| ^ 3) := by
    rw [abs_mul]
    calc |dA - zp beta a * da| * |dB|
        ≤ ((1 / beta) * |da| ^ 2) * |db| :=
          mul_le_mul hT1A hdB_lip (abs_nonneg _) (by positivity)
      _ = (1 / beta) * (|da| ^ 2 * |db|) := by ring
      _ ≤ (1 / beta) * (|da| ^ 3 + |db| ^ 3) :=
          mul_le_mul_of_nonneg_left (sq_mul_le_cube_add_cube (abs_nonneg da) (abs_nonneg db))
            (by positivity)
  have h4 : |(zp beta a * da) * (dB - zp beta b * db)| ≤ (1 / beta) * (|da| ^ 3 + |db| ^ 3) := by
    rw [abs_mul, abs_mul]
    have hda : |zp beta a| * |da| ≤ |da| := by
      calc |zp beta a| * |da| ≤ 1 * |da| := mul_le_mul_of_nonneg_right hzpA (abs_nonneg da)
        _ = |da| := one_mul _
    calc (|zp beta a| * |da|) * |dB - zp beta b * db|
        ≤ |da| * ((1 / beta) * |db| ^ 2) :=
          mul_le_mul hda hT1B (abs_nonneg _) (by positivity)
      _ = (1 / beta) * (|db| ^ 2 * |da|) := by ring
      _ ≤ (1 / beta) * (|db| ^ 3 + |da| ^ 3) :=
          mul_le_mul_of_nonneg_left (sq_mul_le_cube_add_cube (abs_nonneg db) (abs_nonneg da))
            (by positivity)
      _ = (1 / beta) * (|da| ^ 3 + |db| ^ 3) := by ring
  have htri : |A * (dB - P2) + B * (dA - P1) + (dA - zp beta a * da) * dB +
      (zp beta a * da) * (dB - zp beta b * db)| ≤
      |A * (dB - P2)| + |B * (dA - P1)| + |(dA - zp beta a * da) * dB| +
      |(zp beta a * da) * (dB - zp beta b * db)| := by
    have htri1 := abs_add_le (A * (dB - P2) + B * (dA - P1) + (dA - zp beta a * da) * dB)
      ((zp beta a * da) * (dB - zp beta b * db))
    have htri2 := abs_add_le (A * (dB - P2) + B * (dA - P1)) ((dA - zp beta a * da) * dB)
    have htri3 := abs_add_le (A * (dB - P2)) (B * (dA - P1))
    linarith
  rw [hid]
  have hsum : |A * (dB - P2)| + |B * (dA - P1)| + |(dA - zp beta a * da) * dB| +
      |(zp beta a * da) * (dB - zp beta b * db)| ≤
      (4 / beta ^ 2 + 2 / beta) * (|da| ^ 3 + |db| ^ 3) := by
    calc |A * (dB - P2)| + |B * (dA - P1)| + |(dA - zp beta a * da) * dB| +
          |(zp beta a * da) * (dB - zp beta b * db)|
        ≤ (4 / beta ^ 2) * |db| ^ 3 + (4 / beta ^ 2) * |da| ^ 3 +
          (1 / beta) * (|da| ^ 3 + |db| ^ 3) + (1 / beta) * (|da| ^ 3 + |db| ^ 3) := by
          linarith [h1, h2, h3, h4]
      _ = (4 / beta ^ 2 + 2 / beta) * (|da| ^ 3 + |db| ^ 3) := by ring
  have hmono : (4 / beta ^ 2 + 2 / beta) * (|da| ^ 3 + |db| ^ 3) ≤
      (4 / beta ^ 2 + 2 / beta) * (|da| ^ 3 + |db| ^ 3 + |da| ^ 4 + |db| ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [pow_nonneg (abs_nonneg da) 4, pow_nonneg (abs_nonneg db) 4]
  exact htri.trans (hsum.trans hmono)

end Part1

section Part2


noncomputable def wUnif {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) : Real :=
  (2 : Real) ^ (-(S.card : Int)) *
    Finset.prod S (fun i => if x i == y i then (1 / 3 : Real) else (2 / 3 : Real))

private lemma mem_cubeOn_iff {n : Nat} {S : Finset (Fin n)} {x : Fin n → Bool} :
    x ∈ cubeOn S ↔ ∀ i, i ∉ S → x i = false := by
  simp [cubeOn]

private lemma cubeOn_empty_rh {n : Nat} :
    cubeOn (∅ : Finset (Fin n)) = {fun _ => false} := by
  ext x
  simp [cubeOn, funext_iff]

private lemma sum_cubeOn_insert_rh {n : Nat} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (H : (Fin n → Bool) → Real) :
    ∑ z ∈ cubeOn (insert a S), H z =
      ∑ x ∈ cubeOn S, H x + ∑ x ∈ cubeOn S, H (Function.update x a true) := by
  have hsplit : cubeOn (insert a S) =
      cubeOn S ∪ (cubeOn S).image (fun x => Function.update x a true) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, mem_cubeOn_iff]
    constructor
    · intro hz
      by_cases hza : z a = false
      · left
        intro i hi
        by_cases hia : i = a
        · subst hia; exact hza
        · exact hz i (by simp [hia, hi])
      · right
        have hzat : z a = true := by cases h : z a <;> simp_all
        refine ⟨Function.update z a false, ?_, ?_⟩
        · intro i hi
          by_cases hia : i = a
          · subst hia; simp
          · simp [Function.update, hia, hz i (by simp [hia, hi])]
        · ext i
          by_cases hia : i = a
          · subst hia; simp [hzat]
          · simp [hia]
    · rintro (hz | ⟨x, hx, rfl⟩)
      · intro i hi
        exact hz i (fun h => hi (Finset.mem_insert_of_mem h))
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
        have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        simp [Function.update, hia, hx i hiS]
  have hdisj : Disjoint (cubeOn S) ((cubeOn S).image (fun x => Function.update x a true)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_image] at hz2
    rcases hz2 with ⟨x, _, rfl⟩
    rw [mem_cubeOn_iff] at hz1
    have hfalse := hz1 a ha
    simp at hfalse
  have hinj : ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S,
      Function.update x a true = Function.update y a true → x = y := by
    intro x hx y hy hxy
    rw [mem_cubeOn_iff] at hx hy
    ext i
    by_cases hia : i = a
    · rw [hia, hx a ha, hy a ha]
    · have h := congr_fun hxy i
      simpa [Function.update, hia] using h
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma wUnif_insert_ff {n : Nat} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    {x y : Fin n → Bool} (hx : x ∈ cubeOn S) (hy : y ∈ cubeOn S) :
    wUnif (insert a S) x y = (1 / 2 : Real) * (1 / 3 : Real) * wUnif S x y := by
  rw [mem_cubeOn_iff] at hx hy
  unfold wUnif
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
  have hpow : (2 : Real) ^ (-((S.card + 1 : Nat) : Int)) = (1 / 2 : Real) * (2 : Real) ^ (-(S.card : Int)) := by
    have hcast : (-((S.card + 1 : Nat) : Int)) = -(S.card : Int) + (-1 : Int) := by omega
    rw [hcast, zpow_add₀ (by norm_num)]
    norm_num
    ring
  rw [hpow, hx a ha, hy a ha]
  simp only [beq_self_eq_true, ↓reduceIte]
  ring

private lemma wUnif_insert_ft {n : Nat} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    {x y : Fin n → Bool} (hx : x ∈ cubeOn S) :
    wUnif (insert a S) x (Function.update y a true) = (1 / 2 : Real) * (2 / 3 : Real) * wUnif S x y := by
  rw [mem_cubeOn_iff] at hx
  unfold wUnif
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
  have hpow : (2 : Real) ^ (-((S.card + 1 : Nat) : Int)) = (1 / 2 : Real) * (2 : Real) ^ (-(S.card : Int)) := by
    have hcast : (-((S.card + 1 : Nat) : Int)) = -(S.card : Int) + (-1 : Int) := by omega
    rw [hcast, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hprod : Finset.prod S (fun i =>
      if x i == Function.update y a true i then (1 / 3 : Real) else (2 / 3 : Real)) =
      Finset.prod S (fun i => if x i == y i then (1 / 3 : Real) else (2 / 3 : Real)) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [hia]
  rw [hpow, hprod, hx a ha]
  simp only [Function.update_self]
  norm_num
  ring

private lemma wUnif_insert_tf {n : Nat} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    {x y : Fin n → Bool} (hy : y ∈ cubeOn S) :
    wUnif (insert a S) (Function.update x a true) y = (1 / 2 : Real) * (2 / 3 : Real) * wUnif S x y := by
  rw [mem_cubeOn_iff] at hy
  unfold wUnif
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
  have hpow : (2 : Real) ^ (-((S.card + 1 : Nat) : Int)) = (1 / 2 : Real) * (2 : Real) ^ (-(S.card : Int)) := by
    have hcast : (-((S.card + 1 : Nat) : Int)) = -(S.card : Int) + (-1 : Int) := by omega
    rw [hcast, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hprod : Finset.prod S (fun i =>
      if Function.update x a true i == y i then (1 / 3 : Real) else (2 / 3 : Real)) =
      Finset.prod S (fun i => if x i == y i then (1 / 3 : Real) else (2 / 3 : Real)) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [hia]
  rw [hpow, hprod, hy a ha]
  simp only [Function.update_self]
  norm_num
  ring

private lemma wUnif_insert_tt {n : Nat} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (x y : Fin n → Bool) :
    wUnif (insert a S) (Function.update x a true) (Function.update y a true) =
      (1 / 2 : Real) * (1 / 3 : Real) * wUnif S x y := by
  unfold wUnif
  rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
  have hpow : (2 : Real) ^ (-((S.card + 1 : Nat) : Int)) = (1 / 2 : Real) * (2 : Real) ^ (-(S.card : Int)) := by
    have hcast : (-((S.card + 1 : Nat) : Int)) = -(S.card : Int) + (-1 : Int) := by omega
    rw [hcast, zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hprod : Finset.prod S (fun i =>
      if Function.update x a true i == Function.update y a true i then (1 / 3 : Real) else (2 / 3 : Real)) =
      Finset.prod S (fun i => if x i == y i then (1 / 3 : Real) else (2 / 3 : Real)) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [hia]
  rw [hpow, hprod]
  simp only [Function.update_self, beq_self_eq_true, ↓reduceIte]
  ring

private lemma rh_two_point_ineq (a0 a1 b0 b1 : Real) :
    (1 / 16 : Real) * (a0 + a1) ^ 2 * (b0 + b1) ^ 2 ≤
      (1 / 2 : Real) * ((1 / 3 : Real) * a0 ^ 2 * b0 ^ 2 + (2 / 3 : Real) * a0 ^ 2 * b1 ^ 2 +
        (2 / 3 : Real) * a1 ^ 2 * b0 ^ 2 + (1 / 3 : Real) * a1 ^ 2 * b1 ^ 2) := by
  have hsos : 0 ≤ 2 * ((a0 + a1) * (b1 - b0) + (a0 - a1) * (b0 + b1)) ^ 2 +
      ((a0 + a1) * (b1 - b0)) ^ 2 + ((a0 - a1) * (b0 + b1)) ^ 2 +
      3 * ((a0 - a1) * (b1 - b0)) ^ 2 := by positivity
  linarith

theorem rh_unif_cube_sqrt {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ((2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, Real.sqrt (f x)) ^ 2 *
      ((2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, Real.sqrt (g y)) ^ 2 ≤
      ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f x * g y := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    rw [cubeOn_empty_rh]
    simp only [Finset.sum_singleton, Finset.card_empty, CharP.cast_eq_zero, neg_zero, zpow_zero,
      one_mul]
    unfold wUnif
    simp only [Finset.card_empty, CharP.cast_eq_zero, neg_zero, zpow_zero, Finset.prod_empty,
      mul_one, one_mul]
    rw [Real.sq_sqrt (hf0 _), Real.sq_sqrt (hg0 _)]
  | @insert a S ha ih =>
    let f0 : (Fin n → Bool) → Real := f
    let f1 : (Fin n → Bool) → Real := fun x => f (Function.update x a true)
    let g0 : (Fin n → Bool) → Real := g
    let g1 : (Fin n → Bool) → Real := fun y => g (Function.update y a true)
    have ih00 := ih f0 g0 hf0 hg0
    have ih01 := ih f0 g1 hf0 (fun y => hg0 _)
    have ih10 := ih f1 g0 (fun x => hf0 _) hg0
    have ih11 := ih f1 g1 (fun x => hf0 _) (fun y => hg0 _)
    let a0 : Real := (2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, Real.sqrt (f0 x)
    let a1 : Real := (2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, Real.sqrt (f1 x)
    let b0 : Real := (2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, Real.sqrt (g0 y)
    let b1 : Real := (2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, Real.sqrt (g1 y)
    have hpow : (2 : Real) ^ (-((insert a S).card : Int)) =
        (1 / 2 : Real) * (2 : Real) ^ (-(S.card : Int)) := by
      rw [Finset.card_insert_of_notMem ha]
      have hcast : (-((S.card + 1 : Nat) : Int)) = -(S.card : Int) + (-1 : Int) := by omega
      rw [hcast, zpow_add₀ (by norm_num)]
      norm_num
      ring
    have hrhs_f : (2 : Real) ^ (-((insert a S).card : Int)) * ∑ x ∈ cubeOn (insert a S), Real.sqrt (f x) =
        (1 / 2 : Real) * (a0 + a1) := by
      rw [hpow, sum_cubeOn_insert_rh ha (fun x => Real.sqrt (f x))]
      dsimp only [a0, a1, f0, f1]
      ring
    have hrhs_g : (2 : Real) ^ (-((insert a S).card : Int)) * ∑ y ∈ cubeOn (insert a S), Real.sqrt (g y) =
        (1 / 2 : Real) * (b0 + b1) := by
      rw [hpow, sum_cubeOn_insert_rh ha (fun y => Real.sqrt (g y))]
      dsimp only [b0, b1, g0, g1]
      ring
    have hrhs_sq : ((2 : Real) ^ (-((insert a S).card : Int)) * ∑ x ∈ cubeOn (insert a S), Real.sqrt (f x)) ^ 2 *
        ((2 : Real) ^ (-((insert a S).card : Int)) * ∑ y ∈ cubeOn (insert a S), Real.sqrt (g y)) ^ 2 =
        (1 / 16 : Real) * (a0 + a1) ^ 2 * (b0 + b1) ^ 2 := by
      rw [hrhs_f, hrhs_g]
      ring
    have hlhs : ∑ x' ∈ cubeOn (insert a S), ∑ y' ∈ cubeOn (insert a S), wUnif (insert a S) x' y' * f x' * g y' =
        (1 / 2 : Real) * (
          (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g0 y) +
          (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g1 y) +
          (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g0 y) +
          (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g1 y)) := by
      rw [sum_cubeOn_insert_rh ha (fun x' => ∑ y' ∈ cubeOn (insert a S), wUnif (insert a S) x' y' * f x' * g y')]
      have h0 : ∑ x ∈ cubeOn S, ∑ y' ∈ cubeOn (insert a S), wUnif (insert a S) x y' * f x * g y' =
          (1 / 2 : Real) * (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g0 y) +
          (1 / 2 : Real) * (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g1 y) := by
        calc ∑ x ∈ cubeOn S, ∑ y' ∈ cubeOn (insert a S), wUnif (insert a S) x y' * f x * g y'
            = ∑ x ∈ cubeOn S, (∑ y ∈ cubeOn S, wUnif (insert a S) x y * f x * g y +
                ∑ y ∈ cubeOn S, wUnif (insert a S) x (Function.update y a true) * f x *
                  g (Function.update y a true)) := by
                refine Finset.sum_congr rfl ?_
                intro x _
                exact sum_cubeOn_insert_rh ha (fun y' => wUnif (insert a S) x y' * f x * g y')
          _ = (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif (insert a S) x y * f x * g y) +
                (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif (insert a S) x (Function.update y a true) * f x *
                  g (Function.update y a true)) := Finset.sum_add_distrib
          _ = (1 / 2 : Real) * (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g0 y) +
                (1 / 2 : Real) * (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g1 y) := by
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro x hx
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro y hy
                  rw [wUnif_insert_ff ha hx hy]
                  dsimp only [f0, g0]
                  ring
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro x hx
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro y _
                  rw [wUnif_insert_ft ha hx]
                  dsimp only [f0, g1]
                  ring
      have h1 : ∑ x ∈ cubeOn S, ∑ y' ∈ cubeOn (insert a S),
            wUnif (insert a S) (Function.update x a true) y' * f (Function.update x a true) * g y' =
          (1 / 2 : Real) * (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g0 y) +
          (1 / 2 : Real) * (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g1 y) := by
        calc ∑ x ∈ cubeOn S, ∑ y' ∈ cubeOn (insert a S),
                wUnif (insert a S) (Function.update x a true) y' * f (Function.update x a true) * g y'
            = ∑ x ∈ cubeOn S, (∑ y ∈ cubeOn S,
                  wUnif (insert a S) (Function.update x a true) y * f (Function.update x a true) * g y +
                ∑ y ∈ cubeOn S,
                  wUnif (insert a S) (Function.update x a true) (Function.update y a true) *
                    f (Function.update x a true) * g (Function.update y a true)) := by
                refine Finset.sum_congr rfl ?_
                intro x _
                exact sum_cubeOn_insert_rh ha
                  (fun y' => wUnif (insert a S) (Function.update x a true) y' *
                    f (Function.update x a true) * g y')
          _ = (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S,
                  wUnif (insert a S) (Function.update x a true) y * f (Function.update x a true) * g y) +
                (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S,
                  wUnif (insert a S) (Function.update x a true) (Function.update y a true) *
                    f (Function.update x a true) * g (Function.update y a true)) := Finset.sum_add_distrib
          _ = (1 / 2 : Real) * (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g0 y) +
                (1 / 2 : Real) * (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g1 y) := by
                congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro x _
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro y hy
                  rw [wUnif_insert_tf ha hy]
                  dsimp only [f1, g0]
                  ring
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro x _
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl ?_
                  intro y _
                  rw [wUnif_insert_tt ha x y]
                  dsimp only [f1, g1]
                  ring
      rw [h0, h1]
      ring
    rw [hrhs_sq, hlhs]
    have hcomb : (1 / 2 : Real) * ((1 / 3 : Real) * a0 ^ 2 * b0 ^ 2 + (2 / 3 : Real) * a0 ^ 2 * b1 ^ 2 +
        (2 / 3 : Real) * a1 ^ 2 * b0 ^ 2 + (1 / 3 : Real) * a1 ^ 2 * b1 ^ 2) ≤
        (1 / 2 : Real) * (
          (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g0 y) +
          (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f0 x * g1 y) +
          (2 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g0 y) +
          (1 / 3 : Real) * (∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f1 x * g1 y)) := by
      dsimp only [a0, a1, b0, b1] at ih00 ih01 ih10 ih11 ⊢
      linarith
    exact (rh_two_point_ineq a0 a1 b0 b1).trans hcomb

theorem rh_unif_cube {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wUnif S x y * f x * g y ≥
      ((2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, f x) ^ 2 *
      ((2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, g y) ^ 2 := by
  have hf_sqrt : ∑ x ∈ cubeOn S, f x ≤ ∑ x ∈ cubeOn S, Real.sqrt (f x) := by
    refine Finset.sum_le_sum ?_
    intro x _
    exact Real.le_sqrt_of_sq_le (by nlinarith [hf0 x, hf1 x])
  have hg_sqrt : ∑ y ∈ cubeOn S, g y ≤ ∑ y ∈ cubeOn S, Real.sqrt (g y) := by
    refine Finset.sum_le_sum ?_
    intro y _
    exact Real.le_sqrt_of_sq_le (by nlinarith [hg0 y, hg1 y])
  have hw_nonneg : 0 ≤ (2 : Real) ^ (-(S.card : Int)) := by positivity
  have hsum_f_nonneg : 0 ≤ (2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, f x :=
    mul_nonneg hw_nonneg (Finset.sum_nonneg (fun x _ => hf0 x))
  have hsum_g_nonneg : 0 ≤ (2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, g y :=
    mul_nonneg hw_nonneg (Finset.sum_nonneg (fun y _ => hg0 y))
  have hsf : (2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, f x ≤
      (2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, Real.sqrt (f x) :=
    mul_le_mul_of_nonneg_left hf_sqrt hw_nonneg
  have hsg : (2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, g y ≤
      (2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, Real.sqrt (g y) :=
    mul_le_mul_of_nonneg_left hg_sqrt hw_nonneg
  have hsq : ((2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, f x) ^ 2 *
      ((2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, g y) ^ 2 ≤
      ((2 : Real) ^ (-(S.card : Int)) * ∑ x ∈ cubeOn S, Real.sqrt (f x)) ^ 2 *
      ((2 : Real) ^ (-(S.card : Int)) * ∑ y ∈ cubeOn S, Real.sqrt (g y)) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hsum_f_nonneg hsf 2) (pow_le_pow_left₀ hsum_g_nonneg hsg 2)
      (by positivity) (by positivity)
  exact hsq.trans (rh_unif_cube_sqrt S f g hf0 hg0)

end Part2

end SplineRH


section QuantMOO

lemma ipGen_self_nonneg {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) : 0 ≤ ipGen isUnif S f f :=
  Finset.sum_nonneg (fun x _ => by
    have := μGen_nonneg isUnif S x
    nlinarith [sq_nonneg (f x)])

lemma ipGen_le_one {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1) :
    ipGen isUnif S f f ≤ 1 := by
  calc
    ipGen isUnif S f f = ∑ x ∈ cubeOn S, μGen isUnif S x * f x * f x := rfl
    _ ≤ ∑ x ∈ cubeOn S, μGen isUnif S x * 1 * 1 := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have h01 := hf x hx
        have hsq : f x * f x ≤ 1 := mul_le_one₀ h01.2 h01.1 h01.2
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa using hsq) (μGen_nonneg isUnif S x)
    _ = 1 := by simp [μGen_sum_one]

lemma abs_edgeGen_le {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f₁ f₂ : (Fin n → Bool) → ℝ) :
    |edgeGen isUnif S f₁ f₂| ≤
      Real.sqrt (ipGen isUnif S f₁ f₁) * Real.sqrt (ipGen isUnif S f₂ f₂) := by
  rw [edgeGen_fourier]
  have h1 : |∑ T ∈ S.powerset, (-(1 / 3 : ℝ)) ^ T.card * fhat isUnif S f₁ T * fhat isUnif S f₂ T| ≤
      ∑ T ∈ S.powerset, |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T| := by
    calc
      |∑ T ∈ S.powerset, (-(1 / 3 : ℝ)) ^ T.card * fhat isUnif S f₁ T * fhat isUnif S f₂ T|
        ≤ ∑ T ∈ S.powerset, |(-(1 / 3 : ℝ)) ^ T.card * fhat isUnif S f₁ T * fhat isUnif S f₂ T| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ S.powerset, |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T| := by
          refine Finset.sum_le_sum (fun T _ => ?_)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
          have hpow : (1 / 3 : ℝ) ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          calc
            (1 / 3 : ℝ) ^ T.card * |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T|
              ≤ 1 * |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T| := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) (abs_nonneg _)
            _ = |fhat isUnif S f₁ T| * |fhat isUnif S f₂ T| := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S.powerset
    (fun T => |fhat isUnif S f₁ T|) (fun T => |fhat isUnif S f₂ T|)
  simp_rw [sq_abs] at hcs
  have hp1 : ∑ T ∈ S.powerset, fhat isUnif S f₁ T ^ 2 = ipGen isUnif S f₁ f₁ := by
    rw [parseval]; refine Finset.sum_congr rfl (fun T _ => by ring)
  have hp2 : ∑ T ∈ S.powerset, fhat isUnif S f₂ T ^ 2 = ipGen isUnif S f₂ f₂ := by
    rw [parseval]; refine Finset.sum_congr rfl (fun T _ => by ring)
  rw [hp1, hp2] at hcs
  have hrhs_sq : (Real.sqrt (ipGen isUnif S f₁ f₁) * Real.sqrt (ipGen isUnif S f₂ f₂)) ^ 2 =
      ipGen isUnif S f₁ f₁ * ipGen isUnif S f₂ f₂ := by
    rw [mul_pow, Real.sq_sqrt (ipGen_self_nonneg isUnif S f₁),
      Real.sq_sqrt (ipGen_self_nonneg isUnif S f₂)]
  rw [← hrhs_sq] at hcs
  have h2 := (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hcs
  exact h1.trans h2

lemma edgeGen_sub_bound {n : ℕ} (isUnif : Fin n → Bool) (S : Finset (Fin n))
    (f₁ f₂ g₁ g₂ : (Fin n → Bool) → ℝ) :
    |edgeGen isUnif S f₁ f₂ - edgeGen isUnif S g₁ g₂| ≤
      Real.sqrt (ipGen isUnif S (fun x => f₁ x - g₁ x) (fun x => f₁ x - g₁ x)) *
        Real.sqrt (ipGen isUnif S f₂ f₂) +
      Real.sqrt (ipGen isUnif S g₁ g₁) *
        Real.sqrt (ipGen isUnif S (fun x => f₂ x - g₂ x) (fun x => f₂ x - g₂ x)) := by
  have hid : edgeGen isUnif S f₁ f₂ - edgeGen isUnif S g₁ g₂ =
      edgeGen isUnif S (fun x => f₁ x - g₁ x) f₂ +
      edgeGen isUnif S g₁ (fun x => f₂ x - g₂ x) := by
    simp only [edgeGen]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_edgeGen_le isUnif S _ _) (abs_edgeGen_le isUnif S _ _))

lemma wGen_sum_right_aux {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    ∑ y ∈ cubeOn S, wGen u S x y = μGen u S x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [cubeOn_empty, wGen, μGen]
  | insert a S ha ih =>
    rw [sum_cubeOn_insert ha]
    have hfac : ∀ y₀,
        wGen u (insert a S) x (setBit a false y₀) + wGen u (insert a S) x (setBit a true y₀) =
        μ₁ (u a) (x a) * wGen u S x y₀ := by
      intro y₀
      have hsub : ∀ b, wGen u (insert a S) x (setBit a b y₀) = w₁ (u a) (x a) b * wGen u S x y₀ := by
        intro b
        rw [wGen, Finset.prod_insert ha, wGen]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [setBit, hia]
      rw [hsub false, hsub true, ← add_mul, w₁_sum_right]
    simp_rw [hfac, ← Finset.mul_sum, ih]
    conv_rhs => rw [μGen, Finset.prod_insert ha]
    rfl

lemma wGen_sum_left_aux {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n)) (y : Fin n → Bool) :
    ∑ x ∈ cubeOn S, wGen u S x y = μGen u S y := by
  have h : ∀ x, wGen u S x y = wGen u S y x := fun x => wGen_symm u S x y
  simp_rw [h, wGen_sum_right_aux]

lemma φ₁_abs_le_two (u b : Bool) : |φ₁ u b| ≤ 2 := by
  cases u <;> cases b <;> simp only [φ₁, ↓reduceIte, Bool.false_eq_true]
  · have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have hinv : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  · rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · norm_num
  · norm_num

lemma φ₁_abs_cube_le (u b : Bool) : |φ₁ u b| ^ 3 ≤ 8 := by
  have h := φ₁_abs_le_two u b
  calc
    |φ₁ u b| ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
    _ = 8 := by norm_num

lemma φ₁_abs_pow4_le (u b : Bool) : |φ₁ u b| ^ 4 ≤ 16 := by
  have h := φ₁_abs_le_two u b
  calc
    |φ₁ u b| ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h 4
    _ = 16 := by norm_num

lemma μ₁_sum_all (u : Bool) : ∑ b : Bool, μ₁ u b = 1 := by
  cases u <;> (simp [μ₁]; try norm_num)

lemma μ₁_first_eq (u : Bool) : ∑ b : Bool, μ₁ u b * φ₁ u b = 0 := by
  simpa [add_comm] using φ₁_mean u

lemma μ₁_sq_eq (u : Bool) : ∑ b : Bool, μ₁ u b * φ₁ u b ^ 2 = 1 := by
  have h := φ₁_sq_mean u
  simpa [sq, add_comm] using h

lemma w₁_sum_all (u : Bool) : ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ = 1 := by
  have h : ∀ b₁, ∑ b₂ : Bool, w₁ u b₁ b₂ = μ₁ u b₁ := by
    intro b₁; simpa [add_comm] using w₁_sum_right u b₁
  simp_rw [h, μ₁_sum_all]

lemma w₁_first_left (u : Bool) : ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₁ = 0 := by
  have h : ∀ b₁, (∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₁) = μ₁ u b₁ * φ₁ u b₁ := by
    intro b₁
    rw [← Finset.sum_mul]
    have hs : ∑ b₂ : Bool, w₁ u b₁ b₂ = μ₁ u b₁ := by simpa [add_comm] using w₁_sum_right u b₁
    rw [hs]
  simp_rw [h, μ₁_first_eq]

lemma w₁_first_right (u : Bool) : ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₂ = 0 := by
  rw [Finset.sum_comm]
  have h : ∀ b₂, (∑ b₁ : Bool, w₁ u b₁ b₂ * φ₁ u b₂) = μ₁ u b₂ * φ₁ u b₂ := by
    intro b₂
    rw [← Finset.sum_mul]
    have hsym : ∑ b₁ : Bool, w₁ u b₁ b₂ = ∑ b₁ : Bool, w₁ u b₂ b₁ :=
      Finset.sum_congr rfl (fun b₁ _ => w₁_symm u b₁ b₂)
    rw [hsym]
    have hs : ∑ b₁ : Bool, w₁ u b₂ b₁ = μ₁ u b₂ := by simpa [add_comm] using w₁_sum_right u b₂
    rw [hs]
  simp_rw [h, μ₁_first_eq]

lemma w₁_sq_left (u : Bool) : ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₁ ^ 2 = 1 := by
  have h : ∀ b₁, (∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₁ ^ 2) = μ₁ u b₁ * φ₁ u b₁ ^ 2 := by
    intro b₁
    rw [← Finset.sum_mul]
    have hs : ∑ b₂ : Bool, w₁ u b₁ b₂ = μ₁ u b₁ := by simpa [add_comm] using w₁_sum_right u b₁
    rw [hs]
  simp_rw [h, μ₁_sq_eq]

lemma w₁_sq_right (u : Bool) : ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * φ₁ u b₂ ^ 2 = 1 := by
  rw [Finset.sum_comm]
  have h : ∀ b₂, (∑ b₁ : Bool, w₁ u b₁ b₂ * φ₁ u b₂ ^ 2) = μ₁ u b₂ * φ₁ u b₂ ^ 2 := by
    intro b₂
    rw [← Finset.sum_mul]
    have hsym : ∑ b₁ : Bool, w₁ u b₁ b₂ = ∑ b₁ : Bool, w₁ u b₂ b₁ :=
      Finset.sum_congr rfl (fun b₁ _ => w₁_symm u b₁ b₂)
    rw [hsym]
    have hs : ∑ b₁ : Bool, w₁ u b₂ b₁ = μ₁ u b₂ := by simpa [add_comm] using w₁_sum_right u b₂
    rw [hs]
  simp_rw [h, μ₁_sq_eq]

lemma w₁_cross_eq (u : Bool) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * (φ₁ u b₁ * φ₁ u b₂) = -(1 / 3 : ℝ) := by
  have h := φ₁_w₁_corr u
  simp only [Fintype.sum_bool]
  linarith

lemma lindeberg_two_bit_psi (β : ℝ) (hβ : 0 < β) (u1 u2 : Bool) (A₁ B₁ A₂ B₂ : ℝ) :
    |(∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Psi β (A₁ + φ₁ u1 b₁ * B₁) (A₂ + φ₁ u1 b₂ * B₂)) -
     (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Psi β (A₁ + φ₁ u2 b₁ * B₁) (A₂ + φ₁ u2 b₂ * B₂))| ≤
      2 * (4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4)) := by
  let Q : ℝ → ℝ → ℝ := fun da db =>
    Psi β A₁ A₂ + zp β A₁ * zeta β A₂ * da + zeta β A₁ * zp β A₂ * db +
    (1 / 2) * zpp β A₁ * zeta β A₂ * da ^ 2 + zp β A₁ * zp β A₂ * da * db +
    (1 / 2) * zeta β A₁ * zpp β A₂ * db ^ 2
  have hQ_eval : ∀ u : Bool,
      ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂) =
      Psi β A₁ A₂ + (1 / 2) * zpp β A₁ * zeta β A₂ * B₁ ^ 2 +
      (-(1 / 3 : ℝ)) * zp β A₁ * zp β A₂ * B₁ * B₂ +
      (1 / 2) * zeta β A₁ * zpp β A₂ * B₂ ^ 2 := by
    intro u
    have hexp : ∀ b₁ b₂,
        w₁ u b₁ b₂ * Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂) =
        Psi β A₁ A₂ * w₁ u b₁ b₂ +
        (zp β A₁ * zeta β A₂ * B₁) * (w₁ u b₁ b₂ * φ₁ u b₁) +
        (zeta β A₁ * zp β A₂ * B₂) * (w₁ u b₁ b₂ * φ₁ u b₂) +
        ((1 / 2) * zpp β A₁ * zeta β A₂ * B₁ ^ 2) * (w₁ u b₁ b₂ * φ₁ u b₁ ^ 2) +
        (zp β A₁ * zp β A₂ * B₁ * B₂) * (w₁ u b₁ b₂ * (φ₁ u b₁ * φ₁ u b₂)) +
        ((1 / 2) * zeta β A₁ * zpp β A₂ * B₂ ^ 2) * (w₁ u b₁ b₂ * φ₁ u b₂ ^ 2) := by
      intro b₁ b₂; dsimp only [Q]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [w₁_sum_all, w₁_first_left, w₁_first_right, w₁_sq_left, w₁_cross_eq, w₁_sq_right]
    ring
  have hQ_eq :
      ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Q (φ₁ u1 b₁ * B₁) (φ₁ u1 b₂ * B₂) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Q (φ₁ u2 b₁ * B₁) (φ₁ u2 b₂ * B₂) := by
    rw [hQ_eval u1, hQ_eval u2]
  have hstep : ∀ u : Bool,
      |(∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂)) -
       (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂))| ≤
      (4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4)) := by
    intro u
    have hrew : (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂)) -
        (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ * Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂)) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ *
          (Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂) - Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂)) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hrew]
    calc
      |∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ *
          (Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂) - Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂))|
        ≤ ∑ b₁ : Bool, |∑ b₂ : Bool, w₁ u b₁ b₂ *
            (Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂) - Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b₁ : Bool, ∑ b₂ : Bool, |w₁ u b₁ b₂ *
            (Psi β (A₁ + φ₁ u b₁ * B₁) (A₂ + φ₁ u b₂ * B₂) - Q (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂))| :=
          Finset.sum_le_sum (fun b₁ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ *
            ((4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4))) := by
          refine Finset.sum_le_sum (fun b₁ _ => Finset.sum_le_sum (fun b₂ _ => ?_))
          have hw0 : 0 ≤ w₁ u b₁ b₂ := (w₁_nonneg u b₁ b₂)
          rw [abs_mul, abs_of_nonneg hw0]
          refine mul_le_mul_of_nonneg_left ?_ hw0
          have ht := psi_taylor2_bound hβ A₁ A₂ (φ₁ u b₁ * B₁) (φ₁ u b₂ * B₂)
          dsimp only [Q]
          have hc1 : |φ₁ u b₁ * B₁| ^ 3 ≤ 8 * |B₁| ^ 3 := by
            rw [abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (φ₁_abs_cube_le u b₁) (by positivity)
          have hc2 : |φ₁ u b₂ * B₂| ^ 3 ≤ 8 * |B₂| ^ 3 := by
            rw [abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (φ₁_abs_cube_le u b₂) (by positivity)
          have hq1 : |φ₁ u b₁ * B₁| ^ 4 ≤ 16 * |B₁| ^ 4 := by
            rw [abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (φ₁_abs_pow4_le u b₁) (by positivity)
          have hq2 : |φ₁ u b₂ * B₂| ^ 4 ≤ 16 * |B₂| ^ 4 := by
            rw [abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (φ₁_abs_pow4_le u b₂) (by positivity)
          have hrem : |φ₁ u b₁ * B₁| ^ 3 + |φ₁ u b₂ * B₂| ^ 3 +
              |φ₁ u b₁ * B₁| ^ 4 + |φ₁ u b₂ * B₂| ^ 4 ≤
              8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4) := by linarith
          have hC : 0 ≤ 4 / β ^ 2 + 2 / β := by positivity
          exact ht.trans (mul_le_mul_of_nonneg_left hrem hC)
      _ = (4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4)) := by
          calc
            ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂ *
                ((4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4)))
              = ∑ b₁ : Bool, (∑ b₂ : Bool, w₁ u b₁ b₂) *
                  ((4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4))) := by
                  refine Finset.sum_congr rfl (fun b₁ _ => by rw [← Finset.sum_mul])
            _ = (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u b₁ b₂) *
                  ((4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4))) := by
                  rw [← Finset.sum_mul]
            _ = (4 / β ^ 2 + 2 / β) * (8 * (|B₁| ^ 3 + |B₂| ^ 3) + 16 * (|B₁| ^ 4 + |B₂| ^ 4)) := by
                  rw [w₁_sum_all, one_mul]
  have htri :
      |(∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Psi β (A₁ + φ₁ u1 b₁ * B₁) (A₂ + φ₁ u1 b₂ * B₂)) -
       (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Psi β (A₁ + φ₁ u2 b₁ * B₁) (A₂ + φ₁ u2 b₂ * B₂))| ≤
      |(∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Psi β (A₁ + φ₁ u1 b₁ * B₁) (A₂ + φ₁ u1 b₂ * B₂)) -
       (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Q (φ₁ u1 b₁ * B₁) (φ₁ u1 b₂ * B₂))| +
      |(∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Psi β (A₁ + φ₁ u2 b₁ * B₁) (A₂ + φ₁ u2 b₂ * B₂)) -
       (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Q (φ₁ u2 b₁ * B₁) (φ₁ u2 b₂ * B₂))| := by
    have hsplit : (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Psi β (A₁ + φ₁ u1 b₁ * B₁) (A₂ + φ₁ u1 b₂ * B₂)) -
        (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Psi β (A₁ + φ₁ u2 b₁ * B₁) (A₂ + φ₁ u2 b₂ * B₂)) =
        ((∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Psi β (A₁ + φ₁ u1 b₁ * B₁) (A₂ + φ₁ u1 b₂ * B₂)) -
         (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u1 b₁ b₂ * Q (φ₁ u1 b₁ * B₁) (φ₁ u1 b₂ * B₂))) -
        ((∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Psi β (A₁ + φ₁ u2 b₁ * B₁) (A₂ + φ₁ u2 b₂ * B₂)) -
         (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ u2 b₁ b₂ * Q (φ₁ u2 b₁ * B₁) (φ₁ u2 b₂ * B₂))) := by
      rw [hQ_eq]; ring
    rw [hsplit]
    exact abs_sub _ _
  linarith [htri, hstep u1, hstep u2]

lemma lindeberg_one_bit_zeta (β : ℝ) (hβ : 0 < β) (u1 u2 : Bool) (A B : ℝ) :
    |(∑ b : Bool, μ₁ u1 b * zeta β (A + φ₁ u1 b * B)) -
     (∑ b : Bool, μ₁ u2 b * zeta β (A + φ₁ u2 b * B))| ≤
      2 * (4 / β ^ 2) * (8 * |B| ^ 3) := by
  let Q : ℝ → ℝ := fun da => zeta β A + zp β A * da + (1 / 2) * zpp β A * da ^ 2
  have hQ_eval : ∀ u : Bool,
      ∑ b : Bool, μ₁ u b * Q (φ₁ u b * B) = zeta β A + (1 / 2) * zpp β A * B ^ 2 := by
    intro u
    have hexp : ∀ b, μ₁ u b * Q (φ₁ u b * B) =
        zeta β A * μ₁ u b + (zp β A * B) * (μ₁ u b * φ₁ u b) +
        ((1 / 2) * zpp β A * B ^ 2) * (μ₁ u b * φ₁ u b ^ 2) := fun b => by dsimp only [Q]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, μ₁_sum_all, μ₁_first_eq, μ₁_sq_eq]
    ring
  have hstep : ∀ u : Bool,
      |(∑ b : Bool, μ₁ u b * zeta β (A + φ₁ u b * B)) -
       (∑ b : Bool, μ₁ u b * Q (φ₁ u b * B))| ≤ (4 / β ^ 2) * (8 * |B| ^ 3) := by
    intro u
    have hrew : (∑ b : Bool, μ₁ u b * zeta β (A + φ₁ u b * B)) -
        (∑ b : Bool, μ₁ u b * Q (φ₁ u b * B)) =
        ∑ b : Bool, μ₁ u b * (zeta β (A + φ₁ u b * B) - Q (φ₁ u b * B)) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hrew]
    calc
      |∑ b : Bool, μ₁ u b * (zeta β (A + φ₁ u b * B) - Q (φ₁ u b * B))|
        ≤ ∑ b : Bool, |μ₁ u b * (zeta β (A + φ₁ u b * B) - Q (φ₁ u b * B))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Bool, μ₁ u b * ((4 / β ^ 2) * (8 * |B| ^ 3)) := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          have hμ0 : 0 ≤ μ₁ u b := (μ₁_pos u b).le
          rw [abs_mul, abs_of_nonneg hμ0]
          refine mul_le_mul_of_nonneg_left ?_ hμ0
          have ht := (zeta_taylor2_bound hβ).2 A (φ₁ u b * B)
          dsimp only [Q]
          have hc : |φ₁ u b * B| ^ 3 ≤ 8 * |B| ^ 3 := by
            rw [abs_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (φ₁_abs_cube_le u b) (by positivity)
          exact ht.trans (mul_le_mul_of_nonneg_left hc (by positivity))
      _ = (4 / β ^ 2) * (8 * |B| ^ 3) := by
          rw [← Finset.sum_mul, μ₁_sum_all, one_mul]
  have hQ_eq : ∑ b : Bool, μ₁ u1 b * Q (φ₁ u1 b * B) = ∑ b : Bool, μ₁ u2 b * Q (φ₁ u2 b * B) := by
    rw [hQ_eval u1, hQ_eval u2]
  have hsplit : (∑ b : Bool, μ₁ u1 b * zeta β (A + φ₁ u1 b * B)) -
      (∑ b : Bool, μ₁ u2 b * zeta β (A + φ₁ u2 b * B)) =
      ((∑ b : Bool, μ₁ u1 b * zeta β (A + φ₁ u1 b * B)) - (∑ b : Bool, μ₁ u1 b * Q (φ₁ u1 b * B))) -
      ((∑ b : Bool, μ₁ u2 b * zeta β (A + φ₁ u2 b * B)) - (∑ b : Bool, μ₁ u2 b * Q (φ₁ u2 b * B))) := by
    rw [hQ_eq]; ring
  rw [hsplit]
  have htri := abs_sub
    ((∑ b : Bool, μ₁ u1 b * zeta β (A + φ₁ u1 b * B)) - (∑ b : Bool, μ₁ u1 b * Q (φ₁ u1 b * B)))
    ((∑ b : Bool, μ₁ u2 b * zeta β (A + φ₁ u2 b * B)) - (∑ b : Bool, μ₁ u2 b * Q (φ₁ u2 b * B)))
  linarith [htri, hstep u1, hstep u2]

noncomputable def evalPoly {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (c : Finset (Fin n) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∑ T ∈ S.powerset, c T * χGen u T x

lemma fhat_evalPoly {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (c : Finset (Fin n) → ℝ) {T : Finset (Fin n)} (hT : T ∈ S.powerset) :
    fhat u S (evalPoly u S c) T = c T := by
  rw [fhat, ipGen]
  dsimp only [evalPoly]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ U ∈ S.powerset,
      (∑ x ∈ cubeOn S, μGen u S x * (c U * χGen u U x) * χGen u T x) =
      if U = T then c T else 0 := by
    intro U hU
    have hfac : ∀ x ∈ cubeOn S,
        μGen u S x * (c U * χGen u U x) * χGen u T x =
        c U * (μGen u S x * χGen u U x * χGen u T x) := fun x _ => by ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have hor := χGen_orthonormal u S (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hT)
    simp only [ipGen] at hor
    rw [hor]
    split_ifs with heq
    · subst heq; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  simp [hT]

lemma InfGen_evalPoly {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (c : Finset (Fin n) → ℝ) (i : Fin n) :
    InfGen u S i (evalPoly u S c) = ∑ T ∈ S.powerset, if i ∈ T then c T ^ 2 else 0 := by
  simp only [InfGen]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  split_ifs
  · rw [fhat_evalPoly u S c hT]
  · rfl

lemma ipGen_evalPoly {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (c : Finset (Fin n) → ℝ) :
    ipGen u S (evalPoly u S c) (evalPoly u S c) = ∑ T ∈ S.powerset, c T ^ 2 := by
  rw [parseval]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [fhat_evalPoly u S c hT]; ring

noncomputable def polyA {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ T ∈ S.powerset with a ∉ T, c T * χGen u T x

noncomputable def polyB {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ T ∈ S.powerset with a ∈ T, c T * χGen u (T.erase a) x

lemma evalPoly_setBit {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (c : Finset (Fin n) → ℝ) (b : Bool) (x : Fin n → Bool) :
    evalPoly u S c (setBit a b x) =
      polyA u S a c x + φ₁ (u a) b * polyB u S a c x := by
  unfold evalPoly polyA polyB
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => a ∈ T), add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun T hT => ?_)
    have haT : a ∉ T := (Finset.mem_filter.mp hT).2
    congr 1
    rw [χGen, χGen]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => haT (h ▸ hi)
    simp [setBit, hia]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have haT : a ∈ T := (Finset.mem_filter.mp hT).2
    rw [χGen, ← Finset.mul_prod_erase T _ haT, χGen]
    have hprod : ∏ i ∈ T.erase a, φ₁ (u i) (setBit a b x i) =
        ∏ i ∈ T.erase a, φ₁ (u i) (x i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [setBit, (Finset.mem_erase.mp hi).1]
    rw [hprod]
    simp [setBit]
    ring

lemma polyA_update {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (v : Bool) (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) :
    polyA (Function.update u a v) S a c x = polyA u S a c x := by
  unfold polyA
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have haT : a ∉ T := (Finset.mem_filter.mp hT).2
  congr 1
  rw [χGen, χGen]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hia : i ≠ a := fun h => haT (h ▸ hi)
  simp [hia]

lemma polyB_update {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (v : Bool) (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) :
    polyB (Function.update u a v) S a c x = polyB u S a c x := by
  unfold polyB
  refine Finset.sum_congr rfl (fun T _ => ?_)
  congr 1
  rw [χGen, χGen]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp [Function.update, (Finset.mem_erase.mp hi).1]

lemma polyB_setBit {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (c : Finset (Fin n) → ℝ) (b : Bool) (x : Fin n → Bool) :
    polyB u S a c (setBit a b x) = polyB u S a c x := by
  unfold polyB
  refine Finset.sum_congr rfl (fun T _ => ?_)
  congr 1
  rw [χGen, χGen]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp [setBit, (Finset.mem_erase.mp hi).1]

lemma polyB_eq_evalPoly {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n))
    (a : Fin n) (c : Finset (Fin n) → ℝ) :
    polyB u S a c =
      evalPoly u S (fun U => if a ∉ U ∧ insert a U ∈ S.powerset then c (insert a U) else 0) := by
  ext x
  unfold polyB evalPoly
  symm
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun U => a ∉ U ∧ insert a U ∈ S.powerset)]
  have hzero : ∑ U ∈ S.powerset with ¬ (a ∉ U ∧ insert a U ∈ S.powerset),
      (if a ∉ U ∧ insert a U ∈ S.powerset then c (insert a U) else 0) * χGen u U x = 0 := by
    refine Finset.sum_eq_zero (fun U hU => ?_)
    have hnot := (Finset.mem_filter.mp hU).2
    rw [if_neg hnot]; ring
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun U _ => insert a U) ?_ ?_ ?_ ?_
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨_, _, hins⟩
    exact Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self a U⟩
  · intro U₁ hU₁ U₂ hU₂ heq
    have ha1 := (Finset.mem_filter.mp hU₁).2.1
    have ha2 := (Finset.mem_filter.mp hU₂).2.1
    have h := congrArg (fun V => V.erase a) heq
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTS, haT⟩
    refine ⟨T.erase a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset a T).trans (Finset.mem_powerset.mp hTS)),
      Finset.notMem_erase a T, by rwa [Finset.insert_erase haT]⟩, ?_⟩
    exact Finset.insert_erase haT
  · intro U hU
    have hcond := (Finset.mem_filter.mp hU).2
    dsimp only; rw [if_pos hcond, Finset.erase_insert hcond.1]

lemma EGen_polyB_pow4 {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n)) (a : Fin n) (d : ℕ)
    (c : Finset (Fin n) → ℝ) (hdeg : ∀ T ∈ S.powerset, d < T.card → c T = 0) :
    EGen u S (fun x => polyB u S a c x ^ 4) ≤
      (3 : ℝ) ^ (4 * d) * InfGen u S a (evalPoly u S c) ^ 2 := by
  let c' : Finset (Fin n) → ℝ := fun U =>
    if a ∉ U ∧ insert a U ∈ S.powerset then c (insert a U) else 0
  have hpeq : polyB u S a c = evalPoly u S c' := polyB_eq_evalPoly u S a c
  have hdegB : ∀ U ∈ S.powerset, d < U.card → fhat u S (polyB u S a c) U = 0 := by
    intro U hU hUd
    rw [hpeq, fhat_evalPoly u S c' hU]
    dsimp only [c']
    split_ifs with hc
    · have hgt : d < (insert a U).card := by
        rw [Finset.card_insert_of_notMem hc.1]; omega
      exact hdeg (insert a U) hc.2 hgt
    · rfl
  have hh := hyper_deg_four u S d (polyB u S a c) hdegB
  have hip : ipGen u S (polyB u S a c) (polyB u S a c) = InfGen u S a (evalPoly u S c) := by
    rw [hpeq, ipGen_evalPoly, InfGen_evalPoly]
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun U => a ∉ U ∧ insert a U ∈ S.powerset)]
    have hz1 : ∑ U ∈ S.powerset with ¬ (a ∉ U ∧ insert a U ∈ S.powerset), c' U ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun U hU => ?_)
      have hnot := (Finset.mem_filter.mp hU).2
      dsimp only [c']; rw [if_neg hnot]; ring
    rw [hz1, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => a ∈ T)]
    have hz2 : ∑ T ∈ S.powerset with ¬ (a ∈ T), (if a ∈ T then c T ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun T hT => ?_)
      simp [(Finset.mem_filter.mp hT).2]
    rw [hz2, add_zero]
    symm
    refine Finset.sum_bij (fun U _ => insert a U) ?_ ?_ ?_ ?_
    · intro U hU
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).2.2, Finset.mem_insert_self a U⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h := congrArg (fun V => V.erase a) heq
      simpa [Finset.erase_insert (Finset.mem_filter.mp hU₁).2.1,
        Finset.erase_insert (Finset.mem_filter.mp hU₂).2.1] using h
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTS, haT⟩
      refine ⟨T.erase a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset a T).trans (Finset.mem_powerset.mp hTS)),
        Finset.notMem_erase a T, by rwa [Finset.insert_erase haT]⟩, Finset.insert_erase haT⟩
    · intro U hU
      have hc := (Finset.mem_filter.mp hU).2
      dsimp only [c']; rw [if_pos hc, if_pos (Finset.mem_insert_self a U)]
  rwa [hip] at hh

lemma EGen_polyB_abs_cube {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n)) (a : Fin n) (d : ℕ)
    (c : Finset (Fin n) → ℝ) (hdeg : ∀ T ∈ S.powerset, d < T.card → c T = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hinf : InfGen u S a (evalPoly u S c) ≤ τ) :
    EGen u S (fun x => |polyB u S a c x| ^ 3) ≤
      (3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen u S a (evalPoly u S c) := by
  let f := polyB u S a c
  have hf4 := EGen_polyB_pow4 u S a d c hdeg
  have hip : ipGen u S f f = InfGen u S a (evalPoly u S c) := by
    let c' : Finset (Fin n) → ℝ := fun U =>
      if a ∉ U ∧ insert a U ∈ S.powerset then c (insert a U) else 0
    have hpeq : f = evalPoly u S c' := polyB_eq_evalPoly u S a c
    rw [hpeq, ipGen_evalPoly, InfGen_evalPoly]
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun U => a ∉ U ∧ insert a U ∈ S.powerset)]
    have hz1 : ∑ U ∈ S.powerset with ¬ (a ∉ U ∧ insert a U ∈ S.powerset), c' U ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun U hU => ?_)
      have hnot := (Finset.mem_filter.mp hU).2
      dsimp only [c']; rw [if_neg hnot]; ring
    rw [hz1, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => a ∈ T)]
    have hz2 : ∑ T ∈ S.powerset with ¬ (a ∈ T), (if a ∈ T then c T ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun T hT => ?_)
      simp [(Finset.mem_filter.mp hT).2]
    rw [hz2, add_zero]
    symm
    refine Finset.sum_bij (fun U _ => insert a U) ?_ ?_ ?_ ?_
    · intro U hU
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).2.2, Finset.mem_insert_self a U⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h := congrArg (fun V => V.erase a) heq
      simpa [Finset.erase_insert (Finset.mem_filter.mp hU₁).2.1,
        Finset.erase_insert (Finset.mem_filter.mp hU₂).2.1] using h
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTS, haT⟩
      refine ⟨T.erase a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset a T).trans (Finset.mem_powerset.mp hTS)),
        Finset.notMem_erase a T, by rwa [Finset.insert_erase haT]⟩, Finset.insert_erase haT⟩
    · intro U hU
      have hc := (Finset.mem_filter.mp hU).2
      dsimp only [c']; rw [if_pos hc, if_pos (Finset.mem_insert_self a U)]
  have hcs : EGen u S (fun x => |f x| ^ 3) ^ 2 ≤ ipGen u S f f * EGen u S (fun x => f x ^ 4) := by
    have hrew : EGen u S (fun x => |f x| ^ 3) =
        ∑ x ∈ cubeOn S, (Real.sqrt (μGen u S x) * |f x|) * (Real.sqrt (μGen u S x) * f x ^ 2) := by
      unfold EGen
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hsq : Real.sqrt (μGen u S x) * Real.sqrt (μGen u S x) = μGen u S x :=
        Real.mul_self_sqrt (μGen_nonneg u S x)
      have h3 : |f x| ^ 3 = |f x| * f x ^ 2 := by
        rw [pow_succ', sq_abs]
      calc
        μGen u S x * |f x| ^ 3
          = (Real.sqrt (μGen u S x) * Real.sqrt (μGen u S x)) * (|f x| * f x ^ 2) := by rw [hsq, h3]
        _ = (Real.sqrt (μGen u S x) * |f x|) * (Real.sqrt (μGen u S x) * f x ^ 2) := by ring
    rw [hrew]
    have hq := Finset.sum_mul_sq_le_sq_mul_sq (cubeOn S)
      (fun x => Real.sqrt (μGen u S x) * |f x|) (fun x => Real.sqrt (μGen u S x) * f x ^ 2)
    have hl : ∑ x ∈ cubeOn S, (Real.sqrt (μGen u S x) * |f x|) ^ 2 = ipGen u S f f := by
      unfold ipGen
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_pow, Real.sq_sqrt (μGen_nonneg u S x), sq_abs]; ring
    have hr : ∑ x ∈ cubeOn S, (Real.sqrt (μGen u S x) * f x ^ 2) ^ 2 = EGen u S (fun x => f x ^ 4) := by
      unfold EGen
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_pow, Real.sq_sqrt (μGen_nonneg u S x)]; ring
    rwa [hl, hr] at hq
  have hinf0 : 0 ≤ InfGen u S a (evalPoly u S c) :=
    Finset.sum_nonneg (fun T _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
  have hsq_le : EGen u S (fun x => |f x| ^ 3) ^ 2 ≤
      ((3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen u S a (evalPoly u S c)) ^ 2 := by
    calc
      EGen u S (fun x => |f x| ^ 3) ^ 2
        ≤ ipGen u S f f * EGen u S (fun x => f x ^ 4) := hcs
      _ ≤ InfGen u S a (evalPoly u S c) * ((3 : ℝ) ^ (4 * d) * InfGen u S a (evalPoly u S c) ^ 2) := by
          rw [hip]
          exact mul_le_mul_of_nonneg_left hf4 hinf0
      _ = (3 : ℝ) ^ (4 * d) * InfGen u S a (evalPoly u S c) * InfGen u S a (evalPoly u S c) ^ 2 := by ring
      _ ≤ (3 : ℝ) ^ (4 * d) * τ * InfGen u S a (evalPoly u S c) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinf (by positivity)) (sq_nonneg _)
      _ = ((3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen u S a (evalPoly u S c)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hτ, ← pow_mul]
          ring_nf
  have hl0 : 0 ≤ EGen u S (fun x => |f x| ^ 3) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (μGen_nonneg u S x) (by positivity))
  have hr0 : 0 ≤ (3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen u S a (evalPoly u S c) := by positivity
  exact (sq_le_sq₀ hl0 hr0).mp hsq_le

lemma EGen_polyB_erase {n : ℕ} (u : Fin n → Bool) (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S)
    (c : Finset (Fin n) → ℝ) (k : ℕ) :
    EGen u (S.erase a) (fun x => |polyB u S a c x| ^ k) =
      EGen u S (fun x => |polyB u S a c x| ^ k) := by
  let S₀ := S.erase a
  have ha₀ : a ∉ S₀ := Finset.notMem_erase a S
  have hS : insert a S₀ = S := Finset.insert_erase ha
  have hgoal : EGen u S₀ (fun x => |polyB u S a c x| ^ k) =
      EGen u (insert a S₀) (fun x => |polyB u S a c x| ^ k) := by
    conv_rhs => rw [EGen, sum_cubeOn_insert ha₀]
    have hterm : ∀ x ∈ cubeOn S₀,
        μGen u (insert a S₀) (setBit a false x) * |polyB u S a c (setBit a false x)| ^ k +
        μGen u (insert a S₀) (setBit a true x) * |polyB u S a c (setBit a true x)| ^ k =
        μGen u S₀ x * |polyB u S a c x| ^ k := by
      intro x _
      rw [μGen_insert_setBit u ha₀ false, μGen_insert_setBit u ha₀ true,
        polyB_setBit, polyB_setBit]
      have hsum : μ₁ (u a) false + μ₁ (u a) true = 1 := by simpa [add_comm] using μ₁_sum_all (u a)
      calc
        μ₁ (u a) false * μGen u S₀ x * |polyB u S a c x| ^ k +
            μ₁ (u a) true * μGen u S₀ x * |polyB u S a c x| ^ k
          = (μ₁ (u a) false + μ₁ (u a) true) * (μGen u S₀ x * |polyB u S a c x| ^ k) := by ring
        _ = μGen u S₀ x * |polyB u S a c x| ^ k := by rw [hsum, one_mul]
    rw [Finset.sum_congr rfl hterm]
    rfl
  rwa [hS] at hgoal

lemma lindeberg_step_edge {n : ℕ} (β : ℝ) (hβ : 0 < β) (u : Fin n → Bool) (S : Finset (Fin n))
    {a : Fin n} (ha : a ∈ S) (v : Bool) (c₁ c₂ : Finset (Fin n) → ℝ) :
    let u' := Function.update u a v
    |edgeGen u' S (fun x => zeta β (evalPoly u' S c₁ x)) (fun y => zeta β (evalPoly u' S c₂ y)) -
     edgeGen u S (fun x => zeta β (evalPoly u S c₁ x)) (fun y => zeta β (evalPoly u S c₂ y))| ≤
      2 * (4 / β ^ 2 + 2 / β) *
        (8 * (EGen u S (fun x => |polyB u S a c₁ x| ^ 3) + EGen u S (fun y => |polyB u S a c₂ y| ^ 3)) +
         16 * (EGen u S (fun x => |polyB u S a c₁ x| ^ 4) + EGen u S (fun y => |polyB u S a c₂ y| ^ 4))) := by
  intro u'
  let S₀ := S.erase a
  have ha₀ : a ∉ S₀ := Finset.notMem_erase a S
  have hS : insert a S₀ = S := Finset.insert_erase ha
  have hw₀ : ∀ x₀ y₀, wGen u' S₀ x₀ y₀ = wGen u S₀ x₀ y₀ := by
    intro x₀ y₀
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    simp [u', hia]
  have hrewrite : ∀ w : Fin n → Bool,
      (∀ i ∈ S₀, w i = u i) →
      edgeGen w S (fun x => zeta β (evalPoly w S c₁ x)) (fun y => zeta β (evalPoly w S c₂ y)) =
      ∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
        ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (w a) b₁ b₂ *
          Psi β (polyA u S a c₁ x₀ + φ₁ (w a) b₁ * polyB u S a c₁ x₀)
                (polyA u S a c₂ y₀ + φ₁ (w a) b₂ * polyB u S a c₂ y₀) := by
    intro w hw
    rw [edgeGen]
    conv_lhs => rw [← hS]
    rw [sum_cubeOn_insert ha₀]
    have hx_split : ∀ x₀ ∈ cubeOn S₀,
        (∑ y ∈ cubeOn (insert a S₀),
          wGen w (insert a S₀) (setBit a false x₀) y *
            zeta β (evalPoly w (insert a S₀) c₁ (setBit a false x₀)) *
            zeta β (evalPoly w (insert a S₀) c₂ y)) +
        (∑ y ∈ cubeOn (insert a S₀),
          wGen w (insert a S₀) (setBit a true x₀) y *
            zeta β (evalPoly w (insert a S₀) c₁ (setBit a true x₀)) *
            zeta β (evalPoly w (insert a S₀) c₂ y)) =
        ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
          ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (w a) b₁ b₂ *
            Psi β (polyA u S a c₁ x₀ + φ₁ (w a) b₁ * polyB u S a c₁ x₀)
                  (polyA u S a c₂ y₀ + φ₁ (w a) b₂ * polyB u S a c₂ y₀) := by
      intro x₀ _
      rw [sum_cubeOn_insert ha₀, sum_cubeOn_insert ha₀]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y₀ _ => ?_)
      have hterm_b : ∀ b₁ b₂,
          wGen w (insert a S₀) (setBit a b₁ x₀) (setBit a b₂ y₀) *
            zeta β (evalPoly w (insert a S₀) c₁ (setBit a b₁ x₀)) *
            zeta β (evalPoly w (insert a S₀) c₂ (setBit a b₂ y₀)) =
          wGen u S₀ x₀ y₀ * (w₁ (w a) b₁ b₂ *
            Psi β (polyA u S a c₁ x₀ + φ₁ (w a) b₁ * polyB u S a c₁ x₀)
                  (polyA u S a c₂ y₀ + φ₁ (w a) b₂ * polyB u S a c₂ y₀)) := by
        intro b₁ b₂
        have hwg : wGen w (insert a S₀) (setBit a b₁ x₀) (setBit a b₂ y₀) =
            w₁ (w a) b₁ b₂ * wGen u S₀ x₀ y₀ := by
          rw [wGen, Finset.prod_insert ha₀, wGen]
          congr 1
          · simp [setBit]
          · refine Finset.prod_congr rfl (fun i hi => ?_)
            have hia : i ≠ a := Finset.ne_of_mem_erase hi
            simp [setBit, hia, hw i hi]
        have hep1 : evalPoly w (insert a S₀) c₁ (setBit a b₁ x₀) =
            polyA u S a c₁ x₀ + φ₁ (w a) b₁ * polyB u S a c₁ x₀ := by
          rw [hS, evalPoly_setBit]
          have hA : polyA w S a c₁ x₀ = polyA u S a c₁ x₀ := by
            unfold polyA; refine Finset.sum_congr rfl (fun T hT => ?_)
            have haT : a ∉ T := (Finset.mem_filter.mp hT).2
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            congr 1; rw [χGen, χGen]
            refine Finset.prod_congr rfl (fun i hi => ?_)
            have hia : i ≠ a := fun h => haT (h ▸ hi)
            rw [hw i (Finset.mem_erase.mpr ⟨hia, hTS hi⟩)]
          have hB : polyB w S a c₁ x₀ = polyB u S a c₁ x₀ := by
            unfold polyB; refine Finset.sum_congr rfl (fun T hT => ?_)
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            congr 1; rw [χGen, χGen]
            refine Finset.prod_congr rfl (fun i hi => ?_)
            rw [hw i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, hTS (Finset.mem_erase.mp hi).2⟩)]
          rw [hA, hB]
        have hep2 : evalPoly w (insert a S₀) c₂ (setBit a b₂ y₀) =
            polyA u S a c₂ y₀ + φ₁ (w a) b₂ * polyB u S a c₂ y₀ := by
          rw [hS, evalPoly_setBit]
          have hA : polyA w S a c₂ y₀ = polyA u S a c₂ y₀ := by
            unfold polyA; refine Finset.sum_congr rfl (fun T hT => ?_)
            have haT : a ∉ T := (Finset.mem_filter.mp hT).2
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            congr 1; rw [χGen, χGen]
            refine Finset.prod_congr rfl (fun i hi => ?_)
            have hia : i ≠ a := fun h => haT (h ▸ hi)
            rw [hw i (Finset.mem_erase.mpr ⟨hia, hTS hi⟩)]
          have hB : polyB w S a c₂ y₀ = polyB u S a c₂ y₀ := by
            unfold polyB; refine Finset.sum_congr rfl (fun T hT => ?_)
            have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            congr 1; rw [χGen, χGen]
            refine Finset.prod_congr rfl (fun i hi => ?_)
            rw [hw i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, hTS (Finset.mem_erase.mp hi).2⟩)]
          rw [hA, hB]
        rw [hwg, hep1, hep2]
        simp only [Psi]
        ring
      simp only [Fintype.sum_bool, hterm_b]
      ring
    exact Finset.sum_congr rfl hx_split
  rw [hrewrite u' (fun i hi => by simp [u', Finset.ne_of_mem_erase hi]),
      hrewrite u (fun _ _ => rfl)]
  have hsub_sum :
      (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
        ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (u' a) b₁ b₂ *
          Psi β (polyA u S a c₁ x₀ + φ₁ (u' a) b₁ * polyB u S a c₁ x₀)
                (polyA u S a c₂ y₀ + φ₁ (u' a) b₂ * polyB u S a c₂ y₀)) -
      (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
        ∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (u a) b₁ b₂ *
          Psi β (polyA u S a c₁ x₀ + φ₁ (u a) b₁ * polyB u S a c₁ x₀)
                (polyA u S a c₂ y₀ + φ₁ (u a) b₂ * polyB u S a c₂ y₀)) =
      ∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
        ((∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (u' a) b₁ b₂ *
            Psi β (polyA u S a c₁ x₀ + φ₁ (u' a) b₁ * polyB u S a c₁ x₀)
                  (polyA u S a c₂ y₀ + φ₁ (u' a) b₂ * polyB u S a c₂ y₀)) -
         (∑ b₁ : Bool, ∑ b₂ : Bool, w₁ (u a) b₁ b₂ *
            Psi β (polyA u S a c₁ x₀ + φ₁ (u a) b₁ * polyB u S a c₁ x₀)
                  (polyA u S a c₂ y₀ + φ₁ (u a) b₂ * polyB u S a c₂ y₀))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x₀ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun y₀ _ => by ring)
  rw [hsub_sum]
  calc
    |∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * _|
      ≤ ∑ x₀ ∈ cubeOn S₀, |∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, |wGen u S₀ x₀ y₀ * _| :=
        Finset.sum_le_sum (fun x₀ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
          (2 * (4 / β ^ 2 + 2 / β) *
            (8 * (|polyB u S a c₁ x₀| ^ 3 + |polyB u S a c₂ y₀| ^ 3) +
             16 * (|polyB u S a c₁ x₀| ^ 4 + |polyB u S a c₂ y₀| ^ 4))) := by
        refine Finset.sum_le_sum (fun x₀ _ => Finset.sum_le_sum (fun y₀ _ => ?_))
        have hw0 : 0 ≤ wGen u S₀ x₀ y₀ := Finset.prod_nonneg (fun i _ => w₁_nonneg (u i) (x₀ i) (y₀ i))
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_left (lindeberg_two_bit_psi β hβ (u' a) (u a)
          (polyA u S a c₁ x₀) (polyB u S a c₁ x₀) (polyA u S a c₂ y₀) (polyB u S a c₂ y₀)) hw0
    _ = 2 * (4 / β ^ 2 + 2 / β) *
          (8 * (EGen u S₀ (fun x => |polyB u S a c₁ x| ^ 3) +
                EGen u S₀ (fun y => |polyB u S a c₂ y| ^ 3)) +
           16 * (EGen u S₀ (fun x => |polyB u S a c₁ x| ^ 4) +
                 EGen u S₀ (fun y => |polyB u S a c₂ y| ^ 4))) := by
        have hsplit_xy :
            ∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ *
              (2 * (4 / β ^ 2 + 2 / β) *
                (8 * (|polyB u S a c₁ x₀| ^ 3 + |polyB u S a c₂ y₀| ^ 3) +
                 16 * (|polyB u S a c₁ x₀| ^ 4 + |polyB u S a c₂ y₀| ^ 4))) =
            2 * (4 / β ^ 2 + 2 / β) *
              (8 * ((∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ 3) +
                    (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ 3)) +
               16 * ((∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ 4) +
                     (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ 4))) := by
          have hexp : ∀ x₀ y₀,
              wGen u S₀ x₀ y₀ * (2 * (4 / β ^ 2 + 2 / β) *
                (8 * (|polyB u S a c₁ x₀| ^ 3 + |polyB u S a c₂ y₀| ^ 3) +
                 16 * (|polyB u S a c₁ x₀| ^ 4 + |polyB u S a c₂ y₀| ^ 4))) =
              2 * (4 / β ^ 2 + 2 / β) *
                (8 * (wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ 3 + wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ 3) +
                 16 * (wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ 4 + wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ 4)) := by
            intro x₀ y₀; ring
          have sum2_add (f g : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
              ∑ i ∈ cubeOn S₀, ∑ j ∈ cubeOn S₀, (f i j + g i j) =
              (∑ i ∈ cubeOn S₀, ∑ j ∈ cubeOn S₀, f i j) + (∑ i ∈ cubeOn S₀, ∑ j ∈ cubeOn S₀, g i j) := by
            simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_congr rfl (fun x₀ _ => Finset.sum_congr rfl (fun y₀ _ => hexp x₀ y₀))]
          simp_rw [← Finset.mul_sum]
          rw [sum2_add]
          simp_rw [← Finset.mul_sum]
          rw [sum2_add, sum2_add]
        rw [hsplit_xy]
        have hm1 : ∀ k, (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ k) =
            EGen u S₀ (fun x => |polyB u S a c₁ x| ^ k) := by
          intro k
          have hrow : ∀ x₀, (∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₁ x₀| ^ k) =
              μGen u S₀ x₀ * |polyB u S a c₁ x₀| ^ k := by
            intro x₀; rw [← Finset.sum_mul, wGen_sum_right_aux]
          rw [Finset.sum_congr rfl (fun x₀ _ => hrow x₀)]; rfl
        have hm2 : ∀ k, (∑ x₀ ∈ cubeOn S₀, ∑ y₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ k) =
            EGen u S₀ (fun y => |polyB u S a c₂ y| ^ k) := by
          intro k
          rw [Finset.sum_comm]
          have hcol : ∀ y₀, (∑ x₀ ∈ cubeOn S₀, wGen u S₀ x₀ y₀ * |polyB u S a c₂ y₀| ^ k) =
              μGen u S₀ y₀ * |polyB u S a c₂ y₀| ^ k := by
            intro y₀; rw [← Finset.sum_mul, wGen_sum_left_aux]
          rw [Finset.sum_congr rfl (fun y₀ _ => hcol y₀)]; rfl
        rw [hm1 3, hm2 3, hm1 4, hm2 4]
    _ = _ := by
        rw [EGen_polyB_erase u S ha c₁ 3, EGen_polyB_erase u S ha c₂ 3,
            EGen_polyB_erase u S ha c₁ 4, EGen_polyB_erase u S ha c₂ 4]

lemma lindeberg_step_EGen {n : ℕ} (β : ℝ) (hβ : 0 < β) (u : Fin n → Bool) (S : Finset (Fin n))
    {a : Fin n} (ha : a ∈ S) (v : Bool) (c : Finset (Fin n) → ℝ) :
    let u' := Function.update u a v
    |EGen u' S (fun x => zeta β (evalPoly u' S c x)) -
     EGen u S (fun x => zeta β (evalPoly u S c x))| ≤
      2 * (4 / β ^ 2) * (8 * EGen u S (fun x => |polyB u S a c x| ^ 3)) := by
  intro u'
  let S₀ := S.erase a
  have ha₀ : a ∉ S₀ := Finset.notMem_erase a S
  have hS : insert a S₀ = S := Finset.insert_erase ha
  have hrewrite : ∀ w : Fin n → Bool,
      (∀ i ∈ S₀, w i = u i) →
      EGen w S (fun x => zeta β (evalPoly w S c x)) =
      ∑ x₀ ∈ cubeOn S₀, μGen u S₀ x₀ *
        ∑ b : Bool, μ₁ (w a) b * zeta β (polyA u S a c x₀ + φ₁ (w a) b * polyB u S a c x₀) := by
    intro w hw
    rw [EGen]
    conv_lhs => rw [← hS]
    rw [sum_cubeOn_insert ha₀]
    refine Finset.sum_congr rfl (fun x₀ _ => ?_)
    have hsub : ∀ b,
        μGen w (insert a S₀) (setBit a b x₀) * zeta β (evalPoly w (insert a S₀) c (setBit a b x₀)) =
        μGen u S₀ x₀ * (μ₁ (w a) b * zeta β (polyA u S a c x₀ + φ₁ (w a) b * polyB u S a c x₀)) := by
      intro b
      have hμ : μGen w (insert a S₀) (setBit a b x₀) = μ₁ (w a) b * μGen u S₀ x₀ := by
        rw [μGen, Finset.prod_insert ha₀, μGen]
        congr 1
        · simp [setBit]
        · refine Finset.prod_congr rfl (fun i hi => ?_)
          have hia : i ≠ a := Finset.ne_of_mem_erase hi
          simp [setBit, hia, hw i hi]
      have hep : evalPoly w (insert a S₀) c (setBit a b x₀) =
          polyA u S a c x₀ + φ₁ (w a) b * polyB u S a c x₀ := by
        rw [hS, evalPoly_setBit]
        have hA : polyA w S a c x₀ = polyA u S a c x₀ := by
          unfold polyA; refine Finset.sum_congr rfl (fun T hT => ?_)
          have haT : a ∉ T := (Finset.mem_filter.mp hT).2
          have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          congr 1; rw [χGen, χGen]
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hia : i ≠ a := fun h => haT (h ▸ hi)
          rw [hw i (Finset.mem_erase.mpr ⟨hia, hTS hi⟩)]
        have hB : polyB w S a c x₀ = polyB u S a c x₀ := by
          unfold polyB; refine Finset.sum_congr rfl (fun T hT => ?_)
          have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          congr 1; rw [χGen, χGen]
          refine Finset.prod_congr rfl (fun i hi => ?_)
          rw [hw i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, hTS (Finset.mem_erase.mp hi).2⟩)]
        rw [hA, hB]
      rw [hμ, hep]; ring
    simp only [Fintype.sum_bool, hsub false, hsub true]
    ring
  rw [hrewrite u' (fun i hi => by simp [u', Finset.ne_of_mem_erase hi]),
      hrewrite u (fun _ _ => rfl)]
  rw [← Finset.sum_sub_distrib]
  have hfac : ∑ x₀ ∈ cubeOn S₀,
      (μGen u S₀ x₀ * ∑ b : Bool, μ₁ (u' a) b * zeta β (polyA u S a c x₀ + φ₁ (u' a) b * polyB u S a c x₀) -
       μGen u S₀ x₀ * ∑ b : Bool, μ₁ (u a) b * zeta β (polyA u S a c x₀ + φ₁ (u a) b * polyB u S a c x₀)) =
      ∑ x₀ ∈ cubeOn S₀, μGen u S₀ x₀ *
        ((∑ b : Bool, μ₁ (u' a) b * zeta β (polyA u S a c x₀ + φ₁ (u' a) b * polyB u S a c x₀)) -
         (∑ b : Bool, μ₁ (u a) b * zeta β (polyA u S a c x₀ + φ₁ (u a) b * polyB u S a c x₀))) :=
    Finset.sum_congr rfl (fun x₀ _ => by ring)
  rw [hfac]
  calc
    |∑ x₀ ∈ cubeOn S₀, μGen u S₀ x₀ * _|
      ≤ ∑ x₀ ∈ cubeOn S₀, |μGen u S₀ x₀ * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x₀ ∈ cubeOn S₀, μGen u S₀ x₀ * (2 * (4 / β ^ 2) * (8 * |polyB u S a c x₀| ^ 3)) := by
        refine Finset.sum_le_sum (fun x₀ _ => ?_)
        have hμ0 := μGen_nonneg u S₀ x₀
        rw [abs_mul, abs_of_nonneg hμ0]
        exact mul_le_mul_of_nonneg_left (lindeberg_one_bit_zeta β hβ (u' a) (u a)
          (polyA u S a c x₀) (polyB u S a c x₀)) hμ0
    _ = 2 * (4 / β ^ 2) * (8 * EGen u S₀ (fun x => |polyB u S a c x| ^ 3)) := by
        have h1 : ∀ x₀, μGen u S₀ x₀ * (2 * (4 / β ^ 2) * (8 * |polyB u S a c x₀| ^ 3)) =
            (2 * (4 / β ^ 2) * 8) * (μGen u S₀ x₀ * |polyB u S a c x₀| ^ 3) := fun x₀ => by ring
        simp_rw [h1, ← Finset.mul_sum]
        change 2 * (4 / β ^ 2) * 8 * EGen u S₀ (fun x => |polyB u S a c x| ^ 3) = _
        ring
    _ = 2 * (4 / β ^ 2) * (8 * EGen u S (fun x => |polyB u S a c x| ^ 3)) := by
        rw [EGen_polyB_erase u S ha c 3]


lemma lindeberg_swap_K {n : ℕ} (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (d : ℕ)
    (c₁ c₂ : Finset (Fin n) → ℝ)
    (hc₁ : ∀ T ∈ S.powerset, d < T.card → c₁ T = 0)
    (hc₂ : ∀ T ∈ S.powerset, d < T.card → c₂ T = 0)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (K : Finset (Fin n)) (hKS : K ⊆ S)
    (hinf₁ : ∀ a ∈ K, InfGen (fun _ => false) S a (evalPoly (fun _ => false) S c₁) ≤ τ)
    (hinf₂ : ∀ a ∈ K, InfGen (fun _ => false) S a (evalPoly (fun _ => false) S c₂) ≤ τ) :
    let uK : Fin n → Bool := fun i => decide (i ∈ K)
    let u₀ : Fin n → Bool := fun _ => false
    |edgeGen uK S (fun x => zeta β (evalPoly uK S c₁ x)) (fun y => zeta β (evalPoly uK S c₂ y)) -
     edgeGen u₀ S (fun x => zeta β (evalPoly u₀ S c₁ x)) (fun y => zeta β (evalPoly u₀ S c₂ y))| ≤
      2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ + 16 * (3 : ℝ) ^ (4 * d) * τ) *
        ∑ a ∈ K, (InfGen u₀ S a (evalPoly u₀ S c₁) + InfGen u₀ S a (evalPoly u₀ S c₂)) ∧
    |EGen uK S (fun x => zeta β (evalPoly uK S c₁ x)) -
     EGen u₀ S (fun x => zeta β (evalPoly u₀ S c₁ x))| ≤
      2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) *
        ∑ a ∈ K, InfGen u₀ S a (evalPoly u₀ S c₁) ∧
    |EGen uK S (fun y => zeta β (evalPoly uK S c₂ y)) -
     EGen u₀ S (fun y => zeta β (evalPoly u₀ S c₂ y))| ≤
      2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) *
        ∑ a ∈ K, InfGen u₀ S a (evalPoly u₀ S c₂) := by
  induction K using Finset.induction_on with
  | empty =>
    simp [Finset.sum_empty]
  | @insert a K ha ih =>
    have hKS' : K ⊆ S := Finset.Subset.trans (Finset.subset_insert a K) hKS
    have haS : a ∈ S := hKS (Finset.mem_insert_self a K)
    have ih' := ih hKS' (fun b hb => hinf₁ b (Finset.mem_insert_of_mem hb))
      (fun b hb => hinf₂ b (Finset.mem_insert_of_mem hb))
    let uK : Fin n → Bool := fun i => decide (i ∈ K)
    let uKa : Fin n → Bool := fun i => decide (i ∈ insert a K)
    let u₀ : Fin n → Bool := fun _ => false
    have hu_eq : uKa = Function.update uK a true := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [uKa]
      · simp [uKa, uK, Function.update, hia]
    have hInf_eq₁ : InfGen uK S a (evalPoly uK S c₁) = InfGen u₀ S a (evalPoly u₀ S c₁) := by
      rw [InfGen_evalPoly, InfGen_evalPoly]
    have hInf_eq₂ : InfGen uK S a (evalPoly uK S c₂) = InfGen u₀ S a (evalPoly u₀ S c₂) := by
      rw [InfGen_evalPoly, InfGen_evalPoly]
    have hinf1a : InfGen uK S a (evalPoly uK S c₁) ≤ τ := by
      rw [hInf_eq₁]; exact hinf₁ a (Finset.mem_insert_self a K)
    have hinf2a : InfGen uK S a (evalPoly uK S c₂) ≤ τ := by
      rw [hInf_eq₂]; exact hinf₂ a (Finset.mem_insert_self a K)
    have hstep_edge := lindeberg_step_edge β hβ uK S haS true c₁ c₂
    rw [← hu_eq] at hstep_edge
    have hB1_3 := EGen_polyB_abs_cube uK S a d c₁ hc₁ hτ hinf1a
    have hB2_3 := EGen_polyB_abs_cube uK S a d c₂ hc₂ hτ hinf2a
    have hB1_4 : EGen uK S (fun x => |polyB uK S a c₁ x| ^ 4) ≤
        (3 : ℝ) ^ (4 * d) * τ * InfGen uK S a (evalPoly uK S c₁) := by
      have h4 := EGen_polyB_pow4 uK S a d c₁ hc₁
      have heq : EGen uK S (fun x => |polyB uK S a c₁ x| ^ 4) =
          EGen uK S (fun x => polyB uK S a c₁ x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]
      have hinf0 : 0 ≤ InfGen uK S a (evalPoly uK S c₁) := by
        rw [InfGen_evalPoly]; exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      calc
        EGen uK S (fun x => polyB uK S a c₁ x ^ 4)
          ≤ (3 : ℝ) ^ (4 * d) * InfGen uK S a (evalPoly uK S c₁) ^ 2 := h4
        _ = (3 : ℝ) ^ (4 * d) * InfGen uK S a (evalPoly uK S c₁) * InfGen uK S a (evalPoly uK S c₁) := by ring
        _ ≤ (3 : ℝ) ^ (4 * d) * τ * InfGen uK S a (evalPoly uK S c₁) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinf1a (by positivity)) hinf0
    have hB2_4 : EGen uK S (fun x => |polyB uK S a c₂ x| ^ 4) ≤
        (3 : ℝ) ^ (4 * d) * τ * InfGen uK S a (evalPoly uK S c₂) := by
      have h4 := EGen_polyB_pow4 uK S a d c₂ hc₂
      have heq : EGen uK S (fun x => |polyB uK S a c₂ x| ^ 4) =
          EGen uK S (fun x => polyB uK S a c₂ x ^ 4) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]
      have hinf0 : 0 ≤ InfGen uK S a (evalPoly uK S c₂) := by
        rw [InfGen_evalPoly]; exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      calc
        EGen uK S (fun x => polyB uK S a c₂ x ^ 4)
          ≤ (3 : ℝ) ^ (4 * d) * InfGen uK S a (evalPoly uK S c₂) ^ 2 := h4
        _ = (3 : ℝ) ^ (4 * d) * InfGen uK S a (evalPoly uK S c₂) * InfGen uK S a (evalPoly uK S c₂) := by ring
        _ ≤ (3 : ℝ) ^ (4 * d) * τ * InfGen uK S a (evalPoly uK S c₂) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinf2a (by positivity)) hinf0
    have hCedge : 0 ≤ 2 * (4 / β ^ 2 + 2 / β) := by positivity
    have hstep_edge' :
        |edgeGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)) (fun y => zeta β (evalPoly uKa S c₂ y)) -
         edgeGen uK S (fun x => zeta β (evalPoly uK S c₁ x)) (fun y => zeta β (evalPoly uK S c₂ y))| ≤
        2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ + 16 * (3 : ℝ) ^ (4 * d) * τ) *
          (InfGen u₀ S a (evalPoly u₀ S c₁) + InfGen u₀ S a (evalPoly u₀ S c₂)) := by
      have hcomb :
          8 * (EGen uK S (fun x => |polyB uK S a c₁ x| ^ 3) + EGen uK S (fun y => |polyB uK S a c₂ y| ^ 3)) +
          16 * (EGen uK S (fun x => |polyB uK S a c₁ x| ^ 4) + EGen uK S (fun y => |polyB uK S a c₂ y| ^ 4)) ≤
          (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ + 16 * (3 : ℝ) ^ (4 * d) * τ) *
            (InfGen u₀ S a (evalPoly u₀ S c₁) + InfGen u₀ S a (evalPoly u₀ S c₂)) := by
        rw [← hInf_eq₁, ← hInf_eq₂]
        linarith [hB1_3, hB2_3, hB1_4, hB2_4]
      calc
        |edgeGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)) (fun y => zeta β (evalPoly uKa S c₂ y)) -
         edgeGen uK S (fun x => zeta β (evalPoly uK S c₁ x)) (fun y => zeta β (evalPoly uK S c₂ y))|
          ≤ 2 * (4 / β ^ 2 + 2 / β) *
              (8 * (EGen uK S (fun x => |polyB uK S a c₁ x| ^ 3) + EGen uK S (fun y => |polyB uK S a c₂ y| ^ 3)) +
               16 * (EGen uK S (fun x => |polyB uK S a c₁ x| ^ 4) + EGen uK S (fun y => |polyB uK S a c₂ y| ^ 4))) :=
            hstep_edge
        _ ≤ 2 * (4 / β ^ 2 + 2 / β) *
              ((8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ + 16 * (3 : ℝ) ^ (4 * d) * τ) *
                (InfGen u₀ S a (evalPoly u₀ S c₁) + InfGen u₀ S a (evalPoly u₀ S c₂))) :=
            mul_le_mul_of_nonneg_left hcomb hCedge
        _ = _ := by ring
    have hstep_E1 := lindeberg_step_EGen β hβ uK S haS true c₁
    rw [← hu_eq] at hstep_E1
    have hstep_E1' :
        |EGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)) -
         EGen uK S (fun x => zeta β (evalPoly uK S c₁ x))| ≤
        2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) *
          InfGen u₀ S a (evalPoly u₀ S c₁) := by
      have hCE : 0 ≤ 2 * (4 / β ^ 2) := by positivity
      calc
        |EGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)) -
         EGen uK S (fun x => zeta β (evalPoly uK S c₁ x))|
          ≤ 2 * (4 / β ^ 2) * (8 * EGen uK S (fun x => |polyB uK S a c₁ x| ^ 3)) := hstep_E1
        _ ≤ 2 * (4 / β ^ 2) * (8 * ((3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen uK S a (evalPoly uK S c₁))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB1_3 (by norm_num)) hCE
        _ = 2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) * InfGen u₀ S a (evalPoly u₀ S c₁) := by
            rw [hInf_eq₁]; ring
    have hstep_E2 := lindeberg_step_EGen β hβ uK S haS true c₂
    rw [← hu_eq] at hstep_E2
    have hstep_E2' :
        |EGen uKa S (fun y => zeta β (evalPoly uKa S c₂ y)) -
         EGen uK S (fun y => zeta β (evalPoly uK S c₂ y))| ≤
        2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) *
          InfGen u₀ S a (evalPoly u₀ S c₂) := by
      have hCE : 0 ≤ 2 * (4 / β ^ 2) := by positivity
      calc
        |EGen uKa S (fun y => zeta β (evalPoly uKa S c₂ y)) -
         EGen uK S (fun y => zeta β (evalPoly uK S c₂ y))|
          ≤ 2 * (4 / β ^ 2) * (8 * EGen uK S (fun y => |polyB uK S a c₂ y| ^ 3)) := hstep_E2
        _ ≤ 2 * (4 / β ^ 2) * (8 * ((3 : ℝ) ^ (2 * d) * Real.sqrt τ * InfGen uK S a (evalPoly uK S c₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB2_3 (by norm_num)) hCE
        _ = 2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ) * InfGen u₀ S a (evalPoly u₀ S c₂) := by
            rw [hInf_eq₂]; ring
    refine ⟨?_, ?_, ?_⟩
    · have htri := abs_sub_le
        (edgeGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)) (fun y => zeta β (evalPoly uKa S c₂ y)))
        (edgeGen uK S (fun x => zeta β (evalPoly uK S c₁ x)) (fun y => zeta β (evalPoly uK S c₂ y)))
        (edgeGen u₀ S (fun x => zeta β (evalPoly u₀ S c₁ x)) (fun y => zeta β (evalPoly u₀ S c₂ y)))
      rw [Finset.sum_insert ha]
      linarith [htri, hstep_edge', ih'.1]
    · have htri := abs_sub_le
        (EGen uKa S (fun x => zeta β (evalPoly uKa S c₁ x)))
        (EGen uK S (fun x => zeta β (evalPoly uK S c₁ x)))
        (EGen u₀ S (fun x => zeta β (evalPoly u₀ S c₁ x)))
      rw [Finset.sum_insert ha]
      linarith [htri, hstep_E1', ih'.2.1]
    · have htri := abs_sub_le
        (EGen uKa S (fun y => zeta β (evalPoly uKa S c₂ y)))
        (EGen uK S (fun y => zeta β (evalPoly uK S c₂ y)))
        (EGen u₀ S (fun y => zeta β (evalPoly u₀ S c₂ y)))
      rw [Finset.sum_insert ha]
      linarith [htri, hstep_E2', ih'.2.2]

lemma wGen_eq_wUnif_of_all_true {n : ℕ} {u : Fin n → Bool} {R : Finset (Fin n)}
    (hu : ∀ i ∈ R, u i = true) (x y : Fin n → Bool) :
    wGen u R x y = wUnif R x y := by
  unfold wGen wUnif
  have hprod : ∏ i ∈ R, w₁ (u i) (x i) (y i) =
      ∏ i ∈ R, ((1 / 2 : ℝ) * (if x i == y i then (1 / 3 : ℝ) else (2 / 3 : ℝ))) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [hu i hi]
    cases x i <;> cases y i <;> norm_num [w₁]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  calc
    (1 / 2 : ℝ) ^ R.card = ((2 : ℝ) ^ (-1 : ℤ)) ^ (R.card : ℤ) := by
      rw [← zpow_natCast, hhalf]
    _ = (2 : ℝ) ^ ((-1 : ℤ) * (R.card : ℤ)) := by rw [← zpow_mul]
    _ = (2 : ℝ) ^ (-(R.card : ℤ)) := by ring_nf

lemma μGen_eq_two_zpow_of_all_true {n : ℕ} {u : Fin n → Bool} {R : Finset (Fin n)}
    (hu : ∀ i ∈ R, u i = true) (x : Fin n → Bool) :
    μGen u R x = (2 : ℝ) ^ (-(R.card : ℤ)) := by
  unfold μGen
  have hprod : ∏ i ∈ R, μ₁ (u i) (x i) = ∏ _i ∈ R, (1 / 2 : ℝ) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [hu i hi]
    simp [μ₁]
  rw [hprod, Finset.prod_const]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  calc
    (1 / 2 : ℝ) ^ R.card = ((2 : ℝ) ^ (-1 : ℤ)) ^ (R.card : ℤ) := by
      rw [← zpow_natCast, hhalf]
    _ = (2 : ℝ) ^ ((-1 : ℤ) * (R.card : ℤ)) := by rw [← zpow_mul]
    _ = (2 : ℝ) ^ (-(R.card : ℤ)) := by ring_nf

lemma merge_union_left {n : ℕ} {J₁ J₂ : Finset (Fin n)} (_hdisj : Disjoint J₁ J₂)
    (v₁ v₂ x : Fin n → Bool) (i : Fin n) :
    merge (J₁ ∪ J₂) (merge J₁ v₁ v₂) x i =
      if i ∈ J₁ then v₁ i else if i ∈ J₂ then v₂ i else x i := by
  by_cases hi1 : i ∈ J₁
  · simp [merge, hi1]
  · by_cases hi2 : i ∈ J₂
    · simp [merge, hi1, hi2]
    · simp [merge, hi1, hi2]

lemma evalPoly_const_on {n : ℕ} (u : Fin n → Bool) (S J : Finset (Fin n))
    (c : Finset (Fin n) → ℝ)
    (hc : ∀ T ∈ S.powerset, ¬ Disjoint T J → c T = 0)
    (w x : Fin n → Bool) :
    evalPoly u S c (merge J w x) = evalPoly u S c x := by
  unfold evalPoly
  refine Finset.sum_congr rfl (fun T hT => ?_)
  by_cases hdisj : Disjoint T J
  · congr 1
    rw [χGen, χGen]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hiJ : i ∉ J := Finset.disjoint_left.mp hdisj hi
    simp [merge, hiJ]
  · simp [hc T hT hdisj]

lemma endpoint_rh_lower_bound {n : ℕ} (β : ℝ) (hβ : 0 < β)
    (S J₁ J₂ : Finset (Fin n)) (hJ₁ : J₁ ⊆ S) (hJ₂ : J₂ ⊆ S) (hdisj : Disjoint J₁ J₂)
    (c₁ c₂ : Finset (Fin n) → ℝ)
    (hc₁ : ∀ T ∈ S.powerset, ¬ Disjoint T J₂ → c₁ T = 0)
    (hc₂ : ∀ T ∈ S.powerset, ¬ Disjoint T J₁ → c₂ T = 0) :
    let R := S \ (J₁ ∪ J₂)
    let uR : Fin n → Bool := fun i => decide (i ∈ R)
    edgeGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) (fun y => zeta β (evalPoly uR S c₂ y)) ≥
      EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) ^ 2 *
      EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) ^ 2 := by
  intro R uR
  have huR : ∀ i ∈ R, uR i = true := fun i hi => decide_eq_true hi
  let P₁ := evalPoly uR S c₁
  let P₂ := evalPoly uR S c₂
  let H₁ : (Fin n → Bool) → ℝ := fun x => EGen uR J₁ (fun v₁ => zeta β (P₁ (merge J₁ v₁ x)))
  let H₂ : (Fin n → Bool) → ℝ := fun y => EGen uR J₂ (fun v₂ => zeta β (P₂ (merge J₂ v₂ y)))
  have hH₁_bounds : ∀ x, 0 ≤ H₁ x ∧ H₁ x ≤ 1 := by
    intro x
    unfold H₁ EGen
    constructor
    · exact Finset.sum_nonneg (fun v₁ _ => mul_nonneg (μGen_nonneg uR J₁ v₁) (zeta_nonneg_le_one hβ _).1)
    · calc
        ∑ v₁ ∈ cubeOn J₁, μGen uR J₁ v₁ * zeta β (P₁ (merge J₁ v₁ x))
          ≤ ∑ v₁ ∈ cubeOn J₁, μGen uR J₁ v₁ * 1 := by
            refine Finset.sum_le_sum (fun v₁ _ =>
              mul_le_mul_of_nonneg_left (zeta_nonneg_le_one hβ _).2 (μGen_nonneg uR J₁ v₁))
        _ = 1 := by simp [μGen_sum_one]
  have hH₂_bounds : ∀ y, 0 ≤ H₂ y ∧ H₂ y ≤ 1 := by
    intro y
    unfold H₂ EGen
    constructor
    · exact Finset.sum_nonneg (fun v₂ _ => mul_nonneg (μGen_nonneg uR J₂ v₂) (zeta_nonneg_le_one hβ _).1)
    · calc
        ∑ v₂ ∈ cubeOn J₂, μGen uR J₂ v₂ * zeta β (P₂ (merge J₂ v₂ y))
          ≤ ∑ v₂ ∈ cubeOn J₂, μGen uR J₂ v₂ * 1 := by
            refine Finset.sum_le_sum (fun v₂ _ =>
              mul_le_mul_of_nonneg_left (zeta_nonneg_le_one hβ _).2 (μGen_nonneg uR J₂ v₂))
        _ = 1 := by simp [μGen_sum_one]
  have hP₁_merge : ∀ v₁ v₂ x, P₁ (merge (J₁ ∪ J₂) (merge J₁ v₁ v₂) x) = P₁ (merge J₁ v₁ x) := by
    intro v₁ v₂ x
    have hmeq : merge (J₁ ∪ J₂) (merge J₁ v₁ v₂) x = merge J₂ v₂ (merge J₁ v₁ x) := by
      ext i
      rw [merge_union_left hdisj v₁ v₂ x i]
      by_cases hi2 : i ∈ J₂
      · by_cases hi1 : i ∈ J₁
        · exact False.elim (Finset.disjoint_left.mp hdisj hi1 hi2)
        · simp [merge, hi1, hi2]
      · by_cases hi1 : i ∈ J₁ <;> simp [merge, hi1, hi2]
    rw [hmeq]
    exact evalPoly_const_on uR S J₂ c₁ hc₁ v₂ (merge J₁ v₁ x)
  have hP₂_merge : ∀ v₁ v₂ y, P₂ (merge (J₁ ∪ J₂) (merge J₁ v₁ v₂) y) = P₂ (merge J₂ v₂ y) := by
    intro v₁ v₂ y
    have hmeq : merge (J₁ ∪ J₂) (merge J₁ v₁ v₂) y = merge J₁ v₁ (merge J₂ v₂ y) := by
      ext i
      rw [merge_union_left hdisj v₁ v₂ y i]
      by_cases hi1 : i ∈ J₁
      · by_cases hi2 : i ∈ J₂
        · exact False.elim (Finset.disjoint_left.mp hdisj hi1 hi2)
        · simp [merge, hi1]
      · by_cases hi2 : i ∈ J₂ <;> simp [merge, hi1, hi2]
    rw [hmeq]
    exact evalPoly_const_on uR S J₁ c₂ hc₂ v₁ (merge J₂ v₂ y)
  let J₁₂ := J₁ ∪ J₂
  have hJ₁₂S : J₁₂ ⊆ S := Finset.union_subset hJ₁ hJ₂
  have hJ₁J₁₂ : J₁ ⊆ J₁₂ := Finset.subset_union_left
  have hdiffJ : J₁₂ \ J₁ = J₂ := by
    ext i; simp only [J₁₂, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, h1⟩ => h.resolve_left h1,
      fun h2 => ⟨Or.inr h2, fun h1 => Finset.disjoint_left.mp hdisj h1 h2⟩⟩
  have hEdge_eq :
      edgeGen uR S (fun x => zeta β (P₁ x)) (fun y => zeta β (P₂ y)) =
      ∑ x ∈ cubeOn R, ∑ y ∈ cubeOn R, wUnif R x y * H₁ x * H₂ y := by
    rw [edgeGen_split uR hJ₁₂S]
    change ∑ w₁ ∈ cubeOn J₁₂, ∑ w₂ ∈ cubeOn J₁₂, wGen uR J₁₂ w₁ w₂ *
        edgeGen uR R (fun x => zeta β (P₁ (merge J₁₂ w₁ x))) (fun y => zeta β (P₂ (merge J₁₂ w₂ y))) = _
    rw [sum_cubeOn_split hJ₁J₁₂, hdiffJ]
    simp_rw [sum_cubeOn_split hJ₁J₁₂, hdiffJ]

    have houter : ∀ v₁ ∈ cubeOn J₁,
        (∑ v₂ ∈ cubeOn J₂, ∑ v₁' ∈ cubeOn J₁, ∑ v₂' ∈ cubeOn J₂,
          wGen uR J₁₂ (merge J₁ v₁ v₂) (merge J₁ v₁' v₂') *
            edgeGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x)))
                         (fun y => zeta β (P₂ (merge J₁₂ (merge J₁ v₁' v₂') y)))) =
        ∑ x ∈ cubeOn R, ∑ y ∈ cubeOn R, wUnif R x y *
          (μGen uR J₁ v₁ * zeta β (P₁ (merge J₁ v₁ x))) * H₂ y := by
      intro v₁ _
      have hinner : ∀ v₂ ∈ cubeOn J₂,
          (∑ v₁' ∈ cubeOn J₁, ∑ v₂' ∈ cubeOn J₂,
            wGen uR J₁₂ (merge J₁ v₁ v₂) (merge J₁ v₁' v₂') *
              edgeGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x)))
                           (fun y => zeta β (P₂ (merge J₁₂ (merge J₁ v₁' v₂') y)))) =
          ∑ v₂' ∈ cubeOn J₂, μGen uR J₁ v₁ * wGen uR J₂ v₂ v₂' *
            edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                         (fun y => zeta β (P₂ (merge J₂ v₂' y))) := by
        intro v₂ _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v₂' _ => ?_)
        have hsum_v1' : ∀ v₁' ∈ cubeOn J₁,
            wGen uR J₁₂ (merge J₁ v₁ v₂) (merge J₁ v₁' v₂') *
              edgeGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x)))
                           (fun y => zeta β (P₂ (merge J₁₂ (merge J₁ v₁' v₂') y))) =
            wGen uR J₁ v₁ v₁' * (wGen uR J₂ v₂ v₂' *
              edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                           (fun y => zeta β (P₂ (merge J₂ v₂' y)))) := by
          intro v₁' _
          have hw := wGen_union uR hdisj v₁ v₁' v₂ v₂'
          change wGen uR J₁₂ (merge J₁ v₁ v₂) (merge J₁ v₁' v₂') = _ at hw
          dsimp only [J₁₂]; rw [hw]; simp_rw [hP₁_merge v₁ v₂, hP₂_merge v₁' v₂']
          ring
        rw [Finset.sum_congr rfl hsum_v1', ← Finset.sum_mul, wGen_sum_right_aux]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      have hsum_v2 : ∀ v₂' ∈ cubeOn J₂,
          (∑ v₂ ∈ cubeOn J₂, μGen uR J₁ v₁ * wGen uR J₂ v₂ v₂' *
            edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                         (fun y => zeta β (P₂ (merge J₂ v₂' y)))) =
          μGen uR J₁ v₁ * μGen uR J₂ v₂' *
            edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                         (fun y => zeta β (P₂ (merge J₂ v₂' y))) := by
        intro v₂' _
        have hfac : ∀ v₂,
            μGen uR J₁ v₁ * wGen uR J₂ v₂ v₂' *
              edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                           (fun y => zeta β (P₂ (merge J₂ v₂' y))) =
            wGen uR J₂ v₂ v₂' * (μGen uR J₁ v₁ *
              edgeGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))
                           (fun y => zeta β (P₂ (merge J₂ v₂' y)))) := fun v₂ => by ring
        rw [Finset.sum_congr rfl (fun v₂ _ => hfac v₂), ← Finset.sum_mul, wGen_sum_left_aux]
        ring
      rw [Finset.sum_congr rfl hsum_v2]
      simp only [edgeGen, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hH2_fac :
          (∑ v₂' ∈ cubeOn J₂,
            μGen uR J₁ v₁ * μGen uR J₂ v₂' *
              (wGen uR R x y * zeta β (P₁ (merge J₁ v₁ x)) * zeta β (P₂ (merge J₂ v₂' y)))) =
          wUnif R x y * (μGen uR J₁ v₁ * zeta β (P₁ (merge J₁ v₁ x))) * H₂ y := by
        rw [wGen_eq_wUnif_of_all_true huR]
        simp only [H₂, EGen, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v₂' _ => by ring)
      exact hH2_fac
    rw [Finset.sum_congr rfl houter, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [H₁, EGen, Finset.mul_sum, Finset.sum_mul]
  have hE1_eq : EGen uR S (fun x => zeta β (P₁ x)) =
      (2 : ℝ) ^ (-(R.card : ℤ)) * ∑ x ∈ cubeOn R, H₁ x := by
    rw [EGen_split uR hJ₁₂S]
    change EGen uR J₁₂ (fun w => EGen uR R (fun x => zeta β (P₁ (merge J₁₂ w x)))) = _
    rw [EGen, sum_cubeOn_split hJ₁J₁₂, hdiffJ]
    have hsplit : ∑ v₁ ∈ cubeOn J₁, ∑ v₂ ∈ cubeOn J₂,
        μGen uR J₁₂ (merge J₁ v₁ v₂) * EGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x))) =
        ∑ v₁ ∈ cubeOn J₁, μGen uR J₁ v₁ * EGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x))) := by
      refine Finset.sum_congr rfl (fun v₁ _ => ?_)
      have hfac : ∀ v₂ ∈ cubeOn J₂,
          μGen uR J₁₂ (merge J₁ v₁ v₂) * EGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x))) =
          μGen uR J₂ v₂ * (μGen uR J₁ v₁ * EGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))) := by
        intro v₂ _
        have hμ := μGen_union uR hdisj v₁ v₂
        change μGen uR J₁₂ (merge J₁ v₁ v₂) = _ at hμ
        rw [hμ]; dsimp only [J₁₂]
        simp_rw [hP₁_merge v₁ v₂]
        ring
      have hrew : ∑ v₂ ∈ cubeOn J₂,
          μGen uR J₁₂ (merge J₁ v₁ v₂) * EGen uR R (fun x => zeta β (P₁ (merge J₁₂ (merge J₁ v₁ v₂) x))) =
          ∑ v₂ ∈ cubeOn J₂, μGen uR J₂ v₂ * (μGen uR J₁ v₁ * EGen uR R (fun x => zeta β (P₁ (merge J₁ v₁ x)))) := by
        refine Finset.sum_congr rfl hfac
      rw [hrew, ← Finset.sum_mul, μGen_sum_one, one_mul]
    rw [hsplit]
    simp only [EGen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [μGen_eq_two_zpow_of_all_true huR x]
    simp only [H₁, EGen, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v₁ _ => by ring)
  have hE2_eq : EGen uR S (fun y => zeta β (P₂ y)) =
      (2 : ℝ) ^ (-(R.card : ℤ)) * ∑ y ∈ cubeOn R, H₂ y := by
    rw [EGen_split uR hJ₁₂S]
    change EGen uR J₁₂ (fun w => EGen uR R (fun y => zeta β (P₂ (merge J₁₂ w y)))) = _
    rw [EGen, sum_cubeOn_split hJ₁J₁₂, hdiffJ, Finset.sum_comm]
    have hsplit : ∑ v₂ ∈ cubeOn J₂, ∑ v₁ ∈ cubeOn J₁,
        μGen uR J₁₂ (merge J₁ v₁ v₂) * EGen uR R (fun y => zeta β (P₂ (merge J₁₂ (merge J₁ v₁ v₂) y))) =
        ∑ v₂ ∈ cubeOn J₂, μGen uR J₂ v₂ * EGen uR R (fun y => zeta β (P₂ (merge J₂ v₂ y))) := by
      refine Finset.sum_congr rfl (fun v₂ _ => ?_)
      have hfac : ∀ v₁ ∈ cubeOn J₁,
          μGen uR J₁₂ (merge J₁ v₁ v₂) * EGen uR R (fun y => zeta β (P₂ (merge J₁₂ (merge J₁ v₁ v₂) y))) =
          μGen uR J₁ v₁ * (μGen uR J₂ v₂ * EGen uR R (fun y => zeta β (P₂ (merge J₂ v₂ y)))) := by
        intro v₁ _
        have hμ := μGen_union uR hdisj v₁ v₂
        change μGen uR J₁₂ (merge J₁ v₁ v₂) = _ at hμ
        rw [hμ]; dsimp only [J₁₂]
        simp_rw [hP₂_merge v₁ v₂]
        ring
      rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, μGen_sum_one, one_mul]
    rw [hsplit]
    simp only [EGen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [μGen_eq_two_zpow_of_all_true huR y]
    simp only [H₂, EGen, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v₂ _ => by ring)
  rw [hEdge_eq, hE1_eq, hE2_eq]
  exact rh_unif_cube R H₁ H₂ (fun x => (hH₁_bounds x).1) (fun x => (hH₁_bounds x).2)
    (fun y => (hH₂_bounds y).1) (fun y => (hH₂_bounds y).2)


lemma lem_quantmoo (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ > 0, ∃ τ > 0,
    ∀ (n : ℕ) (S : Finset (Fin n)) (g₁ g₂ : (Fin n → Bool) → ℝ),
      (∀ x ∈ cubeOn S, 0 ≤ g₁ x ∧ g₁ x ≤ 1) →
      (∀ x ∈ cubeOn S, 0 ≤ g₂ x ∧ g₂ x ≤ 1) →
      EGen (fun _ => false) S g₁ ≥ ε →
      EGen (fun _ => false) S g₂ ≥ ε →
      (∀ i ∈ S, ¬ (InfGen (fun _ => false) S i g₁ > τ ∧
                   InfGen (fun _ => false) S i g₂ > τ)) →
      edgeGen (fun _ => false) S g₁ g₂ ≥ δ := by
  let err : ℝ := ε ^ 4 / 128
  have herr : 0 < err := by positivity
  let δ : ℝ := ε ^ 4 / 64
  have hδ : 0 < δ := by positivity
  let β : ℝ := min (ε / 12) (err / 4)
  have hβ : 0 < β := lt_min (by linarith) (by linarith)
  have hβ_eps : β ≤ ε / 12 := min_le_left _ _
  have hβ_err : β ≤ err / 4 := min_le_right _ _
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < err / 2)
    (by norm_num : (1 / 3 : ℝ) < 1)
  let η₁ : ℝ := 1 - min (1 / 2) (err / (4 * ((K₀ : ℝ) + 1)))
  have hη₁_sub_pos : 0 < min (1 / 2 : ℝ) (err / (4 * ((K₀ : ℝ) + 1))) :=
    lt_min (by norm_num) (by positivity)
  have hη₁_sub_half : min (1 / 2 : ℝ) (err / (4 * ((K₀ : ℝ) + 1))) ≤ 1 / 2 := min_le_left _ _
  have hη₁_sub_err : min (1 / 2 : ℝ) (err / (4 * ((K₀ : ℝ) + 1))) ≤ err / (4 * ((K₀ : ℝ) + 1)) :=
    min_le_right _ _
  have hη₁_0 : 0 ≤ η₁ := by linarith
  have hη₁_1 : η₁ < 1 := by linarith
  have hη₁_diff : 2 * (K₀ : ℝ) * (1 - η₁) + (1 / 3 : ℝ) ^ K₀ ≤ err := by
    have h1 : 1 - η₁ ≤ err / (4 * ((K₀ : ℝ) + 1)) := by dsimp only [η₁]; linarith
    have h2 : 2 * (K₀ : ℝ) * (1 - η₁) ≤ 2 * ((K₀ : ℝ) + 1) * (err / (4 * ((K₀ : ℝ) + 1))) := by
      have hk0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg K₀
      have hsub0 : 0 ≤ 1 - η₁ := by linarith
      nlinarith
    have h3 : 2 * ((K₀ : ℝ) + 1) * (err / (4 * ((K₀ : ℝ) + 1))) = err / 2 := by
      have hne : (4 : ℝ) * ((K₀ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  let M_inf : ℝ := (1 - η₁ ^ 2)⁻¹
  have hM_pos : 0 < M_inf := by
    have hsq : η₁ ^ 2 < 1 := by nlinarith
    exact inv_pos.mpr (sub_pos.mpr hsq)
  let γ : ℝ := min 1 ((err / 2) ^ 2 / (M_inf + 1))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ_le_1 : γ ≤ 1 := min_le_left _ _
  have hγ_err : γ * M_inf ≤ (err / 2) ^ 2 := by
    have h1 : γ ≤ (err / 2) ^ 2 / (M_inf + 1) := min_le_right _ _
    calc
      γ * M_inf ≤ ((err / 2) ^ 2 / (M_inf + 1)) * M_inf :=
        mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = (err / 2) ^ 2 * (M_inf / (M_inf + 1)) := by ring
      _ ≤ (err / 2) ^ 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ = (err / 2) ^ 2 := mul_one _
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (lt_min (by positivity : 0 < err / 8) (by linarith : 0 < ε / 12)) hη₁_1
  have hd_err : η₁ ^ d ≤ err / 8 := hd.le.trans (min_le_left _ _)
  have hd_eps : η₁ ^ d ≤ ε / 12 := hd.le.trans (min_le_right _ _)
  let Cedge : ℝ := 2 * (4 / β ^ 2 + 2 / β) * (2 * M_inf)
  let CE : ℝ := 2 * (4 / β ^ 2) * M_inf
  let M3 : ℝ := 8 * (3 : ℝ) ^ (2 * d)
  let M4 : ℝ := 16 * (3 : ℝ) ^ (4 * d)
  have hCedge : 0 < Cedge := by positivity
  have hCE : 0 < CE := by positivity
  have hM3 : 0 < M3 := by positivity
  have hM4 : 0 < M4 := by positivity
  let s : ℝ := min 1 (min (err / (Cedge * (M3 + M4) + 1)) ((ε / 12) / (CE * M3 + 1)))
  have hs_pos : 0 < s := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hs_le_1 : s ≤ 1 := min_le_left _ _
  let τ₁ : ℝ := s ^ 2
  have hτ₁_pos : 0 < τ₁ := sq_pos_of_pos hs_pos
  have hτ₁_le_1 : τ₁ ≤ 1 := by nlinarith
  let τ : ℝ := γ * τ₁
  have hτ_pos : 0 < τ := mul_pos hγ_pos hτ₁_pos
  refine ⟨δ, hδ, τ, hτ_pos, ?_⟩
  intro n S g₁ g₂ hg₁ hg₂ hg₁E hg₂E hno_comm
  let u₀ : Fin n → Bool := fun _ => false
  let h₁ := NGen u₀ S η₁ g₁
  let h₂ := NGen u₀ S η₁ g₂
  have hh₁_bounds : ∀ x ∈ cubeOn S, 0 ≤ h₁ x ∧ h₁ x ≤ 1 := fun x _ => NGen_bounds u₀ S hη₁_0 hη₁_1.le hg₁ x
  have hh₂_bounds : ∀ x ∈ cubeOn S, 0 ≤ h₂ x ∧ h₂ x ≤ 1 := fun x _ => NGen_bounds u₀ S hη₁_0 hη₁_1.le hg₂ x
  have hh₁E : EGen u₀ S h₁ ≥ ε := by simpa [h₁, EGen_NGen] using hg₁E
  have hh₂E : EGen u₀ S h₂ ≥ ε := by simpa [h₂, EGen_NGen] using hg₂E
  have hdiff1 : |edgeGen u₀ S g₁ g₂ - edgeGen u₀ S h₁ h₂| ≤ err :=
    (edgeGen_NGen_diff u₀ S hη₁_0 hη₁_1.le K₀ g₁ g₂ hg₁ hg₂).trans hη₁_diff
  have hh_sum_inf1 : ∑ i ∈ S, InfGen u₀ S i h₁ ≤ M_inf := by
    calc
      ∑ i ∈ S, InfGen u₀ S i h₁ ≤ M_inf * ipGen u₀ S g₁ g₁ :=
        sum_InfGen_NGen u₀ S hη₁_0 hη₁_1 g₁
      _ ≤ M_inf * 1 := mul_le_mul_of_nonneg_left (ipGen_le_one u₀ S hg₁) hM_pos.le
      _ = M_inf := mul_one _
  have hh_sum_inf2 : ∑ i ∈ S, InfGen u₀ S i h₂ ≤ M_inf := by
    calc
      ∑ i ∈ S, InfGen u₀ S i h₂ ≤ M_inf * ipGen u₀ S g₂ g₂ :=
        sum_InfGen_NGen u₀ S hη₁_0 hη₁_1 g₂
      _ ≤ M_inf * 1 := mul_le_mul_of_nonneg_left (ipGen_le_one u₀ S hg₂) hM_pos.le
      _ = M_inf := mul_one _
  have hno_comm_h : ∀ i ∈ S, ¬ (InfGen u₀ S i h₁ > τ ∧ InfGen u₀ S i h₂ > τ) := by
    intro i hi ⟨hi1, hi2⟩
    exact hno_comm i hi ⟨lt_of_lt_of_le hi1 (InfGen_NGen_le u₀ S hη₁_0 hη₁_1.le i g₁),
      lt_of_lt_of_le hi2 (InfGen_NGen_le u₀ S hη₁_0 hη₁_1.le i g₂)⟩
  let J₁ : Finset (Fin n) := S.filter (fun i => τ₁ < InfGen u₀ S i h₁)
  let J₂ : Finset (Fin n) := S.filter (fun i => τ₁ < InfGen u₀ S i h₂)
  have hJ₁S : J₁ ⊆ S := Finset.filter_subset _ _
  have hJ₂S : J₂ ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint J₁ J₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hiS : i ∈ S := hJ₁S hi1
    have hi1' : τ₁ < InfGen u₀ S i h₁ := (Finset.mem_filter.mp hi1).2
    have hi2' : τ₁ < InfGen u₀ S i h₂ := (Finset.mem_filter.mp hi2).2
    have hτ_le : τ ≤ τ₁ := by
      calc τ = γ * τ₁ := rfl
        _ ≤ 1 * τ₁ := mul_le_mul_of_nonneg_right hγ_le_1 hτ₁_pos.le
        _ = τ₁ := one_mul _
    exact hno_comm_h i hiS ⟨lt_of_le_of_lt hτ_le hi1', lt_of_le_of_lt hτ_le hi2'⟩
  have hJ₁_card : (J₁.card : ℝ) * τ₁ ≤ M_inf := by
    calc
      (J₁.card : ℝ) * τ₁ = ∑ _i ∈ J₁, τ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J₁, InfGen u₀ S i h₁ := by
          refine Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
      _ ≤ ∑ i ∈ S, InfGen u₀ S i h₁ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hJ₁S (fun i _ _ => ?_)
          exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      _ ≤ M_inf := hh_sum_inf1
  have hJ₂_card : (J₂.card : ℝ) * τ₁ ≤ M_inf := by
    calc
      (J₂.card : ℝ) * τ₁ = ∑ _i ∈ J₂, τ₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J₂, InfGen u₀ S i h₂ := by
          refine Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
      _ ≤ ∑ i ∈ S, InfGen u₀ S i h₂ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hJ₂S (fun i _ _ => ?_)
          exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      _ ≤ M_inf := hh_sum_inf2
  let ht1 := avgOver u₀ J₂ h₁
  let ht2 := avgOver u₀ J₁ h₂
  have hht1_bounds : ∀ x ∈ cubeOn S, 0 ≤ ht1 x ∧ ht1 x ≤ 1 := fun x hx => avgOver_bounds u₀ hJ₂S h₁ hh₁_bounds hx
  have hht2_bounds : ∀ x ∈ cubeOn S, 0 ≤ ht2 x ∧ ht2 x ≤ 1 := fun x hx => avgOver_bounds u₀ hJ₁S h₂ hh₂_bounds hx
  have hht1E : EGen u₀ S ht1 ≥ ε := by simpa [ht1, EGen_avgOver u₀ hJ₂S] using hh₁E
  have hht2E : EGen u₀ S ht2 ≥ ε := by simpa [ht2, EGen_avgOver u₀ hJ₁S] using hh₂E
  have hip_h1 : ipGen u₀ S (fun x => h₁ x - ht1 x) (fun x => h₁ x - ht1 x) ≤ (err / 2) ^ 2 := by
    have hsub := ipGen_sub_avgOver u₀ hJ₂S h₁
    have hle : ∑ i ∈ J₂, InfGen u₀ S i h₁ ≤ (J₂.card : ℝ) * τ := by
      calc
        ∑ i ∈ J₂, InfGen u₀ S i h₁ ≤ ∑ _i ∈ J₂, τ := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            by_contra hgt
            push Not at hgt
            exact hno_comm_h i (hJ₂S hi) ⟨hgt, lt_of_le_of_lt (mul_le_of_le_one_left hτ₁_pos.le hγ_le_1)
              (Finset.mem_filter.mp hi).2⟩
        _ = (J₂.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ipGen u₀ S (fun x => h₁ x - ht1 x) (fun x => h₁ x - ht1 x)
        ≤ ∑ i ∈ J₂, InfGen u₀ S i h₁ := hsub
      _ ≤ (J₂.card : ℝ) * τ := hle
      _ = γ * ((J₂.card : ℝ) * τ₁) := by dsimp only [τ]; ring
      _ ≤ γ * M_inf := mul_le_mul_of_nonneg_left hJ₂_card hγ_pos.le
      _ ≤ (err / 2) ^ 2 := hγ_err
  have hip_h2 : ipGen u₀ S (fun x => h₂ x - ht2 x) (fun x => h₂ x - ht2 x) ≤ (err / 2) ^ 2 := by
    have hsub := ipGen_sub_avgOver u₀ hJ₁S h₂
    have hle : ∑ i ∈ J₁, InfGen u₀ S i h₂ ≤ (J₁.card : ℝ) * τ := by
      calc
        ∑ i ∈ J₁, InfGen u₀ S i h₂ ≤ ∑ _i ∈ J₁, τ := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            by_contra hgt
            push Not at hgt
            exact hno_comm_h i (hJ₁S hi) ⟨lt_of_le_of_lt (mul_le_of_le_one_left hτ₁_pos.le hγ_le_1)
              (Finset.mem_filter.mp hi).2, hgt⟩
        _ = (J₁.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ipGen u₀ S (fun x => h₂ x - ht2 x) (fun x => h₂ x - ht2 x)
        ≤ ∑ i ∈ J₁, InfGen u₀ S i h₂ := hsub
      _ ≤ (J₁.card : ℝ) * τ := hle
      _ = γ * ((J₁.card : ℝ) * τ₁) := by dsimp only [τ]; ring
      _ ≤ γ * M_inf := mul_le_mul_of_nonneg_left hJ₁_card hγ_pos.le
      _ ≤ (err / 2) ^ 2 := hγ_err
  have hdiff2 : |edgeGen u₀ S h₁ h₂ - edgeGen u₀ S ht1 ht2| ≤ err := by
    have hb := edgeGen_sub_bound u₀ S h₁ h₂ ht1 ht2
    have hs1 : Real.sqrt (ipGen u₀ S (fun x => h₁ x - ht1 x) (fun x => h₁ x - ht1 x)) ≤ err / 2 :=
      (Real.sqrt_le_sqrt hip_h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hs2 : Real.sqrt (ipGen u₀ S (fun x => h₂ x - ht2 x) (fun x => h₂ x - ht2 x)) ≤ err / 2 :=
      (Real.sqrt_le_sqrt hip_h2).trans (by rw [Real.sqrt_sq (by positivity)])
    have hn2 : Real.sqrt (ipGen u₀ S h₂ h₂) ≤ 1 :=
      (Real.sqrt_le_sqrt (ipGen_le_one u₀ S hh₂_bounds)).trans (by norm_num)
    have hn1 : Real.sqrt (ipGen u₀ S ht1 ht1) ≤ 1 :=
      (Real.sqrt_le_sqrt (ipGen_le_one u₀ S hht1_bounds)).trans (by norm_num)
    calc
      |edgeGen u₀ S h₁ h₂ - edgeGen u₀ S ht1 ht2|
        ≤ Real.sqrt (ipGen u₀ S (fun x => h₁ x - ht1 x) (fun x => h₁ x - ht1 x)) *
            Real.sqrt (ipGen u₀ S h₂ h₂) +
          Real.sqrt (ipGen u₀ S ht1 ht1) *
            Real.sqrt (ipGen u₀ S (fun x => h₂ x - ht2 x) (fun x => h₂ x - ht2 x)) := hb
      _ ≤ (err / 2) * 1 + 1 * (err / 2) := by
          exact add_le_add (mul_le_mul hs1 hn2 (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul hn1 hs2 (Real.sqrt_nonneg _) zero_le_one)
      _ = err := by ring
  let c₁ : Finset (Fin n) → ℝ := fun T => if T.card ≤ d then fhat u₀ S ht1 T else 0
  let c₂ : Finset (Fin n) → ℝ := fun T => if T.card ≤ d then fhat u₀ S ht2 T else 0
  let P₁ : (Fin n → Bool) → ℝ := evalPoly u₀ S c₁
  let P₂ : (Fin n → Bool) → ℝ := evalPoly u₀ S c₂
  have hc₁_deg : ∀ T ∈ S.powerset, d < T.card → c₁ T = 0 := fun T _ hgt => if_neg (not_le.mpr hgt)
  have hc₂_deg : ∀ T ∈ S.powerset, d < T.card → c₂ T = 0 := fun T _ hgt => if_neg (not_le.mpr hgt)
  have hc₁_J2 : ∀ T ∈ S.powerset, ¬ Disjoint T J₂ → c₁ T = 0 := by
    intro T hT hnd
    dsimp only [c₁]
    split_ifs
    · rw [fhat_avgOver u₀ hJ₂S h₁ (Finset.mem_powerset.mp hT), if_neg hnd]
    · rfl
  have hc₂_J1 : ∀ T ∈ S.powerset, ¬ Disjoint T J₁ → c₂ T = 0 := by
    intro T hT hnd
    dsimp only [c₂]
    split_ifs
    · rw [fhat_avgOver u₀ hJ₁S h₂ (Finset.mem_powerset.mp hT), if_neg hnd]
    · rfl
  have hip_P1_le : ipGen u₀ S P₁ P₁ ≤ 1 := by
    rw [ipGen_evalPoly]
    calc
      ∑ T ∈ S.powerset, c₁ T ^ 2 ≤ ∑ T ∈ S.powerset, fhat u₀ S ht1 T ^ 2 := by
          refine Finset.sum_le_sum (fun T _ => ?_)
          dsimp only [c₁]; split_ifs <;> simp [sq_nonneg]
      _ = ipGen u₀ S ht1 ht1 := by rw [parseval]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ 1 := ipGen_le_one u₀ S hht1_bounds
  have hip_P2_le : ipGen u₀ S P₂ P₂ ≤ 1 := by
    rw [ipGen_evalPoly]
    calc
      ∑ T ∈ S.powerset, c₂ T ^ 2 ≤ ∑ T ∈ S.powerset, fhat u₀ S ht2 T ^ 2 := by
          refine Finset.sum_le_sum (fun T _ => ?_)
          dsimp only [c₂]; split_ifs <;> simp [sq_nonneg]
      _ = ipGen u₀ S ht2 ht2 := by rw [parseval]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ 1 := ipGen_le_one u₀ S hht2_bounds
  have hip_trunc1 : ipGen u₀ S (fun x => ht1 x - P₁ x) (fun x => ht1 x - P₁ x) ≤ (η₁ ^ d) ^ 2 := by
    rw [parseval]
    have hterm : ∀ T ∈ S.powerset,
        fhat u₀ S (fun x => ht1 x - P₁ x) T * fhat u₀ S (fun x => ht1 x - P₁ x) T ≤
        (η₁ ^ d) ^ 2 * fhat u₀ S g₁ T ^ 2 := by
      intro T hT
      rw [fhat_sub, fhat_evalPoly u₀ S c₁ hT]
      dsimp only [c₁]
      split_ifs with hle
      · simp; positivity
      · have hgt : d < T.card := Nat.lt_of_not_ge hle
        rw [sub_zero, fhat_avgOver u₀ hJ₂S h₁ (Finset.mem_powerset.mp hT)]
        split_ifs
        · rw [fhat_NGen u₀ S η₁ g₁ (Finset.mem_powerset.mp hT)]
          have hpow : (η₁ ^ T.card) ^ 2 ≤ (η₁ ^ d) ^ 2 := by
            have hη_le : η₁ ^ T.card ≤ η₁ ^ d := pow_le_pow_of_le_one hη₁_0 hη₁_1.le hgt.le
            exact pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hη_le 2
          calc
            (η₁ ^ T.card * fhat u₀ S g₁ T) * (η₁ ^ T.card * fhat u₀ S g₁ T)
              = (η₁ ^ T.card) ^ 2 * fhat u₀ S g₁ T ^ 2 := by ring
            _ ≤ (η₁ ^ d) ^ 2 * fhat u₀ S g₁ T ^ 2 :=
                mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        · simp; positivity
    calc
      ∑ T ∈ S.powerset, fhat u₀ S (fun x => ht1 x - P₁ x) T * fhat u₀ S (fun x => ht1 x - P₁ x) T
        ≤ ∑ T ∈ S.powerset, (η₁ ^ d) ^ 2 * fhat u₀ S g₁ T ^ 2 := Finset.sum_le_sum hterm
      _ = (η₁ ^ d) ^ 2 * ∑ T ∈ S.powerset, fhat u₀ S g₁ T ^ 2 := by rw [← Finset.mul_sum]
      _ = (η₁ ^ d) ^ 2 * ipGen u₀ S g₁ g₁ := by
          congr 1; rw [parseval]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (η₁ ^ d) ^ 2 * 1 := mul_le_mul_of_nonneg_left (ipGen_le_one u₀ S hg₁) (sq_nonneg _)
      _ = (η₁ ^ d) ^ 2 := mul_one _
  have hip_trunc2 : ipGen u₀ S (fun x => ht2 x - P₂ x) (fun x => ht2 x - P₂ x) ≤ (η₁ ^ d) ^ 2 := by
    rw [parseval]
    have hterm : ∀ T ∈ S.powerset,
        fhat u₀ S (fun x => ht2 x - P₂ x) T * fhat u₀ S (fun x => ht2 x - P₂ x) T ≤
        (η₁ ^ d) ^ 2 * fhat u₀ S g₂ T ^ 2 := by
      intro T hT
      rw [fhat_sub, fhat_evalPoly u₀ S c₂ hT]
      dsimp only [c₂]
      split_ifs with hle
      · simp; positivity
      · have hgt : d < T.card := Nat.lt_of_not_ge hle
        rw [sub_zero, fhat_avgOver u₀ hJ₁S h₂ (Finset.mem_powerset.mp hT)]
        split_ifs
        · rw [fhat_NGen u₀ S η₁ g₂ (Finset.mem_powerset.mp hT)]
          have hpow : (η₁ ^ T.card) ^ 2 ≤ (η₁ ^ d) ^ 2 := by
            have hη_le : η₁ ^ T.card ≤ η₁ ^ d := pow_le_pow_of_le_one hη₁_0 hη₁_1.le hgt.le
            exact pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hη_le 2
          calc
            (η₁ ^ T.card * fhat u₀ S g₂ T) * (η₁ ^ T.card * fhat u₀ S g₂ T)
              = (η₁ ^ T.card) ^ 2 * fhat u₀ S g₂ T ^ 2 := by ring
            _ ≤ (η₁ ^ d) ^ 2 * fhat u₀ S g₂ T ^ 2 :=
                mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        · simp; positivity
    calc
      ∑ T ∈ S.powerset, fhat u₀ S (fun x => ht2 x - P₂ x) T * fhat u₀ S (fun x => ht2 x - P₂ x) T
        ≤ ∑ T ∈ S.powerset, (η₁ ^ d) ^ 2 * fhat u₀ S g₂ T ^ 2 := Finset.sum_le_sum hterm
      _ = (η₁ ^ d) ^ 2 * ∑ T ∈ S.powerset, fhat u₀ S g₂ T ^ 2 := by rw [← Finset.mul_sum]
      _ = (η₁ ^ d) ^ 2 * ipGen u₀ S g₂ g₂ := by
          congr 1; rw [parseval]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (η₁ ^ d) ^ 2 * 1 := mul_le_mul_of_nonneg_left (ipGen_le_one u₀ S hg₂) (sq_nonneg _)
      _ = (η₁ ^ d) ^ 2 := mul_one _
  have hs_t1 : Real.sqrt (ipGen u₀ S (fun x => ht1 x - P₁ x) (fun x => ht1 x - P₁ x)) ≤ η₁ ^ d :=
    (Real.sqrt_le_sqrt hip_trunc1).trans (by rw [Real.sqrt_sq (pow_nonneg hη₁_0 _)])
  have hs_t2 : Real.sqrt (ipGen u₀ S (fun x => ht2 x - P₂ x) (fun x => ht2 x - P₂ x)) ≤ η₁ ^ d :=
    (Real.sqrt_le_sqrt hip_trunc2).trans (by rw [Real.sqrt_sq (pow_nonneg hη₁_0 _)])
  have hdiff3 : |edgeGen u₀ S ht1 ht2 - edgeGen u₀ S P₁ P₂| ≤ err := by
    have hb := edgeGen_sub_bound u₀ S ht1 ht2 P₁ P₂
    have hn2 : Real.sqrt (ipGen u₀ S ht2 ht2) ≤ 1 :=
      (Real.sqrt_le_sqrt (ipGen_le_one u₀ S hht2_bounds)).trans (by norm_num)
    have hn1 : Real.sqrt (ipGen u₀ S P₁ P₁) ≤ 1 :=
      (Real.sqrt_le_sqrt hip_P1_le).trans (by norm_num)
    calc
      |edgeGen u₀ S ht1 ht2 - edgeGen u₀ S P₁ P₂|
        ≤ Real.sqrt (ipGen u₀ S (fun x => ht1 x - P₁ x) (fun x => ht1 x - P₁ x)) *
            Real.sqrt (ipGen u₀ S ht2 ht2) +
          Real.sqrt (ipGen u₀ S P₁ P₁) *
            Real.sqrt (ipGen u₀ S (fun x => ht2 x - P₂ x) (fun x => ht2 x - P₂ x)) := hb
      _ ≤ (err / 8) * 1 + 1 * (err / 8) := by
          exact add_le_add (mul_le_mul (hs_t1.trans hd_err) hn2 (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul hn1 (hs_t2.trans hd_err) (Real.sqrt_nonneg _) zero_le_one)
      _ ≤ err := by linarith
  have hzeta_P_approx : ∀ (ht P : (Fin n → Bool) → ℝ),
      (∀ x ∈ cubeOn S, 0 ≤ ht x ∧ ht x ≤ 1) →
      ipGen u₀ S (fun x => ht x - P x) (fun x => ht x - P x) ≤ (err / 8) ^ 2 →
      ipGen u₀ S (fun x => P x - zeta β (P x)) (fun x => P x - zeta β (P x)) ≤ (err / 2) ^ 2 := by
    intro ht P hht hip
    have hpt : ∀ x ∈ cubeOn S, (P x - zeta β (P x)) ^ 2 ≤
        8 * (ht x - P x) ^ 2 + 2 * β ^ 2 := by
      intro x hx
      have h01 := hht x hx
      have h1 := zeta_lipschitz hβ (P x) (ht x)
      have h2 := zeta_approx_unit hβ h01.1 h01.2
      have h3 : |P x - zeta β (P x)| ≤ 2 * |ht x - P x| + β := by
        calc
          |P x - zeta β (P x)|
            = |(P x - ht x) + (ht x - zeta β (ht x)) + (zeta β (ht x) - zeta β (P x))| := by
              congr 1; ring
          _ ≤ |P x - ht x| + |ht x - zeta β (ht x)| + |zeta β (ht x) - zeta β (P x)| := by
              linarith only [abs_add_le (P x - ht x + (ht x - zeta β (ht x))) (zeta β (ht x) - zeta β (P x)), abs_add_le (P x - ht x) (ht x - zeta β (ht x))]
          _ ≤ |ht x - P x| + β + |ht x - P x| := by
              have hl1 : |P x - ht x| = |ht x - P x| := abs_sub_comm _ _
              have hl2 : |ht x - zeta β (ht x)| = |zeta β (ht x) - ht x| := abs_sub_comm _ _
              have hl3 : |zeta β (ht x) - zeta β (P x)| = |zeta β (P x) - zeta β (ht x)| := abs_sub_comm _ _
              linarith only [h1, h2, hl1, hl2, hl3]
          _ = 2 * |ht x - P x| + β := by ring
      have hsq1 : (P x - zeta β (P x)) ^ 2 ≤ (2 * |ht x - P x| + β) ^ 2 := by
        rw [← sq_abs (P x - zeta β (P x))]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hsq2 : (2 * |ht x - P x| + β) ^ 2 ≤ 8 * |ht x - P x| ^ 2 + 2 * β ^ 2 := by
        have hpos : 0 ≤ (2 * |ht x - P x| - β) ^ 2 := sq_nonneg _
        linarith
      rw [sq_abs] at hsq2
      exact hsq1.trans hsq2
    calc
      ipGen u₀ S (fun x => P x - zeta β (P x)) (fun x => P x - zeta β (P x))
        = ∑ x ∈ cubeOn S, μGen u₀ S x * (P x - zeta β (P x)) ^ 2 := by
          unfold ipGen; refine Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ x ∈ cubeOn S, μGen u₀ S x * (8 * (ht x - P x) ^ 2 + 2 * β ^ 2) := by
          refine Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hpt x hx) (μGen_nonneg u₀ S x))
      _ = 8 * ipGen u₀ S (fun x => ht x - P x) (fun x => ht x - P x) + 2 * β ^ 2 := by
          have hexp : ∀ x, μGen u₀ S x * (8 * (ht x - P x) ^ 2 + 2 * β ^ 2) =
              8 * (μGen u₀ S x * (ht x - P x) * (ht x - P x)) + (2 * β ^ 2) * μGen u₀ S x := by
            intro x; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, μGen_sum_one]
          simp only [ipGen]; ring
      _ ≤ 8 * (err / 8) ^ 2 + 2 * (err / 4) ^ 2 := by
          have hb2 : β ^ 2 ≤ (err / 4) ^ 2 := pow_le_pow_left₀ hβ.le hβ_err 2
          linarith
      _ = (err / 2) ^ 2 := by ring
  have hip_Z1 : ipGen u₀ S (fun x => P₁ x - zeta β (P₁ x)) (fun x => P₁ x - zeta β (P₁ x)) ≤ (err / 2) ^ 2 :=
    hzeta_P_approx ht1 P₁ hht1_bounds (hip_trunc1.trans (pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hd_err 2))
  have hip_Z2 : ipGen u₀ S (fun x => P₂ x - zeta β (P₂ x)) (fun x => P₂ x - zeta β (P₂ x)) ≤ (err / 2) ^ 2 :=
    hzeta_P_approx ht2 P₂ hht2_bounds (hip_trunc2.trans (pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hd_err 2))
  have hdiff4 : |edgeGen u₀ S P₁ P₂ - edgeGen u₀ S (fun x => zeta β (P₁ x)) (fun y => zeta β (P₂ y))| ≤ err := by
    have hb := edgeGen_sub_bound u₀ S P₁ P₂ (fun x => zeta β (P₁ x)) (fun y => zeta β (P₂ y))
    have hs1 : Real.sqrt (ipGen u₀ S (fun x => P₁ x - zeta β (P₁ x)) (fun x => P₁ x - zeta β (P₁ x))) ≤ err / 2 :=
      (Real.sqrt_le_sqrt hip_Z1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hs2 : Real.sqrt (ipGen u₀ S (fun x => P₂ x - zeta β (P₂ x)) (fun x => P₂ x - zeta β (P₂ x))) ≤ err / 2 :=
      (Real.sqrt_le_sqrt hip_Z2).trans (by rw [Real.sqrt_sq (by positivity)])
    have hn2 : Real.sqrt (ipGen u₀ S P₂ P₂) ≤ 1 :=
      (Real.sqrt_le_sqrt hip_P2_le).trans (by norm_num)
    have hn1 : Real.sqrt (ipGen u₀ S (fun x => zeta β (P₁ x)) (fun x => zeta β (P₁ x))) ≤ 1 := by
      refine (Real.sqrt_le_sqrt (ipGen_le_one u₀ S (fun x _ => zeta_nonneg_le_one hβ _))).trans (by norm_num)
    calc
      |edgeGen u₀ S P₁ P₂ - edgeGen u₀ S (fun x => zeta β (P₁ x)) (fun y => zeta β (P₂ y))|
        ≤ Real.sqrt (ipGen u₀ S (fun x => P₁ x - zeta β (P₁ x)) (fun x => P₁ x - zeta β (P₁ x))) *
            Real.sqrt (ipGen u₀ S P₂ P₂) +
          Real.sqrt (ipGen u₀ S (fun x => zeta β (P₁ x)) (fun x => zeta β (P₁ x))) *
            Real.sqrt (ipGen u₀ S (fun x => P₂ x - zeta β (P₂ x)) (fun x => P₂ x - zeta β (P₂ x))) := hb
      _ ≤ (err / 2) * 1 + 1 * (err / 2) := by
          exact add_le_add (mul_le_mul hs1 hn2 (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul hn1 hs2 (Real.sqrt_nonneg _) zero_le_one)
      _ = err := by ring
  let R : Finset (Fin n) := S \ (J₁ ∪ J₂)
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hInf_R1 : ∀ a ∈ R, InfGen u₀ S a P₁ ≤ τ₁ := by
    intro a ha
    have haS : a ∈ S := hRS ha
    have haJ1 : a ∉ J₁ := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left J₂ h)
    have ha_le : InfGen u₀ S a h₁ ≤ τ₁ := by
      by_contra hgt; push Not at hgt
      exact haJ1 (Finset.mem_filter.mpr ⟨haS, hgt⟩)
    calc
      InfGen u₀ S a P₁ ≤ InfGen u₀ S a ht1 := by
          simp only [InfGen]
          refine Finset.sum_le_sum (fun T hT => ?_)
          split_ifs
          · rw [fhat_evalPoly u₀ S c₁ hT]
            dsimp only [c₁]; split_ifs <;> simp [sq_nonneg]
          · exact le_rfl
      _ ≤ InfGen u₀ S a h₁ := InfGen_avgOver_le u₀ hJ₂S a h₁
      _ ≤ τ₁ := ha_le
  have hInf_R2 : ∀ a ∈ R, InfGen u₀ S a P₂ ≤ τ₁ := by
    intro a ha
    have haS : a ∈ S := hRS ha
    have haJ2 : a ∉ J₂ := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right J₁ h)
    have ha_le : InfGen u₀ S a h₂ ≤ τ₁ := by
      by_contra hgt; push Not at hgt
      exact haJ2 (Finset.mem_filter.mpr ⟨haS, hgt⟩)
    calc
      InfGen u₀ S a P₂ ≤ InfGen u₀ S a ht2 := by
          simp only [InfGen]
          refine Finset.sum_le_sum (fun T hT => ?_)
          split_ifs
          · rw [fhat_evalPoly u₀ S c₂ hT]
            dsimp only [c₂]; split_ifs <;> simp [sq_nonneg]
          · exact le_rfl
      _ ≤ InfGen u₀ S a h₂ := InfGen_avgOver_le u₀ hJ₁S a h₂
      _ ≤ τ₁ := ha_le
  have hsum_R1 : ∑ a ∈ R, InfGen u₀ S a P₁ ≤ M_inf := by
    have hsub : ∀ a ∈ R, InfGen u₀ S a P₁ ≤ InfGen u₀ S a h₁ := by
      intro a _
      calc
        InfGen u₀ S a P₁ ≤ InfGen u₀ S a ht1 := by
            simp only [InfGen]
            refine Finset.sum_le_sum (fun T hT => ?_)
            split_ifs
            · rw [fhat_evalPoly u₀ S c₁ hT]; dsimp only [c₁]; split_ifs <;> simp [sq_nonneg]
            · exact le_rfl
        _ ≤ InfGen u₀ S a h₁ := InfGen_avgOver_le u₀ hJ₂S a h₁
    calc
      ∑ a ∈ R, InfGen u₀ S a P₁ ≤ ∑ a ∈ R, InfGen u₀ S a h₁ := Finset.sum_le_sum hsub
      _ ≤ ∑ a ∈ S, InfGen u₀ S a h₁ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hRS (fun a _ _ => ?_)
          exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      _ ≤ M_inf := hh_sum_inf1
  have hsum_R2 : ∑ a ∈ R, InfGen u₀ S a P₂ ≤ M_inf := by
    have hsub : ∀ a ∈ R, InfGen u₀ S a P₂ ≤ InfGen u₀ S a h₂ := by
      intro a _
      calc
        InfGen u₀ S a P₂ ≤ InfGen u₀ S a ht2 := by
            simp only [InfGen]
            refine Finset.sum_le_sum (fun T hT => ?_)
            split_ifs
            · rw [fhat_evalPoly u₀ S c₂ hT]; dsimp only [c₂]; split_ifs <;> simp [sq_nonneg]
            · exact le_rfl
        _ ≤ InfGen u₀ S a h₂ := InfGen_avgOver_le u₀ hJ₁S a h₂
    calc
      ∑ a ∈ R, InfGen u₀ S a P₂ ≤ ∑ a ∈ R, InfGen u₀ S a h₂ := Finset.sum_le_sum hsub
      _ ≤ ∑ a ∈ S, InfGen u₀ S a h₂ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hRS (fun a _ _ => ?_)
          exact Finset.sum_nonneg (fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      _ ≤ M_inf := hh_sum_inf2
  have hlind := lindeberg_swap_K β hβ S d c₁ c₂ hc₁_deg hc₂_deg τ₁ hτ₁_pos.le R hRS hInf_R1 hInf_R2
  let uR : Fin n → Bool := fun i => decide (i ∈ R)
  have hdiff5 : |edgeGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) (fun y => zeta β (evalPoly uR S c₂ y)) -
      edgeGen u₀ S (fun x => zeta β (P₁ x)) (fun y => zeta β (P₂ y))| ≤ err := by
    have hsum_R : ∑ a ∈ R, (InfGen u₀ S a P₁ + InfGen u₀ S a P₂) ≤ 2 * M_inf := by
      rw [Finset.sum_add_distrib]; linarith
    have hs_eq : Real.sqrt τ₁ = s := Real.sqrt_sq hs_pos.le
    have hs_err : s ≤ err / (Cedge * (M3 + M4) + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hC1 : 0 ≤ 2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁ + 16 * (3 : ℝ) ^ (4 * d) * τ₁) := by
      positivity
    have hle1 : 2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁ + 16 * (3 : ℝ) ^ (4 * d) * τ₁) *
        ∑ a ∈ R, (InfGen u₀ S a P₁ + InfGen u₀ S a P₂) ≤
        2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁ + 16 * (3 : ℝ) ^ (4 * d) * τ₁) * (2 * M_inf) :=
      mul_le_mul_of_nonneg_left hsum_R hC1
    have hle2 : 2 * (4 / β ^ 2 + 2 / β) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁ + 16 * (3 : ℝ) ^ (4 * d) * τ₁) * (2 * M_inf) ≤
        Cedge * (M3 + M4) * s := by
      dsimp only [Cedge, M3, M4]
      rw [hs_eq]
      have hτ_le_s : τ₁ ≤ s := by dsimp only [τ₁]; rw [sq]; exact mul_le_of_le_one_right hs_pos.le hs_le_1
      have hC_pos : 0 ≤ 2 * (4 / β ^ 2 + 2 / β) * (2 * M_inf) := by positivity
      calc
        2 * (4 / β ^ 2 + 2 / β) * (8 * 3 ^ (2 * d) * s + 16 * 3 ^ (4 * d) * τ₁) * (2 * M_inf)
          = 2 * (4 / β ^ 2 + 2 / β) * (2 * M_inf) * (8 * 3 ^ (2 * d) * s + 16 * 3 ^ (4 * d) * τ₁) := by ring
        _ ≤ 2 * (4 / β ^ 2 + 2 / β) * (2 * M_inf) * (8 * 3 ^ (2 * d) * s + 16 * 3 ^ (4 * d) * s) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ_le_s (by positivity : (0 : ℝ) ≤ 16 * 3 ^ (4 * d)))) hC_pos
        _ = _ := by ring
    have hle3 : Cedge * (M3 + M4) * s ≤ err := by
      have hmul := mul_le_mul_of_nonneg_left hs_err (by positivity : 0 ≤ Cedge * (M3 + M4))
      calc
        Cedge * (M3 + M4) * s ≤ Cedge * (M3 + M4) * (err / (Cedge * (M3 + M4) + 1)) := hmul
        _ = err * ((Cedge * (M3 + M4)) / (Cedge * (M3 + M4) + 1)) := by ring
        _ ≤ err * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)) herr.le
        _ = err := mul_one _
    exact hlind.1.trans (hle1.trans (hle2.trans hle3))
  have hE_u₀_bound : ∀ (ht P : (Fin n → Bool) → ℝ),
      EGen u₀ S ht ≥ ε →
      ipGen u₀ S (fun x => ht x - P x) (fun x => ht x - P x) ≤ (ε / 12) ^ 2 →
      (∀ x ∈ cubeOn S, 0 ≤ ht x ∧ ht x ≤ 1) →
      EGen u₀ S (fun x => zeta β (P x)) ≥ 5 * ε / 6 := by
    intro ht P hhtE hip hht
    have hdiffE : |EGen u₀ S (fun x => zeta β (P x)) - EGen u₀ S ht| ≤ ε / 6 := by
      have h1 : ∀ x ∈ cubeOn S, |zeta β (P x) - ht x| ≤ |ht x - P x| + β := by
        intro x hx
        have h01 := hht x hx
        have hl := zeta_lipschitz hβ (P x) (ht x)
        have ha := zeta_approx_unit hβ h01.1 h01.2
        calc
          |zeta β (P x) - ht x|
            ≤ |zeta β (P x) - zeta β (ht x)| + |zeta β (ht x) - ht x| := abs_sub_le _ _ _
          _ ≤ |P x - ht x| + β := add_le_add hl ha
          _ = |ht x - P x| + β := by rw [abs_sub_comm]
      have h2 : EGen u₀ S (fun x => |ht x - P x|) ≤ ε / 12 := by
        have hcs : EGen u₀ S (fun x => |ht x - P x|) ^ 2 ≤ ipGen u₀ S (fun x => ht x - P x) (fun x => ht x - P x) := by
          have hrew : EGen u₀ S (fun x => |ht x - P x|) =
              ∑ x ∈ cubeOn S, Real.sqrt (μGen u₀ S x) * (Real.sqrt (μGen u₀ S x) * |ht x - P x|) := by
            unfold EGen
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hsq := Real.mul_self_sqrt (μGen_nonneg u₀ S x)
            calc
              μGen u₀ S x * |ht x - P x| = (Real.sqrt (μGen u₀ S x) * Real.sqrt (μGen u₀ S x)) * |ht x - P x| := by rw [hsq]
              _ = Real.sqrt (μGen u₀ S x) * (Real.sqrt (μGen u₀ S x) * |ht x - P x|) := by ring
          rw [hrew]
          have hq := Finset.sum_mul_sq_le_sq_mul_sq (cubeOn S)
            (fun x => Real.sqrt (μGen u₀ S x)) (fun x => Real.sqrt (μGen u₀ S x) * |ht x - P x|)
          have hl : ∑ x ∈ cubeOn S, Real.sqrt (μGen u₀ S x) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt (μGen_nonneg u₀ S _), μGen_sum_one]
          have hr : ∑ x ∈ cubeOn S, (Real.sqrt (μGen u₀ S x) * |ht x - P x|) ^ 2 =
              ipGen u₀ S (fun x => ht x - P x) (fun x => ht x - P x) := by
            unfold ipGen
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [mul_pow, Real.sq_sqrt (μGen_nonneg u₀ S x), sq_abs]; ring
          rwa [hl, one_mul, hr] at hq
        have hsq_le : EGen u₀ S (fun x => |ht x - P x|) ^ 2 ≤ (ε / 12) ^ 2 := hcs.trans hip
        have h0 : 0 ≤ EGen u₀ S (fun x => |ht x - P x|) :=
          Finset.sum_nonneg (fun x _ => mul_nonneg (μGen_nonneg u₀ S x) (abs_nonneg _))
        exact (sq_le_sq₀ h0 (by positivity)).mp hsq_le
      calc
        |EGen u₀ S (fun x => zeta β (P x)) - EGen u₀ S ht|
          = |∑ x ∈ cubeOn S, μGen u₀ S x * (zeta β (P x) - ht x)| := by
            unfold EGen
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl (fun x _ => by ring)
        _ ≤ ∑ x ∈ cubeOn S, |μGen u₀ S x * (zeta β (P x) - ht x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ cubeOn S, μGen u₀ S x * (|ht x - P x| + β) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            rw [abs_mul, abs_of_nonneg (μGen_nonneg u₀ S x)]
            exact mul_le_mul_of_nonneg_left (h1 x hx) (μGen_nonneg u₀ S x)
        _ = EGen u₀ S (fun x => |ht x - P x|) + β := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μGen_sum_one]
            simp only [EGen, one_mul]
        _ ≤ ε / 12 + ε / 12 := add_le_add h2 hβ_eps
        _ = ε / 6 := by ring
    linarith [(abs_sub_le_iff.mp hdiffE).2]
  have hE0_1 : EGen u₀ S (fun x => zeta β (P₁ x)) ≥ 5 * ε / 6 :=
    hE_u₀_bound ht1 P₁ hht1E (hip_trunc1.trans (pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hd_eps 2)) hht1_bounds
  have hE0_2 : EGen u₀ S (fun y => zeta β (P₂ y)) ≥ 5 * ε / 6 :=
    hE_u₀_bound ht2 P₂ hht2E (hip_trunc2.trans (pow_le_pow_left₀ (pow_nonneg hη₁_0 _) hd_eps 2)) hht2_bounds
  have hlind_E : 2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * M_inf ≤ ε / 12 := by
    have hs_eq : Real.sqrt τ₁ = s := Real.sqrt_sq hs_pos.le
    have hs_eps : s ≤ (ε / 12) / (CE * M3 + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * M_inf
        = CE * M3 * s := by dsimp only [CE, M3]; rw [hs_eq]; ring
      _ ≤ CE * M3 * ((ε / 12) / (CE * M3 + 1)) :=
          mul_le_mul_of_nonneg_left hs_eps (by positivity)
      _ = (ε / 12) * ((CE * M3) / (CE * M3 + 1)) := by ring
      _ ≤ (ε / 12) * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
      _ = ε / 12 := mul_one _
  have hER_1 : EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) ≥ ε / 2 := by
    have h1 := hlind.2.1
    have h2 : 2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * ∑ a ∈ R, InfGen u₀ S a P₁ ≤
        2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * M_inf :=
      mul_le_mul_of_nonneg_left hsum_R1 (by positivity)
    have hdiff : |EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) - EGen u₀ S (fun x => zeta β (P₁ x))| ≤ ε / 12 :=
      h1.trans (h2.trans hlind_E)
    linarith only [hε0, hE0_1, (abs_sub_le_iff.mp hdiff).2]
  have hER_2 : EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) ≥ ε / 2 := by
    have h1 := hlind.2.2
    have h2 : 2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * ∑ a ∈ R, InfGen u₀ S a P₂ ≤
        2 * (4 / β ^ 2) * (8 * (3 : ℝ) ^ (2 * d) * Real.sqrt τ₁) * M_inf :=
      mul_le_mul_of_nonneg_left hsum_R2 (by positivity)
    have hdiff : |EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) - EGen u₀ S (fun y => zeta β (P₂ y))| ≤ ε / 12 :=
      h1.trans (h2.trans hlind_E)
    linarith only [hε0, hE0_2, (abs_sub_le_iff.mp hdiff).2]
  have hend := endpoint_rh_lower_bound β hβ S J₁ J₂ hJ₁S hJ₂S hdisj c₁ c₂ hc₁_J2 hc₂_J1
  have hend_num : edgeGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) (fun y => zeta β (evalPoly uR S c₂ y)) ≥
      ε ^ 4 / 16 := by
    have hs1 : EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) ^ 2 ≥ (ε / 2) ^ 2 := by
      have : (ε / 2) ^ 2 ≤ EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hER_1 2
      exact this
    have hs2 : EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) ^ 2 ≥ (ε / 2) ^ 2 := by
      have : (ε / 2) ^ 2 ≤ EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hER_2 2
      exact this
    have hmul : (ε / 2) ^ 2 * (ε / 2) ^ 2 ≤
        EGen uR S (fun x => zeta β (evalPoly uR S c₁ x)) ^ 2 *
        EGen uR S (fun y => zeta β (evalPoly uR S c₂ y)) ^ 2 :=
      mul_le_mul hs1 hs2 (by positivity) (sq_nonneg _)
    have hpow : (ε / 2) ^ 2 * (ε / 2) ^ 2 = ε ^ 4 / 16 := by ring
    linarith only [hend, hmul, hpow]
  have h1' := (abs_sub_le_iff.mp hdiff1).2
  have h2' := (abs_sub_le_iff.mp hdiff2).2
  have h3' := (abs_sub_le_iff.mp hdiff3).2
  have h4' := (abs_sub_le_iff.mp hdiff4).2
  have h5' := (abs_sub_le_iff.mp hdiff5).1
  have h5err : ε ^ 4 / 16 - 5 * err = 3 * ε ^ 4 / 128 := by dsimp only [err]; ring
  have hδ_le : δ ≤ 3 * ε ^ 4 / 128 := by
    dsimp only [δ]
    have he4 : 0 ≤ ε ^ 4 := by positivity
    linarith only [he4]
  linarith only [hend_num, h1', h2', h3', h4', h5', h5err, hδ_le]

end QuantMOO


section BipartiteDFR

def BipartiteDFRSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧
    ∀ (n : ℕ) (S : Finset (Fin n)) (f₁ f₂ : (Fin n → Bool) → ℝ),
      (∀ x ∈ cubeOn S, 0 ≤ f₁ x ∧ f₁ x ≤ 1) →
      (∀ x ∈ cubeOn S, 0 ≤ f₂ x ∧ f₂ x ≤ 1) →
      edgeGen (fun _ => false) S f₁ f₂ ≤ δ →
      ∃ (flip : Bool) (J : Finset (Fin n)) (T : Finset (Fin n → Bool)),
        J ⊆ S ∧ J.card ≤ r ∧ T ⊆ cubeOn J ∧
        (∑ w ∈ cubeOn J, μGen (fun _ => false) J w * (if w ∈ T then (1 : ℝ) else 0)) ≤ 3 / 4 ∧
        EGen (fun _ => false) J (fun w => (if w ∈ T then (0 : ℝ) else 1) *
          EGen (fun _ => false) (S \ J) (fun x => (if flip then f₂ else f₁) (merge J w x))) ≤ ε

lemma card_cubeOn_eq_two_pow {n : ℕ} (J : Finset (Fin n)) :
    (cubeOn J).card = 2 ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp [cubeOn_empty]
  | insert a J ha ih =>
    rw [cubeOn_insert ha, Finset.card_union_of_disjoint cubeOn_insert_disjoint,
      Finset.card_image_of_injOn (setBit_injOn ha false),
      Finset.card_image_of_injOn (setBit_injOn ha true),
      Finset.card_insert_of_notMem ha, ih, pow_succ]
    omega

noncomputable def NGenOutside {n : ℕ} (isUnif : Fin n → Bool) (J S : Finset (Fin n))
    (η : ℝ) (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun z => NGen isUnif (S \ J) η (fun y => f (merge J z y)) z

lemma NGenOutside_merge {n : ℕ} (isUnif : Fin n → Bool) (J S : Finset (Fin n))
    (η : ℝ) (f : (Fin n → Bool) → ℝ) (w x : Fin n → Bool) :
    NGenOutside isUnif J S η f (merge J w x) =
      NGen isUnif (S \ J) η (fun y => f (merge J w y)) x := by
  simp only [NGenOutside, NGen]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hk : kNGen isUnif (S \ J) η (merge J w x) y = kNGen isUnif (S \ J) η x y := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
    simp [merge, hiJ]
  have hm : merge J (merge J w x) y = merge J w y := by
    ext i; by_cases hi : i ∈ J <;> simp [merge, hi]
  rw [hk, hm]

lemma merge_mem_cubeOn_of_mem_cubeOn {n : ℕ} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {z y : Fin n → Bool} (_hz : z ∈ cubeOn S) (hy : y ∈ cubeOn (S \ J)) :
    merge J z y ∈ cubeOn S := by
  rw [mem_cubeOn] at hy ⊢
  intro i hi
  by_cases hiJ : i ∈ J
  · exact absurd (hJS hiJ) hi
  · simp [merge, hiJ, hy i (fun h => hi (Finset.mem_sdiff.mp h).1)]

lemma NGenOutside_bounds {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1) {z : Fin n → Bool} (hz : z ∈ cubeOn S) :
    0 ≤ NGenOutside isUnif J S η f z ∧ NGenOutside isUnif J S η f z ≤ 1 := by
  dsimp only [NGenOutside]
  exact NGen_bounds isUnif (S \ J) h0 h1 (fun y hy => hf _ (merge_mem_cubeOn_of_mem_cubeOn hJS hz hy)) z

lemma edgeGen_NGenOutside_diff {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (K₀ : ℕ) (f₁ f₂ : (Fin n → Bool) → ℝ)
    (hf₁ : ∀ x ∈ cubeOn S, 0 ≤ f₁ x ∧ f₁ x ≤ 1)
    (hf₂ : ∀ x ∈ cubeOn S, 0 ≤ f₂ x ∧ f₂ x ≤ 1) :
    |edgeGen isUnif S f₁ f₂ -
     edgeGen isUnif S (NGenOutside isUnif J S η f₁) (NGenOutside isUnif J S η f₂)| ≤
      2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by
  rw [edgeGen_split isUnif hJS, edgeGen_split isUnif hJS]
  rw [← Finset.sum_sub_distrib]
  have hrow : ∀ w₁ ∈ cubeOn J,
      (∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
          edgeGen isUnif (S \ J) (fun x => f₁ (merge J w₁ x)) (fun y => f₂ (merge J w₂ y))) -
      (∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
          edgeGen isUnif (S \ J) (fun x => NGenOutside isUnif J S η f₁ (merge J w₁ x))
                                 (fun y => NGenOutside isUnif J S η f₂ (merge J w₂ y))) =
      ∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
        (edgeGen isUnif (S \ J) (fun x => f₁ (merge J w₁ x)) (fun y => f₂ (merge J w₂ y)) -
         edgeGen isUnif (S \ J) (NGen isUnif (S \ J) η (fun x => f₁ (merge J w₁ x)))
                                (NGen isUnif (S \ J) η (fun y => f₂ (merge J w₂ y)))) := by
    intro w₁ _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun w₂ _ => ?_)
    have he1 : (fun x => NGenOutside isUnif J S η f₁ (merge J w₁ x)) =
        NGen isUnif (S \ J) η (fun x => f₁ (merge J w₁ x)) := by
      ext x; exact NGenOutside_merge isUnif J S η f₁ w₁ x
    have he2 : (fun y => NGenOutside isUnif J S η f₂ (merge J w₂ y)) =
        NGen isUnif (S \ J) η (fun y => f₂ (merge J w₂ y)) := by
      ext y; exact NGenOutside_merge isUnif J S η f₂ w₂ y
    rw [he1, he2]; ring
  rw [Finset.sum_congr rfl hrow]
  calc
    |∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ * _|
      ≤ ∑ w₁ ∈ cubeOn J, |∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ * _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, |wGen isUnif J w₁ w₂ * _| :=
        Finset.sum_le_sum (fun w₁ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ *
          (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀) := by
        refine Finset.sum_le_sum (fun w₁ hw1 => Finset.sum_le_sum (fun w₂ hw2 => ?_))
        have hw0 : 0 ≤ wGen isUnif J w₁ w₂ := Finset.prod_nonneg (fun i _ => w₁_nonneg (isUnif i) (w₁ i) (w₂ i))
        rw [abs_mul, abs_of_nonneg hw0]
        refine mul_le_mul_of_nonneg_left ?_ hw0
        have hm1 : ∀ x ∈ cubeOn (S \ J), 0 ≤ f₁ (merge J w₁ x) ∧ f₁ (merge J w₁ x) ≤ 1 := by
          intro x hx
          exact hf₁ _ (by
            rw [mem_cubeOn] at hw1 hx ⊢
            intro i hi
            by_cases hiJ : i ∈ J
            · exact absurd (hJS hiJ) hi
            · simp [merge, hiJ, hx i (fun h => hi (Finset.mem_sdiff.mp h).1)])
        have hm2 : ∀ y ∈ cubeOn (S \ J), 0 ≤ f₂ (merge J w₂ y) ∧ f₂ (merge J w₂ y) ≤ 1 := by
          intro y hy
          exact hf₂ _ (by
            rw [mem_cubeOn] at hw2 hy ⊢
            intro i hi
            by_cases hiJ : i ∈ J
            · exact absurd (hJS hiJ) hi
            · simp [merge, hiJ, hy i (fun h => hi (Finset.mem_sdiff.mp h).1)])
        exact edgeGen_NGen_diff isUnif (S \ J) h0 h1 K₀ _ _ hm1 hm2
    _ = 2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ := by
        have hrow_sum : ∀ w₁ ∈ cubeOn J,
            (∑ w₂ ∈ cubeOn J, wGen isUnif J w₁ w₂ * (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀)) =
            μGen isUnif J w₁ * (2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀) := by
          intro w₁ _
          rw [← Finset.sum_mul, wGen_sum_right_aux]
        rw [Finset.sum_congr rfl hrow_sum, ← Finset.sum_mul, μGen_sum_one, one_mul]

lemma sum_fhat_union_sq {n : ℕ} (isUnif : Fin n → Bool) {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (f : (Fin n → Bool) → ℝ) {T₂ : Finset (Fin n)} (hT₂ : T₂ ⊆ S \ J) :
    ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2 =
      ∑ w ∈ cubeOn J, μGen isUnif J w * fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ ^ 2 := by
  have hT₂_disj : Disjoint T₂ J := Finset.disjoint_of_subset_left hT₂ disjoint_sdiff_self_left
  have hpow : ∀ T₁ ∈ J.powerset,
      fhat isUnif S f (T₁ ∪ T₂) =
      fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ := by
    intro T₁ hT₁
    have hT₁J : T₁ ⊆ J := Finset.mem_powerset.mp hT₁
    simp only [fhat, ipGen]
    rw [sum_cubeOn_split hJS]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun x _ => ?_))
    have hμ := μGen_union isUnif (S₁ := J) (S₂ := S \ J) disjoint_sdiff_self_right w x
    rw [Finset.union_sdiff_of_subset hJS] at hμ
    rw [hμ, χGen_union_merge isUnif hT₁J hT₂_disj]
    ring
  have hpowsq : ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2 =
      ∑ T₁ ∈ J.powerset, fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ ^ 2 :=
    Finset.sum_congr rfl (fun T₁ hT₁ => by rw [hpow T₁ hT₁])
  have hp := parseval isUnif J
    (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂)
    (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂)
  simp only [ipGen] at hp
  calc
    ∑ T₁ ∈ J.powerset, fhat isUnif S f (T₁ ∪ T₂) ^ 2
      = ∑ T₁ ∈ J.powerset,
          fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ *
          fhat isUnif J (fun w => fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂) T₁ := by
        rw [hpowsq]; exact Finset.sum_congr rfl (fun T₁ _ => by ring)
    _ = ∑ w ∈ cubeOn J, μGen isUnif J w * fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ *
          fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ := hp.symm
    _ = ∑ w ∈ cubeOn J, μGen isUnif J w * fhat isUnif (S \ J) (fun x => f (merge J w x)) T₂ ^ 2 := by
        exact Finset.sum_congr rfl (fun w _ => by ring)

noncomputable def potPsi {n : ℕ} (S J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (1 / 2 : ℝ) ^ (T \ J).card * fhat (fun _ => false) S f T ^ 2

lemma potPsi_nonneg {n : ℕ} (S J : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) :
    0 ≤ potPsi S J f :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))

lemma potPsi_le_one {n : ℕ} (S J : Finset (Fin n)) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1) :
    potPsi S J f ≤ 1 := by
  let u₀ : Fin n → Bool := fun _ => false
  calc
    potPsi S J f ≤ ∑ T ∈ S.powerset, 1 * fhat u₀ S f T ^ 2 := by
        refine Finset.sum_le_sum (fun T _ => ?_)
        have hpow : (1 / 2 : ℝ) ^ (T \ J).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = ipGen u₀ S f f := by
        simp_rw [one_mul]
        rw [parseval]; exact Finset.sum_congr rfl (fun T _ => by ring)
    _ ≤ 1 := ipGen_le_one u₀ S hf

lemma potPsi_diff {n : ℕ} {J J' S : Finset (Fin n)} (hJ : J ⊆ J') (hJ' : J' ⊆ S)
    (f : (Fin n → Bool) → ℝ) :
    potPsi S J' f - potPsi S J f =
      ∑ w ∈ cubeOn J, μGen (fun _ => false) J w *
        ∑ T₂ ∈ (S \ J).powerset,
          ((1 / 2 : ℝ) ^ (T₂ \ (J' \ J)).card - (1 / 2 : ℝ) ^ T₂.card) *
            fhat (fun _ => false) (S \ J) (fun x => f (merge J w x)) T₂ ^ 2 := by
  let u₀ : Fin n → Bool := fun _ => false
  have hJS : J ⊆ S := Finset.Subset.trans hJ hJ'
  have hbij : ∀ (g : Finset (Fin n) → ℝ),
      ∑ T ∈ S.powerset, g T =
      ∑ T₂ ∈ (S \ J).powerset, ∑ T₁ ∈ J.powerset, g (T₁ ∪ T₂) := by
    intro g
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.2 ∪ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp2, hp1⟩
      rw [Finset.mem_powerset] at hp1 hp2 ⊢
      exact Finset.union_subset (hp1.trans hJS) (hp2.trans Finset.sdiff_subset)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hp1_rest, hp1_J⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hp2_rest, hp2_J⟩
      rw [Finset.mem_powerset] at hp1_rest hp1_J hp2_rest hp2_J
      ext1
      · ext x
        have hx : x ∈ p₁.2 ∪ p₁.1 ↔ x ∈ p₂.2 ∪ p₂.1 := by rw [heq]
        by_cases hxJ : x ∈ J
        · exact ⟨fun h => False.elim ((Finset.mem_sdiff.mp (hp1_rest h)).2 hxJ),
                 fun h => False.elim ((Finset.mem_sdiff.mp (hp2_rest h)).2 hxJ)⟩
        · have h1 : x ∉ p₁.2 := fun h => hxJ (hp1_J h)
          have h2 : x ∉ p₂.2 := fun h => hxJ (hp2_J h)
          simp only [Finset.mem_union, h1, h2, false_or] at hx
          exact hx
      · ext x
        have hx : x ∈ p₁.2 ∪ p₁.1 ↔ x ∈ p₂.2 ∪ p₂.1 := by rw [heq]
        by_cases hxJ : x ∈ J
        · have h1 : x ∉ p₁.1 := fun h => (Finset.mem_sdiff.mp (hp1_rest h)).2 hxJ
          have h2 : x ∉ p₂.1 := fun h => (Finset.mem_sdiff.mp (hp2_rest h)).2 hxJ
          simp only [Finset.mem_union, h1, h2, or_false] at hx
          exact hx
        · exact ⟨fun h => False.elim (hxJ (hp1_J h)), fun h => False.elim (hxJ (hp2_J h))⟩
    · intro T hT
      rw [Finset.mem_powerset] at hT
      refine ⟨⟨T \ J, T ∩ J⟩, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        (fun x hx => Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩),
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · intro p _; rfl
  rw [potPsi, potPsi, ← Finset.sum_sub_distrib, hbij]
  have hinner : ∀ T₂ ∈ (S \ J).powerset,
      (∑ T₁ ∈ J.powerset,
        ((1 / 2 : ℝ) ^ ((T₁ ∪ T₂) \ J').card * fhat u₀ S f (T₁ ∪ T₂) ^ 2 -
         (1 / 2 : ℝ) ^ ((T₁ ∪ T₂) \ J).card * fhat u₀ S f (T₁ ∪ T₂) ^ 2)) =
      ((1 / 2 : ℝ) ^ (T₂ \ (J' \ J)).card - (1 / 2 : ℝ) ^ T₂.card) *
        ∑ w ∈ cubeOn J, μGen u₀ J w * fhat u₀ (S \ J) (fun x => f (merge J w x)) T₂ ^ 2 := by
    intro T₂ hT₂
    have hT₂' := Finset.mem_powerset.mp hT₂
    have hcoeff : ∀ T₁ ∈ J.powerset,
        ((1 / 2 : ℝ) ^ ((T₁ ∪ T₂) \ J').card * fhat u₀ S f (T₁ ∪ T₂) ^ 2 -
         (1 / 2 : ℝ) ^ ((T₁ ∪ T₂) \ J).card * fhat u₀ S f (T₁ ∪ T₂) ^ 2) =
        ((1 / 2 : ℝ) ^ (T₂ \ (J' \ J)).card - (1 / 2 : ℝ) ^ T₂.card) *
          fhat u₀ S f (T₁ ∪ T₂) ^ 2 := by
      intro T₁ hT₁
      have hT₁J := Finset.mem_powerset.mp hT₁
      have he1 : (T₁ ∪ T₂) \ J = T₂ := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hiJ⟩
          · exact absurd (hT₁J h1) hiJ
          · exact h2
        · intro h2
          exact ⟨Or.inr h2, (Finset.mem_sdiff.mp (hT₂' h2)).2⟩
      have he2 : (T₁ ∪ T₂) \ J' = T₂ \ (J' \ J) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hiJ'⟩
          · exact absurd (hJ (hT₁J h1)) hiJ'
          · exact ⟨h2, fun h => hiJ' h.1⟩
        · rintro ⟨h2, hn⟩
          have hiJ : i ∉ J := (Finset.mem_sdiff.mp (hT₂' h2)).2
          exact ⟨Or.inr h2, fun hiJ' => hn ⟨hiJ', hiJ⟩⟩
      rw [he1, he2]; ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, sum_fhat_union_sq u₀ hJS f hT₂']
  rw [Finset.sum_congr rfl hinner]
  have hswap :
      (∑ T₂ ∈ (S \ J).powerset,
        ((1 / 2 : ℝ) ^ (T₂ \ (J' \ J)).card - (1 / 2 : ℝ) ^ T₂.card) *
          ∑ w ∈ cubeOn J, μGen u₀ J w * fhat u₀ (S \ J) (fun x => f (merge J w x)) T₂ ^ 2) =
      ∑ T₂ ∈ (S \ J).powerset, ∑ w ∈ cubeOn J,
        μGen u₀ J w * (((1 / 2 : ℝ) ^ (T₂ \ (J' \ J)).card - (1 / 2 : ℝ) ^ T₂.card) *
          fhat u₀ (S \ J) (fun x => f (merge J w x)) T₂ ^ 2) := by
    refine Finset.sum_congr rfl (fun T₂ _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => by ring)
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.mul_sum]

lemma wGen_pairs_union_bound {n : ℕ} (J : Finset (Fin n)) {T₁ T₂ : Finset (Fin n → Bool)}
    (hT₁ : T₁ ⊆ cubeOn J) (hT₂ : T₂ ⊆ cubeOn J) :
    ∑ w₁ ∈ T₁, ∑ w₂ ∈ T₂, wGen (fun _ => false) J w₁ w₂ ≥
      (∑ w₁ ∈ T₁, μGen (fun _ => false) J w₁) +
      (∑ w₂ ∈ T₂, μGen (fun _ => false) J w₂) - 1 := by
  let u₀ : Fin n → Bool := fun _ => false
  have hA_rewrite : ∀ (T : Finset (Fin n → Bool)), T ⊆ cubeOn J → ∀ (g : (Fin n → Bool) → ℝ),
      ∑ w ∈ T, g w = ∑ w ∈ cubeOn J, (if w ∈ T then (1 : ℝ) else 0) * g w := by
    intro T hT g
    rw [← Finset.sum_filter_add_sum_filter_not (cubeOn J) (fun w => w ∈ T)]
    have h0 : ∑ w ∈ cubeOn J with w ∉ T, (if w ∈ T then (1 : ℝ) else 0) * g w = 0 := by
      refine Finset.sum_eq_zero (fun w hw => ?_)
      rw [if_neg (Finset.mem_filter.mp hw).2, zero_mul]
    rw [h0, add_zero]
    have hfilt : (cubeOn J).filter (fun w => w ∈ T) = T := by
      ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
    have h1 : ∑ w ∈ (cubeOn J).filter (fun w => w ∈ T), (if w ∈ T then (1 : ℝ) else 0) * g w =
        ∑ w ∈ T, g w := by
      rw [hfilt]
      exact Finset.sum_congr rfl (fun w hw => by rw [if_pos hw, one_mul])
    exact h1.symm
  have hL : ∑ w₁ ∈ T₁, ∑ w₂ ∈ T₂, wGen u₀ J w₁ w₂ =
      ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J,
        wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) * (if w₂ ∈ T₂ then (1 : ℝ) else 0)) := by
    rw [hA_rewrite T₁ hT₁]
    refine Finset.sum_congr rfl (fun w₁ _ => ?_)
    rw [hA_rewrite T₂ hT₂, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w₂ _ => by ring)
  have hpt : ∀ w₁ w₂,
      wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) + (if w₂ ∈ T₂ then (1 : ℝ) else 0) - 1) ≤
      wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) * (if w₂ ∈ T₂ then (1 : ℝ) else 0)) := by
    intro w₁ w₂
    have hw0 : 0 ≤ wGen u₀ J w₁ w₂ := Finset.prod_nonneg (fun i _ => w₁_nonneg (u₀ i) (w₁ i) (w₂ i))
    refine mul_le_mul_of_nonneg_left ?_ hw0
    split_ifs <;> linarith
  have hsum_ineq :
      ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J,
        wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) + (if w₂ ∈ T₂ then (1 : ℝ) else 0) - 1) ≤
      ∑ w₁ ∈ T₁, ∑ w₂ ∈ T₂, wGen u₀ J w₁ w₂ := by
    rw [hL]
    exact Finset.sum_le_sum (fun w₁ _ => Finset.sum_le_sum (fun w₂ _ => hpt w₁ w₂))
  have hR :
      ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J,
        wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) + (if w₂ ∈ T₂ then (1 : ℝ) else 0) - 1) =
      (∑ w₁ ∈ T₁, μGen u₀ J w₁) + (∑ w₂ ∈ T₂, μGen u₀ J w₂) - 1 := by
    have hexp : ∀ w₁ w₂,
        wGen u₀ J w₁ w₂ * ((if w₁ ∈ T₁ then (1 : ℝ) else 0) + (if w₂ ∈ T₂ then (1 : ℝ) else 0) - 1) =
        (if w₁ ∈ T₁ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂ +
        (if w₂ ∈ T₂ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂ - wGen u₀ J w₁ w₂ := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, (if w₁ ∈ T₁ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂ =
        ∑ w₁ ∈ T₁, μGen u₀ J w₁ := by
      have hinner : ∀ w₁, (∑ w₂ ∈ cubeOn J, (if w₁ ∈ T₁ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂) =
          (if w₁ ∈ T₁ then (1 : ℝ) else 0) * μGen u₀ J w₁ := by
        intro w₁; rw [← Finset.mul_sum, wGen_sum_right_aux]
      simp_rw [hinner]
      exact (hA_rewrite T₁ hT₁ (μGen u₀ J)).symm
    have s2 : ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, (if w₂ ∈ T₂ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂ =
        ∑ w₂ ∈ T₂, μGen u₀ J w₂ := by
      rw [Finset.sum_comm]
      have hinner : ∀ w₂, (∑ w₁ ∈ cubeOn J, (if w₂ ∈ T₂ then (1 : ℝ) else 0) * wGen u₀ J w₁ w₂) =
          (if w₂ ∈ T₂ then (1 : ℝ) else 0) * μGen u₀ J w₂ := by
        intro w₂; rw [← Finset.mul_sum, wGen_sum_left_aux]
      simp_rw [hinner]
      exact (hA_rewrite T₂ hT₂ (μGen u₀ J)).symm
    have s3 : ∑ w₁ ∈ cubeOn J, ∑ w₂ ∈ cubeOn J, wGen u₀ J w₁ w₂ = 1 := by
      simp_rw [wGen_sum_right_aux, μGen_sum_one]
    rw [s1, s2, s3]
  linarith

lemma InfGen_NGen_deg_tail {n : ℕ} (S' : Finset (Fin n)) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (d : ℕ) (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x ∈ cubeOn S', 0 ≤ f x ∧ f x ≤ 1) :
    InfGen (fun _ => false) S' i (NGen (fun _ => false) S' η f) ≤
      (∑ T ∈ S'.powerset with i ∈ T ∧ T.card ≤ d, fhat (fun _ => false) S' f T ^ 2) +
        η ^ (2 * d) := by
  let u₀ : Fin n → Bool := fun _ => false
  rw [InfGen, ← Finset.sum_filter_add_sum_filter_not S'.powerset (fun T => T.card ≤ d)]
  have hhead :
      ∑ T ∈ S'.powerset with T.card ≤ d,
        (if i ∈ T then fhat u₀ S' (NGen u₀ S' η f) T ^ 2 else 0) ≤
      ∑ T ∈ S'.powerset with i ∈ T ∧ T.card ≤ d, fhat u₀ S' f T ^ 2 := by
    have hrew : (∑ T ∈ S'.powerset with i ∈ T ∧ T.card ≤ d, fhat u₀ S' f T ^ 2) =
        ∑ T ∈ S'.powerset with T.card ≤ d, (if i ∈ T then fhat u₀ S' f T ^ 2 else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S'.powerset.filter (fun T => T.card ≤ d)) (fun T => i ∈ T)]
      have h0' : ∑ T ∈ (S'.powerset.filter (fun T => T.card ≤ d)).filter (fun T => i ∉ T),
          (if i ∈ T then fhat u₀ S' f T ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun T hT => ?_)
        rw [if_neg (Finset.mem_filter.mp hT).2]
      rw [h0', add_zero]
      have hfilt : (S'.powerset.filter (fun T => T.card ≤ d)).filter (fun T => i ∈ T) =
          S'.powerset.filter (fun T => i ∈ T ∧ T.card ≤ d) := by
        ext T; simp only [Finset.mem_filter]; tauto
      rw [hfilt]
      exact (Finset.sum_congr rfl (fun T hT => by rw [if_pos (Finset.mem_filter.mp hT).2.1])).symm
    rw [hrew]
    refine Finset.sum_le_sum (fun T hT => ?_)
    split_ifs with hiT
    · rw [fhat_NGen u₀ S' η f (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1), mul_pow]
      have hpow : (η ^ T.card) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
      exact mul_le_of_le_one_left (sq_nonneg _) hpow
    · exact le_rfl
  have htail :
      ∑ T ∈ S'.powerset with ¬ T.card ≤ d,
        (if i ∈ T then fhat u₀ S' (NGen u₀ S' η f) T ^ 2 else 0) ≤ η ^ (2 * d) := by
    calc
      ∑ T ∈ S'.powerset with ¬ T.card ≤ d,
          (if i ∈ T then fhat u₀ S' (NGen u₀ S' η f) T ^ 2 else 0)
        ≤ ∑ T ∈ S'.powerset with ¬ T.card ≤ d, η ^ (2 * d) * fhat u₀ S' f T ^ 2 := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hT' := Finset.mem_filter.mp hT
          have hgt : 2 * d ≤ 2 * T.card := Nat.mul_le_mul_left 2 (Nat.le_of_not_ge hT'.2)
          split_ifs
          · rw [fhat_NGen u₀ S' η f (Finset.mem_powerset.mp hT'.1), mul_pow, ← pow_mul, mul_comm T.card 2]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hgt) (sq_nonneg _)
          · positivity
      _ ≤ ∑ T ∈ S'.powerset, η ^ (2 * d) * fhat u₀ S' f T ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = η ^ (2 * d) * ipGen u₀ S' f f := by
          rw [← Finset.mul_sum, parseval]
          congr 1; exact Finset.sum_congr rfl (fun T _ => by ring)
      _ ≤ η ^ (2 * d) * 1 := mul_le_mul_of_nonneg_left (ipGen_le_one u₀ S' hf) (pow_nonneg h0 _)
      _ = η ^ (2 * d) := mul_one _
  exact add_le_add hhead htail

theorem thm_bipartitedfr : BipartiteDFRSpec := by
  intro ε hε0 hε1
  obtain ⟨δ_moo, hδ_moo, τ_moo, hτ_moo, hmoo⟩ := lem_quantmoo (ε / 2) (by positivity) (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ_moo / 16)
    (by norm_num : (1 / 3 : ℝ) < 1)
  let η : ℝ := 1 - min (1 / 2) (δ_moo / (32 * ((K₀ : ℝ) + 1)))
  have hη_sub_pos : 0 < min (1 / 2 : ℝ) (δ_moo / (32 * ((K₀ : ℝ) + 1))) :=
    lt_min (by norm_num) (by positivity)
  have hη_sub_half : min (1 / 2 : ℝ) (δ_moo / (32 * ((K₀ : ℝ) + 1))) ≤ 1 / 2 := min_le_left _ _
  have hη_sub_err : min (1 / 2 : ℝ) (δ_moo / (32 * ((K₀ : ℝ) + 1))) ≤ δ_moo / (32 * ((K₀ : ℝ) + 1)) :=
    min_le_right _ _
  have hη_0 : 0 ≤ η := by linarith
  have hη_1 : η < 1 := by linarith
  have hη_diff : 2 * (K₀ : ℝ) * (1 - η) + (1 / 3 : ℝ) ^ K₀ ≤ δ_moo / 8 := by
    have h1 : 1 - η ≤ δ_moo / (32 * ((K₀ : ℝ) + 1)) := by dsimp only [η]; linarith
    have h2 : 2 * (K₀ : ℝ) * (1 - η) ≤ 2 * ((K₀ : ℝ) + 1) * (δ_moo / (32 * ((K₀ : ℝ) + 1))) := by
      have hk0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg K₀
      have hsub0 : 0 ≤ 1 - η := by linarith
      nlinarith
    have h3 : 2 * ((K₀ : ℝ) + 1) * (δ_moo / (32 * ((K₀ : ℝ) + 1))) = δ_moo / 16 := by
      have hne : (32 : ℝ) * ((K₀ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have hη2_1 : η ^ 2 < 1 := by nlinarith
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < τ_moo / 2) hη2_1
  have hd_tail : η ^ (2 * d) ≤ τ_moo / 2 := by
    rw [pow_mul]; exact hd.le
  let c : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d * (τ_moo / 2)
  have hc_pos : 0 < c := by positivity
  let M_steps : ℕ := Nat.ceil (1 / c) + 1
  let stepSize : ℕ → ℕ := fun m => m + 2 ^ m
  let r : ℕ := Nat.iterate stepSize M_steps 0 + 1
  have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  let δ : ℝ := δ_moo / 16
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, r, hr_pos, ?_⟩
  intro n S f₁ f₂ hf₁ hf₂ hedge
  let u₀ : Fin n → Bool := fun _ => false
  have hstep_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → stepSize m₁ ≤ stepSize m₂ := by
    intro m₁ m₂ hm
    dsimp only [stepSize]
    exact Nat.add_le_add hm (Nat.pow_le_pow_right (by norm_num) hm)
  have hiter_mono : ∀ k : ℕ, stepSize^[k] 0 ≤ stepSize^[k + 1] 0 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact Nat.le_add_right _ _
  have hiter_loop : ∀ k : ℕ,
      (∃ (flip : Bool) (J : Finset (Fin n)) (T : Finset (Fin n → Bool)),
        J ⊆ S ∧ J.card ≤ stepSize^[k] 0 ∧ T ⊆ cubeOn J ∧
        (∑ w ∈ cubeOn J, μGen u₀ J w * (if w ∈ T then (1 : ℝ) else 0)) ≤ 3 / 4 ∧
        EGen u₀ J (fun w => (if w ∈ T then (0 : ℝ) else 1) *
          EGen u₀ (S \ J) (fun x => (if flip then f₂ else f₁) (merge J w x))) ≤ ε) ∨
      (∃ J : Finset (Fin n), J ⊆ S ∧ J.card ≤ stepSize^[k] 0 ∧ (k : ℝ) * c ≤ potPsi S J f₁) := by
    intro k
    induction k with
    | zero =>
      right
      refine ⟨∅, Finset.empty_subset S, by simp, ?_⟩
      simp [potPsi_nonneg]
    | succ k ih =>
      rcases ih with ⟨flip, J, T, hJS, hJcard, hTJ, hTmeas, hres⟩ | ⟨J, hJS, hJcard, hPsi⟩
      · left
        exact ⟨flip, J, T, hJS, hJcard.trans (hiter_mono k), hTJ, hTmeas, hres⟩
      · let T₁ : Finset (Fin n → Bool) :=
          (cubeOn J).filter (fun w => ε / 2 < EGen u₀ (S \ J) (fun x => f₁ (merge J w x)))
        let T₂ : Finset (Fin n → Bool) :=
          (cubeOn J).filter (fun w => ε / 2 < EGen u₀ (S \ J) (fun x => f₂ (merge J w x)))
        have hT₁_sub : T₁ ⊆ cubeOn J := Finset.filter_subset _ _
        have hT₂_sub : T₂ ⊆ cubeOn J := Finset.filter_subset _ _
        by_cases h1 : (∑ w ∈ cubeOn J, μGen u₀ J w * (if w ∈ T₁ then (1 : ℝ) else 0)) ≤ 3 / 4
        · left
          refine ⟨false, J, T₁, hJS, hJcard.trans (hiter_mono k), hT₁_sub, h1, ?_⟩
          have hbound : ∀ w ∈ cubeOn J,
              (if w ∈ T₁ then (0 : ℝ) else 1) *
                EGen u₀ (S \ J) (fun x => (if false then f₂ else f₁) (merge J w x)) ≤ ε / 2 := by
            intro w hw
            by_cases hwT : w ∈ T₁
            · simp [hwT]; positivity
            · simp only [hwT, ↓reduceIte, one_mul, Bool.false_eq_true]
              by_contra hgt; push Not at hgt
              exact hwT (Finset.mem_filter.mpr ⟨hw, hgt⟩)
          calc
            EGen u₀ J (fun w => (if w ∈ T₁ then (0 : ℝ) else 1) *
                EGen u₀ (S \ J) (fun x => (if false then f₂ else f₁) (merge J w x)))
              ≤ EGen u₀ J (fun _ => ε / 2) := by
                refine Finset.sum_le_sum (fun w hw =>
                  mul_le_mul_of_nonneg_left (hbound w hw) (μGen_nonneg u₀ J w))
            _ = ε / 2 := by unfold EGen; rw [← Finset.sum_mul, μGen_sum_one, one_mul]
            _ ≤ ε := by linarith only [hε0]
        · by_cases h2 : (∑ w ∈ cubeOn J, μGen u₀ J w * (if w ∈ T₂ then (1 : ℝ) else 0)) ≤ 3 / 4
          · left
            refine ⟨true, J, T₂, hJS, hJcard.trans (hiter_mono k), hT₂_sub, h2, ?_⟩
            have hbound : ∀ w ∈ cubeOn J,
                (if w ∈ T₂ then (0 : ℝ) else 1) *
                  EGen u₀ (S \ J) (fun x => (if true then f₂ else f₁) (merge J w x)) ≤ ε / 2 := by
              intro w hw
              by_cases hwT : w ∈ T₂
              · simp [hwT]; positivity
              · simp only [hwT, ↓reduceIte, one_mul]
                by_contra hgt; push Not at hgt
                exact hwT (Finset.mem_filter.mpr ⟨hw, hgt⟩)
            calc
              EGen u₀ J (fun w => (if w ∈ T₂ then (0 : ℝ) else 1) *
                  EGen u₀ (S \ J) (fun x => (if true then f₂ else f₁) (merge J w x)))
                ≤ EGen u₀ J (fun _ => ε / 2) := by
                  refine Finset.sum_le_sum (fun w hw =>
                    mul_le_mul_of_nonneg_left (hbound w hw) (μGen_nonneg u₀ J w))
              _ = ε / 2 := by unfold EGen; rw [← Finset.sum_mul, μGen_sum_one, one_mul]
              _ ≤ ε := by linarith only [hε0]
          · push Not at h1 h2
            have hT_eq : ∀ (T : Finset (Fin n → Bool)), T ⊆ cubeOn J →
                ∑ w ∈ T, μGen u₀ J w = ∑ w ∈ cubeOn J, μGen u₀ J w * (if w ∈ T then (1 : ℝ) else 0) := by
              intro T hT
              rw [← Finset.sum_filter_add_sum_filter_not (cubeOn J) (fun w => w ∈ T)]
              have hz : ∑ w ∈ cubeOn J with w ∉ T, μGen u₀ J w * (if w ∈ T then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero (fun w hw => ?_)
                rw [if_neg (Finset.mem_filter.mp hw).2, mul_zero]
              rw [hz, add_zero]
              have hfilt : (cubeOn J).filter (fun w => w ∈ T) = T := by
                ext w; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
              rw [hfilt]
              exact (Finset.sum_congr rfl (fun w hw => by rw [if_pos hw, mul_one])).symm
            have hT₁_gt : 3 / 4 < ∑ w ∈ T₁, μGen u₀ J w := by rw [hT_eq T₁ hT₁_sub]; exact h1
            have hT₂_gt : 3 / 4 < ∑ w ∈ T₂, μGen u₀ J w := by rw [hT_eq T₂ hT₂_sub]; exact h2
            have hpairs_gt : 1 / 2 < ∑ w₁ ∈ T₁, ∑ w₂ ∈ T₂, wGen u₀ J w₁ w₂ := by
              have hu := wGen_pairs_union_bound J hT₁_sub hT₂_sub
              linarith only [hu, hT₁_gt, hT₂_gt]
            let hs1 := NGenOutside u₀ J S η f₁
            let hs2 := NGenOutside u₀ J S η f₂
            have hhs1_b : ∀ x ∈ cubeOn S, 0 ≤ hs1 x ∧ hs1 x ≤ 1 := fun x hx =>
              NGenOutside_bounds u₀ hJS hη_0 hη_1.le hf₁ hx
            have hhs2_b : ∀ x ∈ cubeOn S, 0 ≤ hs2 x ∧ hs2 x ≤ 1 := fun x hx =>
              NGenOutside_bounds u₀ hJS hη_0 hη_1.le hf₂ hx
            have hedge_hs : edgeGen u₀ S hs1 hs2 ≤ 3 * δ_moo / 16 := by
              have hdiff := edgeGen_NGenOutside_diff u₀ hJS hη_0 hη_1.le K₀ f₁ f₂ hf₁ hf₂
              have hd' := hdiff.trans hη_diff
              have h1' := (abs_sub_le_iff.mp hd').2
              have hδ' : δ = δ_moo / 16 := rfl
              linarith only [hedge, h1', hδ']
            let GoodPairs := (T₁ ×ˢ T₂).filter (fun p =>
              ∀ i ∈ S \ J, ¬ (InfGen u₀ (S \ J) i (fun x => hs1 (merge J p.1 x)) > τ_moo ∧
                             InfGen u₀ (S \ J) i (fun y => hs2 (merge J p.2 y)) > τ_moo))
            have hgood_edge : ∀ p ∈ GoodPairs,
                edgeGen u₀ (S \ J) (fun x => hs1 (merge J p.1 x)) (fun y => hs2 (merge J p.2 y)) ≥ δ_moo := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpT, hpno⟩
              rcases Finset.mem_product.mp hpT with ⟨hp1, hp2⟩
              have hw1 := hT₁_sub hp1
              have hw2 := hT₂_sub hp2
              have hb1 : ∀ x ∈ cubeOn (S \ J), 0 ≤ hs1 (merge J p.1 x) ∧ hs1 (merge J p.1 x) ≤ 1 := fun x hx =>
                hhs1_b _ (merge_mem_cubeOn_of_mem_cubeOn hJS (hJS.trans (Finset.Subset.refl _) |> fun _ => by
                  rw [mem_cubeOn] at hw1 ⊢; intro i hi; exact hw1 i (fun h => hi (hJS h))) hx)
              have hb2 : ∀ y ∈ cubeOn (S \ J), 0 ≤ hs2 (merge J p.2 y) ∧ hs2 (merge J p.2 y) ≤ 1 := fun y hy =>
                hhs2_b _ (by
                  refine merge_mem_cubeOn_of_mem_cubeOn hJS ?_ hy
                  rw [mem_cubeOn] at hw2 ⊢; intro i hi; exact hw2 i (fun h => hi (hJS h)))
              have hE1 : EGen u₀ (S \ J) (fun x => hs1 (merge J p.1 x)) ≥ ε / 2 := by
                have heq : (fun x => hs1 (merge J p.1 x)) = NGen u₀ (S \ J) η (fun x => f₁ (merge J p.1 x)) := by
                  ext x; exact NGenOutside_merge u₀ J S η f₁ p.1 x
                rw [heq, EGen_NGen]
                exact (Finset.mem_filter.mp hp1).2.le
              have hE2 : EGen u₀ (S \ J) (fun y => hs2 (merge J p.2 y)) ≥ ε / 2 := by
                have heq : (fun y => hs2 (merge J p.2 y)) = NGen u₀ (S \ J) η (fun y => f₂ (merge J p.2 y)) := by
                  ext y; exact NGenOutside_merge u₀ J S η f₂ p.2 y
                rw [heq, EGen_NGen]
                exact (Finset.mem_filter.mp hp2).2.le
              exact hmoo n (S \ J) (fun x => hs1 (merge J p.1 x)) (fun y => hs2 (merge J p.2 y))
                hb1 hb2 hE1 hE2 hpno
            have hgood_sum_le : ∑ p ∈ GoodPairs, wGen u₀ J p.1 p.2 ≤ 3 / 16 := by
              have hsplit_le : δ_moo * (∑ p ∈ GoodPairs, wGen u₀ J p.1 p.2) ≤ edgeGen u₀ S hs1 hs2 := by
                rw [edgeGen_split u₀ hJS, Finset.mul_sum, ← Finset.sum_product']
                calc
                  ∑ p ∈ GoodPairs, δ_moo * wGen u₀ J p.1 p.2
                    ≤ ∑ p ∈ GoodPairs, wGen u₀ J p.1 p.2 *
                        edgeGen u₀ (S \ J) (fun x => hs1 (merge J p.1 x)) (fun y => hs2 (merge J p.2 y)) := by
                      refine Finset.sum_le_sum (fun p hp => ?_)
                      have hw0 : 0 ≤ wGen u₀ J p.1 p.2 :=
                        Finset.prod_nonneg (fun i _ => w₁_nonneg (u₀ i) (p.1 i) (p.2 i))
                      rw [mul_comm δ_moo]
                      exact mul_le_mul_of_nonneg_left (hgood_edge p hp) hw0
                  _ ≤ ∑ p ∈ cubeOn J ×ˢ cubeOn J, wGen u₀ J p.1 p.2 *
                        edgeGen u₀ (S \ J) (fun x => hs1 (merge J p.1 x)) (fun y => hs2 (merge J p.2 y)) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
                      · intro p hp
                        rcases Finset.mem_filter.mp hp with ⟨hpT, _⟩
                        rcases Finset.mem_product.mp hpT with ⟨hp1, hp2⟩
                        exact Finset.mem_product.mpr ⟨hT₁_sub hp1, hT₂_sub hp2⟩
                      · rcases Finset.mem_product.mp hp with ⟨hw1, hw2⟩
                        have hw0 : 0 ≤ wGen u₀ J p.1 p.2 :=
                          Finset.prod_nonneg (fun i _ => w₁_nonneg (u₀ i) (p.1 i) (p.2 i))
                        refine mul_nonneg hw0 (Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy => ?_)))
                        have hwy : 0 ≤ wGen u₀ (S \ J) x y :=
                          Finset.prod_nonneg (fun i _ => w₁_nonneg (u₀ i) (x i) (y i))
                        have hm1 : 0 ≤ hs1 (merge J p.1 x) :=
                          (hhs1_b _ (merge_mem_cubeOn_of_mem_cubeOn hJS (by
                            rw [mem_cubeOn] at hw1 ⊢; intro i hi; exact hw1 i (fun h => hi (hJS h))) hx)).1
                        have hm2 : 0 ≤ hs2 (merge J p.2 y) :=
                          (hhs2_b _ (merge_mem_cubeOn_of_mem_cubeOn hJS (by
                            rw [mem_cubeOn] at hw2 ⊢; intro i hi; exact hw2 i (fun h => hi (hJS h))) hy)).1
                        exact mul_nonneg (mul_nonneg hwy hm1) hm2
              have hprod_le : δ_moo * (∑ p ∈ GoodPairs, wGen u₀ J p.1 p.2) ≤ δ_moo * (3 / 16) := by
                linarith only [hsplit_le, hedge_hs]
              exact (mul_le_mul_iff_right₀ hδ_moo).mp hprod_le
            let BadPairs := (T₁ ×ˢ T₂).filter (fun p =>
              ¬ (∀ i ∈ S \ J, ¬ (InfGen u₀ (S \ J) i (fun x => hs1 (merge J p.1 x)) > τ_moo ∧
                               InfGen u₀ (S \ J) i (fun y => hs2 (merge J p.2 y)) > τ_moo)))
            have hbad_gt : 1 / 4 < ∑ p ∈ BadPairs, wGen u₀ J p.1 p.2 := by
              have hsum_part : (∑ p ∈ GoodPairs, wGen u₀ J p.1 p.2) +
                  (∑ p ∈ BadPairs, wGen u₀ J p.1 p.2) =
                  ∑ w₁ ∈ T₁, ∑ w₂ ∈ T₂, wGen u₀ J w₁ w₂ := by
                rw [← Finset.sum_product']
                exact Finset.sum_filter_add_sum_filter_not (T₁ ×ˢ T₂) _ (fun p => wGen u₀ J p.1 p.2)
              linarith only [hsum_part, hpairs_gt, hgood_sum_le]
            let BadW₁ : Finset (Fin n → Bool) := BadPairs.image Prod.fst
            have hBadW₁_sub : BadW₁ ⊆ cubeOn J := by
              intro w₁ hw1
              rcases Finset.mem_image.mp hw1 with ⟨p, hp, rfl⟩
              exact hT₁_sub (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            have hBadW₁_meas : 1 / 4 < ∑ w₁ ∈ BadW₁, μGen u₀ J w₁ := by
              have hsub : BadPairs ⊆ BadW₁ ×ˢ cubeOn J := by
                intro p hp
                refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩,
                  hT₂_sub (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩
              have hle : ∑ p ∈ BadPairs, wGen u₀ J p.1 p.2 ≤
                  ∑ p ∈ BadW₁ ×ˢ cubeOn J, wGen u₀ J p.1 p.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
                  Finset.prod_nonneg (fun i _ => w₁_nonneg (u₀ i) (p.1 i) (p.2 i)))
              rw [Finset.sum_product'] at hle
              have heq : ∑ w₁ ∈ BadW₁, ∑ w₂ ∈ cubeOn J, wGen u₀ J w₁ w₂ =
                  ∑ w₁ ∈ BadW₁, μGen u₀ J w₁ :=
                Finset.sum_congr rfl (fun w₁ _ => wGen_sum_right_aux u₀ J w₁)
              rw [heq] at hle
              linarith only [hbad_gt, hle]
            have hw1_ex : ∀ w₁ ∈ BadW₁, ∃ i ∈ S \ J,
                InfGen u₀ (S \ J) i (fun x => hs1 (merge J w₁ x)) > τ_moo := by
              intro w₁ hw1
              rcases Finset.mem_image.mp hw1 with ⟨p, hp, rfl⟩
              have hnot := (Finset.mem_filter.mp hp).2
              push Not at hnot
              rcases hnot with ⟨i, hi, hi1, _⟩
              exact ⟨i, hi, hi1⟩
            let K : Finset (Fin n) := BadW₁.attach.image (fun w => Classical.choose (hw1_ex w.1 w.2))
            have hKS_diff : K ⊆ S \ J := by
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨⟨w₁, hw1⟩, _, rfl⟩
              exact (Classical.choose_spec (hw1_ex w₁ hw1)).1
            have hK_card : K.card ≤ 2 ^ J.card := by
              calc
                K.card ≤ BadW₁.attach.card := Finset.card_image_le
                _ = BadW₁.card := Finset.card_attach
                _ ≤ (cubeOn J).card := Finset.card_le_card hBadW₁_sub
                _ = 2 ^ J.card := card_cubeOn_eq_two_pow J
            let J' : Finset (Fin n) := J ∪ K
            have hJJ' : J ⊆ J' := Finset.subset_union_left
            have hJ'S : J' ⊆ S := Finset.union_subset hJS (hKS_diff.trans Finset.sdiff_subset)
            have hJ'_card : J'.card ≤ stepSize^[k + 1] 0 := by
              calc
                J'.card ≤ J.card + K.card := Finset.card_union_le J K
                _ ≤ J.card + 2 ^ J.card := Nat.add_le_add_left hK_card J.card
                _ = stepSize J.card := rfl
                _ ≤ stepSize (stepSize^[k] 0) := hstep_mono hJcard
                _ = stepSize^[k + 1] 0 := (Function.iterate_succ_apply' stepSize k 0).symm
            have hJ'_diff : J' \ J = K := by
              ext i; simp only [J', Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1 | h2, hiJ⟩
                · exact absurd h1 hiJ
                · exact h2
              · intro hiK
                exact ⟨Or.inr hiK, (Finset.mem_sdiff.mp (hKS_diff hiK)).2⟩
            have hPsi_step : c ≤ potPsi S J' f₁ - potPsi S J f₁ := by
              rw [potPsi_diff hJJ' hJ'S f₁, hJ'_diff]
              have hterm_nonneg : ∀ w ∈ cubeOn J,
                  0 ≤ μGen u₀ J w * ∑ T₂ ∈ (S \ J).powerset,
                    ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                      fhat u₀ (S \ J) (fun x => f₁ (merge J w x)) T₂ ^ 2 := by
                intro w _
                refine mul_nonneg (μGen_nonneg u₀ J w) (Finset.sum_nonneg (fun T₂ _ => ?_))
                have hpow : (1 / 2 : ℝ) ^ T₂.card ≤ (1 / 2 : ℝ) ^ (T₂ \ K).card :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card Finset.sdiff_subset)
                exact mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)
              have hdrop : ∑ w₁ ∈ BadW₁, μGen u₀ J w₁ * ∑ T₂ ∈ (S \ J).powerset,
                    ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                      fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 ≤
                  ∑ w ∈ cubeOn J, μGen u₀ J w * ∑ T₂ ∈ (S \ J).powerset,
                    ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                      fhat u₀ (S \ J) (fun x => f₁ (merge J w x)) T₂ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hBadW₁_sub (fun w hw _ => hterm_nonneg w hw)
              have hw1_gain : ∀ w₁ ∈ BadW₁,
                  (1 / 2 : ℝ) ^ d * (τ_moo / 2) ≤
                    ∑ T₂ ∈ (S \ J).powerset,
                      ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                        fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                intro w₁ hw1
                let i := Classical.choose (hw1_ex w₁ hw1)
                have hi_spec := Classical.choose_spec (hw1_ex w₁ hw1)
                have hiK : i ∈ K := Finset.mem_image.mpr ⟨⟨w₁, hw1⟩, Finset.mem_attach _ _, rfl⟩
                have hb_w1 : ∀ x ∈ cubeOn (S \ J), 0 ≤ f₁ (merge J w₁ x) ∧ f₁ (merge J w₁ x) ≤ 1 := by
                  intro x hx
                  have hw1c := hBadW₁_sub hw1
                  exact hf₁ _ (merge_mem_cubeOn_of_mem_cubeOn hJS (by
                    rw [mem_cubeOn] at hw1c ⊢; intro j hj; exact hw1c j (fun h => hj (hJS h))) hx)
                have hinf_eq : InfGen u₀ (S \ J) i (fun x => hs1 (merge J w₁ x)) =
                    InfGen u₀ (S \ J) i (NGen u₀ (S \ J) η (fun x => f₁ (merge J w₁ x))) := by
                  have heq : (fun x => hs1 (merge J w₁ x)) =
                      NGen u₀ (S \ J) η (fun x => f₁ (merge J w₁ x)) := by
                    ext x; exact NGenOutside_merge u₀ J S η f₁ w₁ x
                  rw [heq]
                have htail := InfGen_NGen_deg_tail (S \ J) hη_0 hη_1.le d i (fun x => f₁ (merge J w₁ x)) hb_w1
                have hinf_gt : τ_moo < InfGen u₀ (S \ J) i (NGen u₀ (S \ J) η (fun x => f₁ (merge J w₁ x))) := by
                  rw [← hinf_eq]; exact hi_spec.2
                have hlow_tau : τ_moo / 2 ≤ ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                    fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                  linarith only [htail, hinf_gt, hd_tail]
                have hsub_sum :
                    ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                      (1 / 2 : ℝ) ^ d * fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 ≤
                    ∑ T₂ ∈ (S \ J).powerset,
                      ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                        fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                  calc
                    ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                        (1 / 2 : ℝ) ^ d * fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2
                      ≤ ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                          ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                            fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                          refine Finset.sum_le_sum (fun T₂ hT₂ => ?_)
                          rcases Finset.mem_filter.mp hT₂ with ⟨_, hiT₂, hTd⟩
                          have hcard_pos : 1 ≤ T₂.card := Finset.card_pos.mpr ⟨i, hiT₂⟩
                          have hcard_diff : (T₂ \ K).card ≤ T₂.card - 1 := by
                            have hsub : T₂ \ K ⊆ T₂.erase i := by
                              intro j hj
                              rcases Finset.mem_sdiff.mp hj with ⟨hjT, hjK⟩
                              exact Finset.mem_erase.mpr ⟨fun hji => hjK (hji ▸ hiK), hjT⟩
                            calc
                              (T₂ \ K).card ≤ (T₂.erase i).card := Finset.card_le_card hsub
                              _ = T₂.card - 1 := Finset.card_erase_of_mem hiT₂
                          have hpow1 : (1 / 2 : ℝ) ^ (T₂.card - 1) ≤ (1 / 2 : ℝ) ^ (T₂ \ K).card :=
                            pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_diff
                          have hpow2 : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ T₂.card :=
                            pow_le_pow_of_le_one (by norm_num) (by norm_num) hTd
                          have hid : (1 / 2 : ℝ) ^ (T₂.card - 1) - (1 / 2 : ℝ) ^ T₂.card =
                              (1 / 2 : ℝ) ^ T₂.card := by
                            have hc : T₂.card = (T₂.card - 1) + 1 := (Nat.sub_add_cancel hcard_pos).symm
                            conv_rhs => rw [hc]
                            conv_lhs => rhs; rw [hc]
                            rw [pow_succ]; ring
                          have hcoeff : (1 / 2 : ℝ) ^ d ≤
                              (1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card := by
                            linarith only [hpow1, hpow2, hid]
                          exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
                    _ ≤ ∑ T₂ ∈ (S \ J).powerset,
                          ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                            fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                            (fun T₂ _ _ => ?_)
                          have hpow : (1 / 2 : ℝ) ^ T₂.card ≤ (1 / 2 : ℝ) ^ (T₂ \ K).card :=
                            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card Finset.sdiff_subset)
                          exact mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg _)
                calc
                  (1 / 2 : ℝ) ^ d * (τ_moo / 2)
                    ≤ (1 / 2 : ℝ) ^ d * ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                        fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 :=
                      mul_le_mul_of_nonneg_left hlow_tau (by positivity)
                  _ = ∑ T₂ ∈ (S \ J).powerset with i ∈ T₂ ∧ T₂.card ≤ d,
                        (1 / 2 : ℝ) ^ d * fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 :=
                      Finset.mul_sum _ _ _
                  _ ≤ _ := hsub_sum
              have hmul_sum : (∑ w₁ ∈ BadW₁, μGen u₀ J w₁) * ((1 / 2 : ℝ) ^ d * (τ_moo / 2)) ≤
                  ∑ w₁ ∈ BadW₁, μGen u₀ J w₁ * ∑ T₂ ∈ (S \ J).powerset,
                    ((1 / 2 : ℝ) ^ (T₂ \ K).card - (1 / 2 : ℝ) ^ T₂.card) *
                      fhat u₀ (S \ J) (fun x => f₁ (merge J w₁ x)) T₂ ^ 2 := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum (fun w₁ hw1 =>
                  mul_le_mul_of_nonneg_left (hw1_gain w₁ hw1) (μGen_nonneg u₀ J w₁))
              have hlow_c : c ≤ (∑ w₁ ∈ BadW₁, μGen u₀ J w₁) * ((1 / 2 : ℝ) ^ d * (τ_moo / 2)) := by
                have hpos : 0 ≤ (1 / 2 : ℝ) ^ d * (τ_moo / 2) := by positivity
                calc
                  c = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ d * (τ_moo / 2)) := by dsimp only [c]; ring
                  _ ≤ (∑ w₁ ∈ BadW₁, μGen u₀ J w₁) * ((1 / 2 : ℝ) ^ d * (τ_moo / 2)) :=
                      mul_le_mul_of_nonneg_right hBadW₁_meas.le hpos
              linarith only [hlow_c, hmul_sum, hdrop]
            right
            refine ⟨J', hJ'S, hJ'_card, ?_⟩
            have hcast : ((k + 1 : ℕ) : ℝ) * c = (k : ℝ) * c + c := by push_cast; ring
            linarith only [hcast, hPsi, hPsi_step]
  rcases hiter_loop M_steps with ⟨flip, J, T, hJS, hJcard, hTJ, hTmeas, hres⟩ | ⟨J, _, _, hPsi⟩
  · exact ⟨flip, J, T, hJS, hJcard.trans (Nat.le_succ _), hTJ, hTmeas, hres⟩
  · exfalso
    have h1 : potPsi S J f₁ ≤ 1 := potPsi_le_one S J hf₁
    have hceil : 1 / c ≤ Nat.ceil (1 / c) := Nat.le_ceil _
    have hgt : 1 < (M_steps : ℝ) * c := by
      have hm : (M_steps : ℝ) = (Nat.ceil (1 / c) : ℝ) + 1 := by dsimp only [M_steps]; push_cast; rfl
      rw [hm, add_mul, one_mul]
      have hprod : 1 ≤ (Nat.ceil (1 / c) : ℝ) * c := by
        have hmul := mul_le_mul_of_nonneg_right hceil hc_pos.le
        rwa [div_mul_cancel₀ 1 hc_pos.ne'] at hmul
      linarith only [hprod, hc_pos]
    linarith only [hPsi, h1, hgt]

end BipartiteDFR

end MO471291


/-!
Self-contained Lean 4 module for Friedgut-Regev Sections 3-5 (Swiss Cheese / junta reduction)
on the Kneser cube (muK, wK) using the quadratic potential H2 without logarithms.
-/

namespace SwissPart

open Classical

section CoreDefs

def cubeOn {n : Nat} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, i ∉ S → x i = false)

def setBit {n : Nat} (a : Fin n) (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = a then b else x i

def merge {n : Nat} (S : Finset (Fin n)) (w x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ S then w i else x i

noncomputable def mu1K (b : Bool) : Real :=
  if b then (1 / 4 : Real) else (3 / 4 : Real)

noncomputable def w1K (a b : Bool) : Real :=
  if a then (if b then 0 else (1 / 4 : Real)) else (if b then (1 / 4 : Real) else (1 / 2 : Real))

noncomputable def muK {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : Real :=
  ∏ i ∈ S, mu1K (x i)

noncomputable def wK {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) : Real :=
  ∏ i ∈ S, w1K (x i) (y i)

noncomputable def EK {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Real) : Real :=
  ∑ x ∈ cubeOn S, muK S x * f x

noncomputable def ipK {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real) : Real :=
  ∑ x ∈ cubeOn S, muK S x * f x * g x

noncomputable def edgeK {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real) : Real :=
  ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wK S x y * f x * g y

lemma mem_cubeOn {n : Nat} {S : Finset (Fin n)} {x : Fin n → Bool} :
    x ∈ cubeOn S ↔ ∀ i, i ∉ S → x i = false := by
  simp [cubeOn]

lemma cubeOn_empty {n : Nat} : cubeOn (∅ : Finset (Fin n)) = {(fun _ => false)} := by
  ext x
  simp [mem_cubeOn, funext_iff]

lemma setBit_injOn {n : Nat} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) (b : Bool) :
    Set.InjOn (setBit a b) (cubeOn S : Set (Fin n → Bool)) := by
  intro x hx y hy hxy
  ext i
  by_cases hia : i = a
  · subst hia
    rw [mem_cubeOn.mp hx i ha, mem_cubeOn.mp hy i ha]
  · have := congrFun hxy i
    simpa [setBit, hia] using this

lemma cubeOn_insert {n : Nat} {S : Finset (Fin n)} {a : Fin n} (_ha : a ∉ S) :
    cubeOn (insert a S) =
      Finset.image (setBit a false) (cubeOn S) ∪ Finset.image (setBit a true) (cubeOn S) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, mem_cubeOn]
  constructor
  · intro hx
    by_cases hxa : x a = false
    · left
      refine ⟨setBit a false x, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simp [setBit, hia]
        · simp [setBit, hia, hx i (by simp [Finset.mem_insert, hia, hi])]
      · ext i; by_cases hia : i = a <;> simp [setBit, hia, hxa]
    · right
      have hxat : x a = true := Bool.eq_true_of_not_eq_false hxa
      refine ⟨setBit a false x, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simp [setBit, hia]
        · simp [setBit, hia, hx i (by simp [Finset.mem_insert, hia, hi])]
      · ext i; by_cases hia : i = a <;> simp [setBit, hia, hxat]
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp [setBit, hi.1, hy i hi.2]
    · intro i hi
      simp only [Finset.mem_insert, not_or] at hi
      simp [setBit, hi.1, hy i hi.2]

lemma cubeOn_insert_disjoint {n : Nat} {S : Finset (Fin n)} {a : Fin n} :
    Disjoint (Finset.image (setBit a false) (cubeOn S)) (Finset.image (setBit a true) (cubeOn S)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨y0, _, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨y1, _, h⟩
  have := congrFun h a
  simp [setBit] at this

lemma cubeOn_card {n : Nat} (S : Finset (Fin n)) : (cubeOn S).card = 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [cubeOn_empty]
  | insert a S ha ih =>
    rw [cubeOn_insert ha, Finset.card_union_of_disjoint cubeOn_insert_disjoint,
      Finset.card_image_of_injOn (setBit_injOn ha false),
      Finset.card_image_of_injOn (setBit_injOn ha true),
      Finset.card_insert_of_notMem ha, ih]
    ring

lemma sum_cubeOn_insert {n : Nat} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (F : (Fin n → Bool) → Real) :
    ∑ x ∈ cubeOn (insert a S), F x =
      ∑ x ∈ cubeOn S, (F (setBit a false x) + F (setBit a true x)) := by
  rw [cubeOn_insert ha, Finset.sum_union cubeOn_insert_disjoint,
    Finset.sum_image (fun x hx y hy h => setBit_injOn ha false hx hy h),
    Finset.sum_image (fun x hx y hy h => setBit_injOn ha true hx hy h),
    ← Finset.sum_add_distrib]

lemma mu1K_pos (b : Bool) : 0 < mu1K b := by
  cases b <;> norm_num [mu1K]

lemma mu1K_sum : mu1K false + mu1K true = 1 := by
  norm_num [mu1K]

lemma w1K_nonneg (a b : Bool) : 0 ≤ w1K a b := by
  cases a <;> cases b <;> norm_num [w1K]

lemma w1K_symm (a b : Bool) : w1K a b = w1K b a := by
  cases a <;> cases b <;> norm_num [w1K]

lemma w1K_eq_zero_iff (a b : Bool) : w1K a b = 0 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> norm_num [w1K]

lemma w1K_ge_quarter_of_ne_zero {a b : Bool} (h : w1K a b ≠ 0) : (1 / 4 : Real) ≤ w1K a b := by
  cases a <;> cases b <;> simp_all [w1K]; norm_num

lemma muK_pos {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : 0 < muK S x :=
  Finset.prod_pos (fun _ _ => mu1K_pos _)

lemma muK_nonneg {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : 0 ≤ muK S x :=
  (muK_pos S x).le

lemma wK_nonneg {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) : 0 ≤ wK S x y :=
  Finset.prod_nonneg (fun _ _ => w1K_nonneg _ _)

lemma wK_symm {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) : wK S x y = wK S y x :=
  Finset.prod_congr rfl (fun _ _ => w1K_symm _ _)

lemma wK_eq_zero_iff {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    wK S x y = 0 ↔ ∃ i ∈ S, x i = true ∧ y i = true := by
  unfold wK
  rw [Finset.prod_eq_zero_iff]
  refine exists_congr (fun i => and_congr_right (fun _ => w1K_eq_zero_iff _ _))

lemma wK_ge_pow_quarter_of_pos {n : Nat} (S : Finset (Fin n)) {x y : Fin n → Bool}
    (h : 0 < wK S x y) : (1 / 4 : Real) ^ S.card ≤ wK S x y := by
  have hne : wK S x y ≠ 0 := h.ne'
  unfold wK at hne ⊢
  rw [Finset.prod_ne_zero_iff] at hne
  have hle : ∏ _i ∈ S, (1 / 4 : Real) ≤ ∏ i ∈ S, w1K (x i) (y i) :=
    Finset.prod_le_prod (fun _ _ => by norm_num) (fun i hi => w1K_ge_quarter_of_ne_zero (hne i hi))
  simpa [Finset.prod_const] using hle

lemma muK_insert_setBit {n : Nat} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S)
    (b : Bool) (x : Fin n → Bool) :
    muK (insert a S) (setBit a b x) = mu1K b * muK S x := by
  rw [muK, Finset.prod_insert ha]
  congr 1
  · simp [setBit]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [setBit, hia]

lemma muK_sum_one {n : Nat} (S : Finset (Fin n)) : ∑ x ∈ cubeOn S, muK S x = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cubeOn_empty, muK]
  | insert a S ha ih =>
    rw [sum_cubeOn_insert ha]
    simp_rw [muK_insert_setBit ha]
    have hsum : ∀ x, mu1K false * muK S x + mu1K true * muK S x =
        (mu1K false + mu1K true) * muK S x := fun x => by ring
    simp_rw [hsum, mu1K_sum, one_mul, ih]

lemma EK_one {n : Nat} (S : Finset (Fin n)) : EK S (fun _ => 1) = 1 := by
  simp [EK, muK_sum_one]

lemma EK_const {n : Nat} (S : Finset (Fin n)) (c : Real) : EK S (fun _ => c) = c := by
  simp [EK, ← Finset.sum_mul, muK_sum_one]

lemma EK_add {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real) :
    EK S (fun x => f x + g x) = EK S f + EK S g := by
  simp only [EK, mul_add, Finset.sum_add_distrib]

lemma EK_sub {n : Nat} (S : Finset (Fin n)) (f g : (Fin n → Bool) → Real) :
    EK S (fun x => f x - g x) = EK S f - EK S g := by
  simp only [EK, mul_sub, Finset.sum_sub_distrib]

lemma EK_const_mul {n : Nat} (S : Finset (Fin n)) (c : Real) (f : (Fin n → Bool) → Real) :
    EK S (fun x => c * f x) = c * EK S f := by
  simp only [EK, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma EK_le_EK {n : Nat} (S : Finset (Fin n)) {f g : (Fin n → Bool) → Real}
    (h : ∀ x ∈ cubeOn S, f x ≤ g x) : EK S f ≤ EK S g :=
  Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (muK_nonneg S x))

lemma EK_nonneg {n : Nat} (S : Finset (Fin n)) {f : (Fin n → Bool) → Real}
    (h : ∀ x ∈ cubeOn S, 0 ≤ f x) : 0 ≤ EK S f :=
  Finset.sum_nonneg (fun x hx => mul_nonneg (muK_nonneg S x) (h x hx))

lemma EK_le_const {n : Nat} (S : Finset (Fin n)) {f : (Fin n → Bool) → Real} {c : Real}
    (h : ∀ x ∈ cubeOn S, f x ≤ c) : EK S f ≤ c :=
  (EK_le_EK S h).trans (by rw [EK_const])

lemma sq_EK_le_EK_sq {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Real) :
    (EK S f) ^ 2 ≤ EK S (fun x => f x ^ 2) := by
  set m := EK S f
  have hvar : 0 ≤ EK S (fun x => (f x - m) ^ 2) := EK_nonneg S (fun _ _ => sq_nonneg _)
  have hexp : EK S (fun x => (f x - m) ^ 2) = EK S (fun x => f x ^ 2) - m ^ 2 := by
    have hfun : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m * f x - m ^ 2) := by
      ext x; ring
    rw [hfun, EK_sub, EK_sub, EK_const_mul, EK_const]
    dsimp only [m]
    ring
  linarith

lemma merge_mem_cubeOn {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    {w x : Fin n → Bool} (_hw : w ∈ cubeOn J) (hx : x ∈ cubeOn (S \ J)) :
    merge J w x ∈ cubeOn S := by
  rw [mem_cubeOn] at hx ⊢
  intro i hi
  have hiJ : i ∉ J := fun h => hi (hJS h)
  have hiSJ : i ∉ S \ J := fun h => hi (Finset.mem_sdiff.mp h).1
  simp [merge, hiJ, hx i hiSJ]

lemma sum_cubeOn_split {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (F : (Fin n → Bool) → Real) :
    ∑ z ∈ cubeOn S, F z = ∑ w ∈ cubeOn J, ∑ x ∈ cubeOn (S \ J), F (merge J w x) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => merge J p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hw, hx⟩
    exact merge_mem_cubeOn hJS hw hx
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨hw1, hx1⟩
    rcases Finset.mem_product.mp hp2 with ⟨hw2, hx2⟩
    rw [mem_cubeOn] at hw1 hx1 hw2 hx2
    ext1
    · ext i
      by_cases hiJ : i ∈ J
      · have h := congrFun heq i
        simpa [merge, hiJ] using h
      · rw [hw1 i hiJ, hw2 i hiJ]
    · ext i
      by_cases hiSJ : i ∈ S \ J
      · have hiJ : i ∉ J := (Finset.mem_sdiff.mp hiSJ).2
        have h := congrFun heq i
        simpa [merge, hiJ] using h
      · rw [hx1 i hiSJ, hx2 i hiSJ]
  · intro z hz
    rw [mem_cubeOn] at hz
    let w : Fin n → Bool := fun i => if i ∈ J then z i else false
    let x : Fin n → Bool := fun i => if i ∈ S \ J then z i else false
    refine ⟨(w, x), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_cubeOn]; intro i hi; simp [w, hi]
    · rw [mem_cubeOn]
      intro i hi
      by_cases hiS : i ∈ S
      · have hiJ : i ∈ J := by by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨hiS, h⟩)
        simp [x, hiS, hiJ]
      · simp [x, hiS, hz i hiS]
    · ext i
      by_cases hiJ : i ∈ J
      · simp [merge, w, hiJ]
      · by_cases hiS : i ∈ S
        · simp [merge, x, hiJ, hiS]
        · simp [merge, x, hiJ, hiS, hz i hiS]
  · intro p _; rfl

lemma muK_merge {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S) (w x : Fin n → Bool) :
    muK S (merge J w x) = muK J w * muK (S \ J) x := by
  unfold muK
  have hdisj : Disjoint J (S \ J) := disjoint_sdiff_self_right
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  calc ∏ i ∈ S, mu1K (merge J w x i)
      = ∏ i ∈ J ∪ (S \ J), mu1K (merge J w x i) := by rw [hunion]
    _ = (∏ i ∈ J, mu1K (merge J w x i)) * (∏ i ∈ S \ J, mu1K (merge J w x i)) :=
        Finset.prod_union hdisj
    _ = (∏ i ∈ J, mu1K (w i)) * (∏ i ∈ S \ J, mu1K (x i)) := by
        congr 1
        · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
        · refine Finset.prod_congr rfl (fun i hi => by
            have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
            simp [merge, hiJ])

lemma wK_merge {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S) (w1 w2 x1 x2 : Fin n → Bool) :
    wK S (merge J w1 x1) (merge J w2 x2) = wK J w1 w2 * wK (S \ J) x1 x2 := by
  unfold wK
  have hdisj : Disjoint J (S \ J) := disjoint_sdiff_self_right
  have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
  calc ∏ i ∈ S, w1K (merge J w1 x1 i) (merge J w2 x2 i)
      = ∏ i ∈ J ∪ (S \ J), w1K (merge J w1 x1 i) (merge J w2 x2 i) := by rw [hunion]
    _ = (∏ i ∈ J, w1K (merge J w1 x1 i) (merge J w2 x2 i)) *
          (∏ i ∈ S \ J, w1K (merge J w1 x1 i) (merge J w2 x2 i)) := Finset.prod_union hdisj
    _ = (∏ i ∈ J, w1K (w1 i) (w2 i)) * (∏ i ∈ S \ J, w1K (x1 i) (x2 i)) := by
        congr 1
        · refine Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
        · refine Finset.prod_congr rfl (fun i hi => by
            have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
            simp [merge, hiJ])

lemma EK_split {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (F : (Fin n → Bool) → Real) :
    EK S F = EK J (fun w => EK (S \ J) (fun x => F (merge J w x))) := by
  unfold EK
  rw [sum_cubeOn_split hJS]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [muK_merge hJS]
  ring

lemma edgeK_split {n : Nat} {J S : Finset (Fin n)} (hJS : J ⊆ S)
    (F1 F2 : (Fin n → Bool) → Real) :
    edgeK S F1 F2 =
      ∑ w1 ∈ cubeOn J, ∑ w2 ∈ cubeOn J,
        wK J w1 w2 * edgeK (S \ J) (fun x => F1 (merge J w1 x)) (fun y => F2 (merge J w2 y)) := by
  unfold edgeK
  rw [sum_cubeOn_split hJS]
  refine Finset.sum_congr rfl (fun w1 _ => ?_)
  have hinner : ∀ x ∈ cubeOn (S \ J),
      ∑ z2 ∈ cubeOn S, wK S (merge J w1 x) z2 * F1 (merge J w1 x) * F2 z2 =
      ∑ w2 ∈ cubeOn J, ∑ y ∈ cubeOn (S \ J),
        wK J w1 w2 * (wK (S \ J) x y * F1 (merge J w1 x) * F2 (merge J w2 y)) := by
    intro x _
    rw [sum_cubeOn_split hJS]
    refine Finset.sum_congr rfl (fun w2 _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [wK_merge hJS]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w2 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]

lemma merge_assoc_disjoint {n : Nat} {I J : Finset (Fin n)} (_hIJ : Disjoint I J)
    (x y z : Fin n → Bool) :
    merge I x (merge J y z) = merge (I ∪ J) (merge I x y) z := by
  ext i
  by_cases hiI : i ∈ I
  · simp [merge, hiI]
  · by_cases hiJ : i ∈ J
    · have : i ∈ I ∪ J := Finset.mem_union_right I hiJ
      simp [merge, hiI, hiJ]
    · have : i ∉ I ∪ J := by simp [hiI, hiJ]
      simp [merge, hiI, hiJ]

lemma edgeK_ind_eq_zero_iff {n : Nat} (S : Finset (Fin n)) (W : Finset (Fin n → Bool)) :
    edgeK S (fun x => if x ∈ W then (1 : Real) else 0) (fun x => if x ∈ W then (1 : Real) else 0) = 0 ↔
      ∀ x ∈ W, ∀ y ∈ W, x ∈ cubeOn S → y ∈ cubeOn S → wK S x y = 0 := by
  unfold edgeK
  have hnonneg : ∀ x ∈ cubeOn S, 0 ≤ ∑ y ∈ cubeOn S,
      wK S x y * (if x ∈ W then (1 : Real) else 0) * (if y ∈ W then (1 : Real) else 0) := by
    intro x _
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (mul_nonneg (wK_nonneg S x y) (by positivity))
      (by positivity))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h x hxW y hyW hxS hyS
    have hxsum := h x hxS
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (mul_nonneg (wK_nonneg S x z) (by positivity)) (by positivity))] at hxsum
    have hxy := hxsum y hyS
    simpa [hxW, hyW] using hxy
  · intro h x hxS
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (mul_nonneg (wK_nonneg S x z) (by positivity)) (by positivity))]
    intro y hyS
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · simp [hxW, hyW, h x hxW y hyW hxS hyS]
    · simp [hxW, hyW]
    · simp [hxW, hyW]
    · simp [hxW, hyW]

def BipartiteDFRSpec : Prop :=
  ∀ eps : Real, 0 < eps → eps ≤ 1 / 2 →
    ∃ delta > 0, ∃ r : Nat, 1 ≤ r ∧
    ∀ (n : Nat) (S : Finset (Fin n)) (f1 f2 : (Fin n → Bool) → Real),
      (∀ x ∈ cubeOn S, 0 ≤ f1 x ∧ f1 x ≤ 1) →
      (∀ x ∈ cubeOn S, 0 ≤ f2 x ∧ f2 x ≤ 1) →
      edgeK S f1 f2 ≤ delta →
      ∃ (flip : Bool) (J : Finset (Fin n)) (T : Finset (Fin n → Bool)),
        J ⊆ S ∧ J.card ≤ r ∧ T ⊆ cubeOn J ∧
        (∑ w ∈ cubeOn J, muK J w * (if w ∈ T then (1 : Real) else 0)) ≤ 3 / 4 ∧
        EK J (fun w => (if w ∈ T then (0 : Real) else 1) *
          EK (S \ J) (fun x => (if flip then f2 else f1) (merge J w x))) ≤ eps

end CoreDefs

section Section3MaxMatching

lemma clm_maxmatching {n : Nat} (S : Finset (Fin n)) (g : (Fin n → Bool) → Real)
    (hg : ∀ x ∈ cubeOn S, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ f : (Fin n → Bool) → Real,
      (∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ g x) ∧
      (∀ W ⊆ cubeOn S,
        edgeK S (fun x => if x ∈ W then (1 : Real) else 0)
                (fun x => if x ∈ W then (1 : Real) else 0) = 0 →
        EK S (fun x => (if x ∈ W then (1 : Real) else 0) * f x) ≤ EK S f / 2) ∧
      edgeK S (fun x => if x ∈ (cubeOn S).filter (fun y => f y < g y) then (1 : Real) else 0)
              (fun x => if x ∈ (cubeOn S).filter (fun y => f y < g y) then (1 : Real) else 0) = 0 := by
  let ind : Finset (Fin n → Bool) → (Fin n → Bool) → Real :=
    fun W x => if x ∈ W then (1 : Real) else 0
  let B : Set ((Fin n → Bool) → Real) :=
    Set.pi Set.univ (fun x => if x ∈ cubeOn S then Set.Icc (0 : Real) (g x) else {0})
  let indSet := {W : Finset (Fin n → Bool) // W ⊆ cubeOn S ∧ edgeK S (ind W) (ind W) = 0}
  let C : Set ((Fin n → Bool) → Real) :=
    ⋂ (W : indSet), {f | EK S (fun x => ind W.1 x * f x) ≤ EK S f / 2}
  let F : Set ((Fin n → Bool) → Real) := B ∩ C
  have hB_compact : IsCompact B := by
    refine isCompact_univ_pi (fun x => ?_)
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_singleton
  have hC_closed : IsClosed C := by
    refine isClosed_iInter (fun W => ?_)
    have hcont_lhs : Continuous (fun f : (Fin n → Bool) → Real => EK S (fun x => ind W.1 x * f x)) := by
      unfold EK
      refine continuous_finsetSum _ (fun x _ => ?_)
      exact continuous_const.mul (continuous_const.mul (continuous_apply x))
    have hcont_rhs : Continuous (fun f : (Fin n → Bool) → Real => EK S f / 2) := by
      refine Continuous.div_const ?_ 2
      unfold EK
      exact continuous_finsetSum _ (fun x _ => continuous_const.mul (continuous_apply x))
    exact isClosed_le hcont_lhs hcont_rhs
  have hF_compact : IsCompact F := hB_compact.inter_right hC_closed
  have hF_nonempty : F.Nonempty := by
    refine ⟨fun _ => 0, ⟨fun x _ => ?_, ?_⟩⟩
    · dsimp only
      split_ifs with hx
      · exact ⟨le_rfl, (hg x hx).1⟩
      · rfl
    · rw [Set.mem_iInter]
      intro W
      simp [EK]
  have hEK_cont : ContinuousOn (EK S) F := by
    refine Continuous.continuousOn ?_
    unfold EK
    exact continuous_finsetSum _ (fun x _ => continuous_const.mul (continuous_apply x))
  obtain ⟨f, hfF, hfmax⟩ := hF_compact.exists_isMaxOn hF_nonempty hEK_cont
  have hfB : f ∈ B := hfF.1
  have hfC : f ∈ C := hfF.2
  have hf_bounds : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ g x := by
    intro x hx
    have h := hfB x (Set.mem_univ x)
    simpa [hx] using h
  have hf_match : ∀ W ⊆ cubeOn S, edgeK S (ind W) (ind W) = 0 →
      EK S (fun x => ind W x * f x) ≤ EK S f / 2 := by
    intro W hWS hWind
    have hmem := (Set.mem_iInter.mp hfC) ⟨W, hWS, hWind⟩
    exact hmem
  refine ⟨f, hf_bounds, hf_match, ?_⟩
  let I : Finset (Fin n → Bool) := (cubeOn S).filter (fun y => f y < g y)
  by_contra hI
  have hInot : ¬ (∀ x ∈ I, ∀ y ∈ I, x ∈ cubeOn S → y ∈ cubeOn S → wK S x y = 0) := by
    intro h0
    exact hI ((edgeK_ind_eq_zero_iff S I).mpr h0)
  push Not at hInot
  rcases hInot with ⟨a, haI, b, hbI, haS, hbS, hab_ne⟩
  have hab_pos : 0 < wK S a b := lt_of_le_of_ne (wK_nonneg S a b) (Ne.symm hab_ne)
  have ha_lt : f a < g a := (Finset.mem_filter.mp haI).2
  have hb_lt : f b < g b := (Finset.mem_filter.mp hbI).2
  by_cases hab : a = b
  · rw [hab] at haS ha_lt
    let f' : (Fin n → Bool) → Real := Function.update f b (g b)
    have hf'B : f' ∈ B := by
      intro x _
      by_cases hxb : x = b
      · rw [hxb]
        simp only [f', Function.update_self, hbS, ↓reduceIte, Set.mem_Icc]
        exact ⟨(hg b hbS).1, le_rfl⟩
      · simpa [f', hxb] using hfB x (Set.mem_univ x)
    have hEK_f' : EK S f' = EK S f + muK S b * (g b - f b) := by
      unfold EK
      have hdiff : ∑ x ∈ cubeOn S, muK S x * f' x - ∑ x ∈ cubeOn S, muK S x * f x =
          muK S b * (g b - f b) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ x ∈ cubeOn S, muK S x * f' x - muK S x * f x =
            if x = b then muK S b * (g b - f b) else 0 := by
          intro x _
          by_cases hxb : x = b
          · rw [hxb]; simp [f', mul_sub]
          · simp [f', hxb]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hbS]
      linarith
    have hEK_gt : EK S f < EK S f' := by
      rw [hEK_f']
      have : 0 < muK S b * (g b - f b) := mul_pos (muK_pos S b) (sub_pos.mpr hb_lt)
      linarith
    have hf'C : f' ∈ C := by
      rw [Set.mem_iInter]
      intro W
      have hbW : b ∉ W.1 := by
        intro hbW_mem
        have h0 := (edgeK_ind_eq_zero_iff S W.1).mp W.2.2 b hbW_mem b hbW_mem hbS hbS
        rw [hab] at hab_pos
        linarith
      have hleft : EK S (fun x => ind W.1 x * f' x) = EK S (fun x => ind W.1 x * f x) := by
        unfold EK
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hxb : x = b
        · rw [hxb]; simp [ind, hbW]
        · simp [f', hxb]
      show EK S (fun x => ind W.1 x * f' x) ≤ EK S f' / 2
      rw [hleft]
      exact (hf_match W.1 W.2.1 W.2.2).trans (by linarith)
    have hf'max : EK S f' ≤ EK S f := hfmax ⟨hf'B, hf'C⟩
    linarith
  · let delta : Real := min (muK S a * (g a - f a)) (muK S b * (g b - f b))
    have hdelta_pos : 0 < delta := lt_min (mul_pos (muK_pos S a) (sub_pos.mpr ha_lt))
      (mul_pos (muK_pos S b) (sub_pos.mpr hb_lt))
    let f' : (Fin n → Bool) → Real :=
      fun x => if x = a then f a + delta / muK S a else if x = b then f b + delta / muK S b else f x
    have hf'B : f' ∈ B := by
      intro x _
      by_cases hxa : x = a
      · rw [hxa]
        simp only [f', ↓reduceIte, haS, Set.mem_Icc]
        have hle1 : delta / muK S a ≤ g a - f a := by
          rw [div_le_iff₀ (muK_pos S a)]
          exact (min_le_left _ _).trans (by ring_nf; rfl)
        exact ⟨by linarith [(hf_bounds a haS).1, div_nonneg hdelta_pos.le (muK_nonneg S a)],
               by linarith⟩
      · by_cases hxb : x = b
        · rw [hxb]
          simp only [f', Ne.symm hab, ↓reduceIte, hbS, Set.mem_Icc]
          have hle2 : delta / muK S b ≤ g b - f b := by
            rw [div_le_iff₀ (muK_pos S b)]
            exact (min_le_right _ _).trans (by ring_nf; rfl)
          exact ⟨by linarith [(hf_bounds b hbS).1, div_nonneg hdelta_pos.le (muK_nonneg S b)],
                 by linarith⟩
        · simpa [f', hxa, hxb] using hfB x (Set.mem_univ x)
    have hEK_f' : EK S f' = EK S f + 2 * delta := by
      unfold EK
      have hdiff : ∑ x ∈ cubeOn S, muK S x * f' x - ∑ x ∈ cubeOn S, muK S x * f x = 2 * delta := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ x ∈ cubeOn S, muK S x * f' x - muK S x * f x =
            (if x = a then delta else 0) + (if x = b then delta else 0) := by
          intro x _
          by_cases hxa : x = a
          · rw [hxa]
            have hmu := (muK_pos S a).ne'
            simp only [f', ↓reduceIte, hab]
            field_simp [hmu]
            ring
          · by_cases hxb : x = b
            · rw [hxb]
              have hmu := (muK_pos S b).ne'
              simp only [f', Ne.symm hab, ↓reduceIte]
              field_simp [hmu]
              ring
            · simp [f', hxa, hxb]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos haS, if_pos hbS]
        ring
      linarith
    have hf'C : f' ∈ C := by
      rw [Set.mem_iInter]
      intro W
      have hnotboth : ¬ (a ∈ W.1 ∧ b ∈ W.1) := by
        rintro ⟨haW, hbW⟩
        have h0 := (edgeK_ind_eq_zero_iff S W.1).mp W.2.2 a haW b hbW haS hbS
        linarith
      have hdiff : EK S (fun x => ind W.1 x * f' x) - EK S (fun x => ind W.1 x * f x) ≤ delta := by
        unfold EK
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ x ∈ cubeOn S,
            muK S x * (ind W.1 x * f' x) - muK S x * (ind W.1 x * f x) =
            (if x = a ∧ a ∈ W.1 then delta else 0) + (if x = b ∧ b ∈ W.1 then delta else 0) := by
          intro x _
          by_cases hxa : x = a
          · rw [hxa]
            have hmu := (muK_pos S a).ne'
            by_cases haW : a ∈ W.1
            · simp only [f', ind, haW, ↓reduceIte, hab, true_and, false_and]
              field_simp [hmu]; ring
            · simp only [f', ind, haW, ↓reduceIte, hab, true_and, false_and]
              ring
          · by_cases hxb : x = b
            · rw [hxb]
              have hmu := (muK_pos S b).ne'
              by_cases hbW : b ∈ W.1
              · simp only [f', ind, hbW, ↓reduceIte, Ne.symm hab, true_and, false_and]
                field_simp [hmu]; ring
              · simp only [f', ind, hbW, ↓reduceIte, Ne.symm hab, true_and, false_and]
                ring
            · simp [f', hxa, hxb]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        by_cases haW : a ∈ W.1
        · have hbW : b ∉ W.1 := fun hbW => hnotboth ⟨haW, hbW⟩
          have h1 : ∑ x ∈ cubeOn S, (if x = a ∧ a ∈ W.1 then delta else 0) = delta := by
            simp [haW, haS]
          have h2 : ∑ x ∈ cubeOn S, (if x = b ∧ b ∈ W.1 then delta else 0) = 0 := by
            simp [hbW]
          linarith
        · have h1 : ∑ x ∈ cubeOn S, (if x = a ∧ a ∈ W.1 then delta else 0) = 0 := by
            simp [haW]
          by_cases hbW : b ∈ W.1
          · have h2 : ∑ x ∈ cubeOn S, (if x = b ∧ b ∈ W.1 then delta else 0) = delta := by
              simp [hbW, hbS]
            linarith
          · have h2 : ∑ x ∈ cubeOn S, (if x = b ∧ b ∈ W.1 then delta else 0) = 0 := by
              simp [hbW]
            linarith
      have hmatchW := hf_match W.1 W.2.1 W.2.2
      show EK S (fun x => ind W.1 x * f' x) ≤ EK S f' / 2
      rw [hEK_f']
      linarith
    have hf'max : EK S f' ≤ EK S f := hfmax ⟨hf'B, hf'C⟩
    linarith

end Section3MaxMatching

section Section4QuadraticPotential

def gammaStep (r l : Nat) : Nat := l + r * 2 ^ l

noncomputable def kBound (eps : Real) (r : Nat) : Nat :=
  (gammaStep r)^[Nat.ceil (192 / eps ^ 2)] 0

noncomputable def H2 {n : Nat} (S I : Finset (Fin n)) (f : (Fin n → Bool) → Real) : Real :=
  EK I (fun w => (EK (S \ I) (fun z => f (merge I w z))) ^ 2)

lemma H2_bounds {n : Nat} {S I : Finset (Fin n)} (hIS : I ⊆ S) (f : (Fin n → Bool) → Real)
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ H2 S I f ∧ H2 S I f ≤ 1 := by
  unfold H2
  refine ⟨EK_nonneg I (fun _ _ => sq_nonneg _), EK_le_const I (fun w hw => ?_)⟩
  have h1 : 0 ≤ EK (S \ I) (fun z => f (merge I w z)) :=
    EK_nonneg (S \ I) (fun z hz => (hf _ (merge_mem_cubeOn hIS hw hz)).1)
  have h2 : EK (S \ I) (fun z => f (merge I w z)) ≤ 1 :=
    EK_le_const (S \ I) (fun z hz => (hf _ (merge_mem_cubeOn hIS hw hz)).2)
  nlinarith

private lemma H2_step_pointwise {n : Nat} (J : Finset (Fin n)) (T : Finset (Fin n → Bool))
    (g : (Fin n → Bool) → Real) (_hg0 : ∀ y ∈ cubeOn J, 0 ≤ g y)
    {alpha : Real} (halpha : 0 < alpha)
    (hT : EK J (fun y => if y ∈ T then (1 : Real) else 0) ≤ 3 / 4)
    (hw : alpha / 4 ≤ EK J g)
    (hTc : EK J (fun y => (if y ∈ T then (0 : Real) else 1) * g y) ≤
      (alpha / 8) * EK J (fun y => if y ∈ T then (0 : Real) else 1)) :
    (EK J g) ^ 2 + (1 / 12 : Real) * (EK J g) ^ 2 ≤ EK J (fun y => g y ^ 2) := by
  let w := EK J g
  let lam := EK J (fun y => if y ∈ T then (0 : Real) else 1)
  let S0 := EK J (fun y => (if y ∈ T then (1 : Real) else 0) * g y)
  let S1 := EK J (fun y => (if y ∈ T then (0 : Real) else 1) * g y)
  let Q0 := EK J (fun y => (if y ∈ T then (1 : Real) else 0) * g y ^ 2)
  let Q1 := EK J (fun y => (if y ∈ T then (0 : Real) else 1) * g y ^ 2)
  have hlam_sum : EK J (fun y => if y ∈ T then (1 : Real) else 0) + lam = 1 := by
    rw [← EK_add]
    have hfun : (fun y => (if y ∈ T then (1 : Real) else 0) + (if y ∈ T then (0 : Real) else 1)) =
        fun _ => (1 : Real) := by
      ext y; split_ifs <;> ring
    rw [hfun, EK_one]
  have hlam_ge : 1 / 4 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_le_one : lam ≤ 1 := EK_le_const J (fun y _ => by split_ifs <;> norm_num)
  have hS_sum : S0 + S1 = w := by
    dsimp only [S0, S1, w]
    rw [← EK_add]
    refine congrArg (EK J) ?_
    ext y; split_ifs <;> ring
  have hQ_sum : Q0 + Q1 = EK J (fun y => g y ^ 2) := by
    dsimp only [Q0, Q1]
    rw [← EK_add]
    refine congrArg (EK J) ?_
    ext y; split_ifs <;> ring
  have h1m_pos : 0 < 1 - lam := by
    by_contra hle
    push Not at hle
    have hlam1 : lam = 1 := le_antisymm hlam_le_one (by linarith)
    have hT0 : EK J (fun y => if y ∈ T then (1 : Real) else 0) = 0 := by linarith
    have hS0_zero : S0 = 0 := by
      have h0 : ∀ y ∈ cubeOn J, y ∉ T := by
        intro y hy hyT
        have hsum0 : ∑ z ∈ cubeOn J, muK J z * (if z ∈ T then (1 : Real) else 0) = 0 := hT0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
          mul_nonneg (muK_nonneg J z) (by split_ifs <;> norm_num))] at hsum0
        have hmu0 := hsum0 y hy
        simp only [hyT, ↓reduceIte, mul_one] at hmu0
        exact (muK_pos J y).ne' hmu0
      dsimp only [S0]
      unfold EK
      refine Finset.sum_eq_zero (fun y hy => ?_)
      simp [h0 y hy]
    have hw_eq : w = S1 := by linarith
    have hS1_le : S1 ≤ alpha / 8 := by nlinarith
    linarith
  have hCS1 : S1 ^ 2 ≤ lam * Q1 := by
    have hvar : 0 ≤ EK J (fun y => (if y ∈ T then (0 : Real) else 1) * (lam * g y - S1) ^ 2) :=
      EK_nonneg J (fun y _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
    have hexp : EK J (fun y => (if y ∈ T then (0 : Real) else 1) * (lam * g y - S1) ^ 2) =
        lam * (lam * Q1 - S1 ^ 2) := by
      have hfun : (fun y => (if y ∈ T then (0 : Real) else 1) * (lam * g y - S1) ^ 2) =
          fun y => lam ^ 2 * ((if y ∈ T then (0 : Real) else 1) * g y ^ 2) -
            (2 * lam * S1 * ((if y ∈ T then (0 : Real) else 1) * g y) -
             S1 ^ 2 * (if y ∈ T then (0 : Real) else 1)) := by
        ext y; split_ifs <;> ring
      rw [hfun, EK_sub, EK_sub, EK_const_mul, EK_const_mul, EK_const_mul]
      dsimp only [Q1, S1, lam]
      ring
    nlinarith
  have hCS0 : S0 ^ 2 ≤ (1 - lam) * Q0 := by
    have hvar : 0 ≤ EK J (fun y => (if y ∈ T then (1 : Real) else 0) * ((1 - lam) * g y - S0) ^ 2) :=
      EK_nonneg J (fun y _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
    have hexp : EK J (fun y => (if y ∈ T then (1 : Real) else 0) * ((1 - lam) * g y - S0) ^ 2) =
        (1 - lam) * ((1 - lam) * Q0 - S0 ^ 2) := by
      have hfun : (fun y => (if y ∈ T then (1 : Real) else 0) * ((1 - lam) * g y - S0) ^ 2) =
          fun y => (1 - lam) ^ 2 * ((if y ∈ T then (1 : Real) else 0) * g y ^ 2) -
            (2 * (1 - lam) * S0 * ((if y ∈ T then (1 : Real) else 0) * g y) -
             S0 ^ 2 * (if y ∈ T then (1 : Real) else 0)) := by
        ext y; split_ifs <;> ring
      rw [hfun, EK_sub, EK_sub, EK_const_mul, EK_const_mul, EK_const_mul]
      have h1m : EK J (fun y => if y ∈ T then (1 : Real) else 0) = 1 - lam := by linarith
      rw [h1m]
      dsimp only [Q0, S0]
      ring
    nlinarith
  have hmul_Q : lam * (1 - lam) * (Q0 + Q1) ≥ lam * (1 - lam) * w ^ 2 + (S1 - lam * w) ^ 2 := by
    have hid : (1 - lam) * S1 ^ 2 + lam * S0 ^ 2 = lam * (1 - lam) * w ^ 2 + (S1 - lam * w) ^ 2 := by
      have hS0 : S0 = w - S1 := by linarith
      rw [hS0]; ring
    nlinarith
  have hdiff_gap : lam * w / 2 ≤ lam * w - S1 := by
    have h1 : S1 ≤ (alpha / 8) * lam := hTc
    have h2 : alpha / 8 ≤ w / 2 := by linarith
    nlinarith
  have hsq_gap : lam ^ 2 * w ^ 2 / 4 ≤ (S1 - lam * w) ^ 2 := by
    have hnonneg : 0 ≤ lam * w / 2 := by nlinarith
    have hsq := sq_le_sq' (by linarith) hdiff_gap
    calc lam ^ 2 * w ^ 2 / 4 = (lam * w / 2) ^ 2 := by ring
      _ ≤ (lam * w - S1) ^ 2 := hsq
      _ = (S1 - lam * w) ^ 2 := by ring
  have hratio : 1 / 3 * (lam * (1 - lam)) ≤ lam ^ 2 := by
    have h1m_le : 1 - lam ≤ 3 / 4 := by linarith
    nlinarith
  have hfinal : lam * (1 - lam) * (w ^ 2 + (1 / 12 : Real) * w ^ 2) ≤ lam * (1 - lam) * (Q0 + Q1) := by
    have h1 : lam * (1 - lam) * ((1 / 12 : Real) * w ^ 2) ≤ lam ^ 2 * w ^ 2 / 4 := by
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      nlinarith
    linarith
  have hdenom : 0 < lam * (1 - lam) := mul_pos hlam_pos h1m_pos
  have hcancel : w ^ 2 + (1 / 12 : Real) * w ^ 2 ≤ Q0 + Q1 :=
    (mul_le_mul_iff_right₀ hdenom).mp (by nlinarith)
  rw [← hQ_sum]
  exact hcancel

lemma H2_step {n : Nat} {S I : Finset (Fin n)} (hIS : I ⊆ S) (f : (Fin n → Bool) → Real)
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1)
    {eps : Real} (heps : 0 < eps) {r : Nat}
    (S_bad : Finset (Fin n → Bool)) (hSbad_sub : S_bad ⊆ cubeOn I)
    (hcorr : eps / 2 ≤ EK I (fun x => (if x ∈ S_bad then (1 : Real) else 0) *
      EK (S \ I) (fun z => f (merge I x z))))
    (href : ∀ x ∈ S_bad, ∃ J_x ⊆ S \ I, J_x.card ≤ r ∧ ∃ T_x ⊆ cubeOn J_x,
      EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) ≤ 3 / 4 ∧
      EK J_x (fun y => (if y ∈ T_x then (0 : Real) else 1) *
        EK ((S \ I) \ J_x) (fun z => f (merge I x (merge J_x y z)))) ≤
        (eps / 8) * EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1)) :
    ∃ I' : Finset (Fin n), I ⊆ I' ∧ I' ⊆ S ∧ I'.card ≤ gammaStep r I.card ∧
      H2 S I f + eps ^ 2 / 192 ≤ H2 S I' f := by
  let w : (Fin n → Bool) → Real := fun x => EK (S \ I) (fun z => f (merge I x z))
  let S' : Finset (Fin n → Bool) := S_bad.filter (fun x => eps / 4 ≤ w x)
  have hS'_sub : S' ⊆ cubeOn I := (Finset.filter_subset _ _).trans hSbad_sub
  have htiny : EK I (fun x => (if x ∈ S_bad \ S' then (1 : Real) else 0) * w x) ≤ eps / 4 := by
    have hle : ∀ x ∈ cubeOn I, (if x ∈ S_bad \ S' then (1 : Real) else 0) * w x ≤ eps / 4 := by
      intro x hx
      by_cases hx_in : x ∈ S_bad \ S'
      · have hxbad : x ∈ S_bad := (Finset.mem_sdiff.mp hx_in).1
        have hxnS' : x ∉ S' := (Finset.mem_sdiff.mp hx_in).2
        have hlt : w x < eps / 4 := by
          by_contra hge
          push Not at hge
          exact hxnS' (Finset.mem_filter.mpr ⟨hxbad, hge⟩)
        simpa [hx_in] using hlt.le
      · simp only [hx_in, ↓reduceIte, zero_mul]
        linarith
    exact EK_le_const I hle
  have hS'_corr : eps / 4 ≤ EK I (fun x => (if x ∈ S' then (1 : Real) else 0) * w x) := by
    have hsplit : EK I (fun x => (if x ∈ S_bad then (1 : Real) else 0) * w x) =
        EK I (fun x => (if x ∈ S' then (1 : Real) else 0) * w x) +
        EK I (fun x => (if x ∈ S_bad \ S' then (1 : Real) else 0) * w x) := by
      rw [← EK_add]
      refine congrArg (EK I) ?_
      ext x
      by_cases h1 : x ∈ S_bad <;> by_cases h2 : x ∈ S'
      · simp [h1, h2]
      · simp [h1, h2]
      · have : x ∉ S' := fun h => h1 (Finset.mem_filter.mp h).1
        contradiction
      · simp [h1, h2]
    linarith
  have hchoose_fn : ∀ x, ∃ J_x : Finset (Fin n), ∃ T_x : Finset (Fin n → Bool),
      x ∈ S' → (J_x ⊆ S \ I ∧ J_x.card ≤ r ∧ T_x ⊆ cubeOn J_x ∧
        EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) ≤ 3 / 4 ∧
        EK J_x (fun y => (if y ∈ T_x then (0 : Real) else 1) *
          EK ((S \ I) \ J_x) (fun z => f (merge I x (merge J_x y z)))) ≤
          (eps / 8) * EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1)) := by
    intro x
    by_cases hx : x ∈ S'
    · rcases href x (Finset.mem_filter.mp hx).1 with ⟨J_x, h1, h2, T_x, h3, h4, h5⟩
      exact ⟨J_x, T_x, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hx⟩
  choose J_fn T_fn hprop using hchoose_fn
  let K : Finset (Fin n) := S'.biUnion J_fn
  let I' : Finset (Fin n) := I ∪ K
  have hK_sub : K ⊆ S \ I := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨x, hx, hiJ⟩
    exact (hprop x hx).1 hiJ
  have hI_sub_I' : I ⊆ I' := Finset.subset_union_left
  have hI'_sub_S : I' ⊆ S := by
    refine Finset.union_subset hIS ?_
    exact hK_sub.trans Finset.sdiff_subset
  have hdisj_IK : Disjoint I K := disjoint_sdiff_self_right.mono_right hK_sub
  have hI'_sdiff : I' \ I = K := by
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdisj_IK.symm]
  have hS_sdiff_I' : S \ I' = (S \ I) \ K := by
    ext i; simp only [I', Finset.mem_sdiff, Finset.mem_union]; tauto
  have hK_card : K.card ≤ r * 2 ^ I.card := by
    calc K.card
        ≤ ∑ x ∈ S', (J_fn x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S', r := Finset.sum_le_sum (fun x hx => (hprop x hx).2.1)
      _ = S'.card * r := by simp
      _ ≤ (cubeOn I).card * r := Nat.mul_le_mul_right r (Finset.card_le_card hS'_sub)
      _ = r * 2 ^ I.card := by rw [cubeOn_card]; ring
  have hI'_card : I'.card ≤ gammaStep r I.card := by
    unfold gammaStep
    exact (Finset.card_union_le I K).trans (Nat.add_le_add_left hK_card I.card)
  have hpoint : ∀ x ∈ cubeOn I,
      w x ^ 2 + (if x ∈ S' then (1 / 12 : Real) * w x ^ 2 else 0) ≤
      EK K (fun y => (EK (S \ I') (fun z => f (merge I' (merge I x y) z))) ^ 2) := by
    intro x hx
    let F : (Fin n → Bool) → Real := fun y => EK (S \ I') (fun z => f (merge I' (merge I x y) z))
    have hF_sum : EK K F = w x := by
      dsimp only [F, w]
      rw [EK_split hK_sub]
      refine congrArg (EK K) ?_
      ext y
      rw [← hS_sdiff_I']
      refine congrArg (EK (S \ I')) ?_
      ext z
      rw [merge_assoc_disjoint hdisj_IK x y z]
    by_cases hxS' : x ∈ S'
    · let Jx := J_fn x
      let Tx := T_fn x
      have hJx_sub_K : Jx ⊆ K := Finset.subset_biUnion_of_mem J_fn hxS'
      have hJx_sub_SI : Jx ⊆ S \ I := (hprop x hxS').1
      have hdisj_JxK : Disjoint Jx (K \ Jx) := disjoint_sdiff_self_right
      have hKJx_sub : K \ Jx ⊆ (S \ I) \ Jx := Finset.sdiff_subset_sdiff hK_sub Finset.Subset.rfl
      have hSIJx_sdiff : ((S \ I) \ Jx) \ (K \ Jx) = S \ I' := by
        ext i
        have hJK : i ∈ Jx → i ∈ K := fun h => hJx_sub_K h
        simp only [Finset.mem_sdiff, I', Finset.mem_union]
        tauto
      let gx : (Fin n → Bool) → Real := fun u =>
        EK ((S \ I) \ Jx) (fun z => f (merge I x (merge Jx u z)))
      have hgx_split : ∀ u, gx u = EK (K \ Jx) (fun v => F (merge Jx u v)) := by
        intro u
        dsimp only [gx, F]
        rw [EK_split hKJx_sub, hSIJx_sdiff]
        refine congrArg (EK (K \ Jx)) ?_
        ext v
        refine congrArg (EK (S \ I')) ?_
        ext z
        rw [merge_assoc_disjoint hdisj_JxK u v z, Finset.union_sdiff_of_subset hJx_sub_K,
          merge_assoc_disjoint hdisj_IK]
      have hgx_sq_le : EK Jx (fun u => gx u ^ 2) ≤ EK K (fun y => F y ^ 2) := by
        rw [EK_split hJx_sub_K]
        refine EK_le_EK Jx (fun u _ => ?_)
        rw [hgx_split u]
        exact sq_EK_le_EK_sq (K \ Jx) (fun v => F (merge Jx u v))
      have hgx_nonneg : ∀ u ∈ cubeOn Jx, 0 ≤ gx u := by
        intro u hu
        exact EK_nonneg ((S \ I) \ Jx) (fun z hz =>
          (hf _ (merge_mem_cubeOn hIS hx (merge_mem_cubeOn hJx_sub_SI hu hz))).1)
      have hgx_mean : EK Jx gx = w x := by
        dsimp only [gx, w]
        exact (EK_split hJx_sub_SI (fun u => f (merge I x u))).symm
      have hw_ge : eps / 4 ≤ EK Jx gx := by
        rw [hgx_mean]
        exact (Finset.mem_filter.mp hxS').2
      have hstep_pt := H2_step_pointwise Jx Tx gx hgx_nonneg heps
        (hprop x hxS').2.2.2.1 hw_ge (hprop x hxS').2.2.2.2
      rw [hgx_mean] at hstep_pt
      simp only [hxS', ↓reduceIte]
      exact hstep_pt.trans hgx_sq_le
    · simp only [hxS', ↓reduceIte, add_zero]
      rw [← hF_sum]
      exact sq_EK_le_EK_sq K F
  have hH2_I' : H2 S I' f =
      EK I (fun x => EK K (fun y => (EK (S \ I') (fun z => f (merge I' (merge I x y) z))) ^ 2)) := by
    unfold H2
    rw [EK_split hI_sub_I', hI'_sdiff]
  have hsum : H2 S I f + (1 / 12 : Real) * EK I (fun x => (if x ∈ S' then (1 : Real) else 0) * w x ^ 2) ≤
      H2 S I' f := by
    rw [hH2_I']
    have hrewrite : H2 S I f + (1 / 12 : Real) * EK I (fun x => (if x ∈ S' then (1 : Real) else 0) * w x ^ 2) =
        EK I (fun x => w x ^ 2 + (if x ∈ S' then (1 / 12 : Real) else 0) * w x ^ 2) := by
      unfold H2
      rw [← EK_const_mul, ← EK_add]
      refine congrArg (EK I) ?_
      ext x
      dsimp only [w]
      split_ifs <;> ring
    rw [hrewrite]
    refine EK_le_EK I (fun x hx => ?_)
    have hp := hpoint x hx
    split_ifs at hp ⊢ <;> linarith
  have hcs : eps ^ 2 / 16 ≤ EK I (fun x => (if x ∈ S' then (1 : Real) else 0) * w x ^ 2) := by
    let Z : (Fin n → Bool) → Real := fun x => (if x ∈ S' then (1 : Real) else 0) * w x
    have hZ_sq : (fun x => Z x ^ 2) = fun x => (if x ∈ S' then (1 : Real) else 0) * w x ^ 2 := by
      ext x; dsimp only [Z]; split_ifs <;> ring
    have hcs1 := sq_EK_le_EK_sq I Z
    rw [hZ_sq] at hcs1
    have hZ_ge : eps / 4 ≤ EK I Z := hS'_corr
    have hsq_ge : eps ^ 2 / 16 ≤ (EK I Z) ^ 2 := by
      have h1 : 0 ≤ eps / 4 := by linarith
      nlinarith
    exact hsq_ge.trans hcs1
  refine ⟨I', hI_sub_I', hI'_sub_S, hI'_card, ?_⟩
  linarith

def Refinable {n : Nat} (S I : Finset (Fin n)) (f : (Fin n → Bool) → Real)
    (eps : Real) (r : Nat) : Prop :=
  ∃ S_bad : Finset (Fin n → Bool), S_bad ⊆ cubeOn I ∧
    eps / 2 ≤ EK I (fun x => (if x ∈ S_bad then (1 : Real) else 0) *
      EK (S \ I) (fun z => f (merge I x z))) ∧
    ∀ x ∈ S_bad, ∃ J_x ⊆ S \ I, J_x.card ≤ r ∧ ∃ T_x ⊆ cubeOn J_x,
      EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) ≤ 3 / 4 ∧
      EK J_x (fun y => (if y ∈ T_x then (0 : Real) else 1) *
        EK ((S \ I) \ J_x) (fun z => f (merge I x (merge J_x y z)))) ≤
        (eps / 8) * EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1)

private lemma gammaStep_mono (r : Nat) : Monotone (gammaStep r) := by
  intro a b hab
  unfold gammaStep
  exact Nat.add_le_add hab (Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by norm_num) hab))

private lemma le_gammaStep (r l : Nat) : l ≤ gammaStep r l :=
  Nat.le_add_right l _

private lemma iterate_gammaStep_mono (r m : Nat) : Monotone ((gammaStep r)^[m]) := by
  induction m with
  | zero => exact monotone_id
  | succ k ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gammaStep_mono r (ih hab)

private lemma le_iterate_gammaStep (r m l : Nat) : l ≤ (gammaStep r)^[m] l := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_gammaStep r _)

theorem lem_shatteringsuffices {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Real)
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1)
    {eps : Real} (heps : 0 < eps) {r : Nat} (_hr : 1 ≤ r) :
    ∃ I ⊆ S, I.card ≤ kBound eps r ∧ ¬ Refinable S I f eps r := by
  have hloop : ∀ (m : Nat) (I0 : Finset (Fin n)), I0 ⊆ S →
      ∃ I ⊆ S, I.card ≤ (gammaStep r)^[m] I0.card ∧
        (¬ Refinable S I f eps r ∨ H2 S I0 f + (m : Real) * (eps ^ 2 / 192) ≤ H2 S I f) := by
    intro m
    induction m with
    | zero =>
      intro I0 hI0
      exact ⟨I0, hI0, le_rfl, Or.inr (by simp)⟩
    | succ k ih =>
      intro I0 hI0
      by_cases href : Refinable S I0 f eps r
      · rcases href with ⟨S_bad, hSbad_sub, hcorr, href_all⟩
        rcases H2_step hI0 f hf heps S_bad hSbad_sub hcorr href_all with
          ⟨I1, _hI0I1, hI1S, hI1card, hH2_inc⟩
        rcases ih I1 hI1S with ⟨I, hIS, hIcard, hor⟩
        refine ⟨I, hIS, ?_, ?_⟩
        · calc I.card
              ≤ (gammaStep r)^[k] I1.card := hIcard
            _ ≤ (gammaStep r)^[k] (gammaStep r I0.card) := iterate_gammaStep_mono r k hI1card
            _ = (gammaStep r)^[k + 1] I0.card := (Function.iterate_succ_apply (gammaStep r) k I0.card).symm
        · rcases hor with hnot | hinc
          · exact Or.inl hnot
          · right
            have hcast : ((k + 1 : Nat) : Real) = (k : Real) + 1 := by push_cast; ring
            rw [hcast]
            linarith
      · exact ⟨I0, hI0, le_iterate_gammaStep r (k + 1) I0.card, Or.inl href⟩
  let m : Nat := Nat.ceil (192 / eps ^ 2)
  rcases hloop m ∅ (Finset.empty_subset S) with ⟨I, hIS, hIcard, hor⟩
  have hIcard' : I.card ≤ kBound eps r := by simpa [kBound, m] using hIcard
  refine ⟨I, hIS, hIcard', ?_⟩
  rcases hor with hnot | hinc
  · exact hnot
  · intro href
    rcases href with ⟨S_bad, hSbad_sub, hcorr, href_all⟩
    rcases H2_step hIS f hf heps S_bad hSbad_sub hcorr href_all with
      ⟨I', _hII', hI'S, _hI'card, hH2_inc⟩
    have hceil : 192 / eps ^ 2 ≤ (m : Real) := Nat.le_ceil _
    have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hprod : 1 ≤ (m : Real) * (eps ^ 2 / 192) := by
      have := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ eps ^ 2 / 192)
      calc (1 : Real) = (192 / eps ^ 2) * (eps ^ 2 / 192) := by field_simp [heps2.ne']
        _ ≤ (m : Real) * (eps ^ 2 / 192) := this
    have h0 : 0 ≤ H2 S ∅ f := (H2_bounds (Finset.empty_subset S) f hf).1
    have h1 : H2 S I' f ≤ 1 := (H2_bounds hI'S f hf).2
    linarith

lemma lem_shatteringsuffices_unnorm {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Real)
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1)
    {eps : Real} (heps : 0 < eps) {r : Nat} (hr : 1 ≤ r) :
    ∃ I ⊆ S, I.card ≤ kBound eps r ∧
      ¬ (∃ S_bad : Finset (Fin n → Bool), S_bad ⊆ cubeOn I ∧
          eps / 2 ≤ EK I (fun x => (if x ∈ S_bad then (1 : Real) else 0) *
            EK (S \ I) (fun z => f (merge I x z))) ∧
          ∀ x ∈ S_bad, ∃ J_x ⊆ S \ I, J_x.card ≤ r ∧ ∃ T_x ⊆ cubeOn J_x,
            EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) ≤ 3 / 4 ∧
            EK J_x (fun y => (if y ∈ T_x then (0 : Real) else 1) *
              EK ((S \ I) \ J_x) (fun z => f (merge I x (merge J_x y z)))) ≤ eps / 32) := by
  rcases lem_shatteringsuffices S f hf heps hr with ⟨I, hIS, hIcard, hnot⟩
  refine ⟨I, hIS, hIcard, ?_⟩
  rintro ⟨S_bad, hSbad_sub, hcorr, href⟩
  apply hnot
  refine ⟨S_bad, hSbad_sub, hcorr, fun x hx => ?_⟩
  rcases href x hx with ⟨J_x, h1, h2, T_x, h3, h4, h5⟩
  refine ⟨J_x, h1, h2, T_x, h3, h4, ?_⟩
  have hsum : EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) +
      EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1) = 1 := by
    rw [← EK_add]
    have hfun : (fun y => (if y ∈ T_x then (1 : Real) else 0) + (if y ∈ T_x then (0 : Real) else 1)) =
        fun _ => (1 : Real) := by
      ext y; split_ifs <;> ring
    rw [hfun, EK_one]
  have hTc : 1 / 4 ≤ EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1) := by linarith
  have hmul : eps / 32 ≤ (eps / 8) * EK J_x (fun y => if y ∈ T_x then (0 : Real) else 1) := by
    nlinarith
  exact h5.trans hmul

end Section4QuadraticPotential

section Section5SwissCheese

private noncomputable def badSet {n : Nat} (S I : Finset (Fin n)) (f : (Fin n → Bool) → Real)
    (eps : Real) (r : Nat) : Finset (Fin n → Bool) :=
  (cubeOn I).filter (fun x =>
    ∃ J_x ⊆ S \ I, J_x.card ≤ r ∧ ∃ T_x ⊆ cubeOn J_x,
      EK J_x (fun y => if y ∈ T_x then (1 : Real) else 0) ≤ 3 / 4 ∧
      EK J_x (fun y => (if y ∈ T_x then (0 : Real) else 1) *
        EK ((S \ I) \ J_x) (fun z => f (merge I x (merge J_x y z)))) ≤ eps / 32)

private lemma badSet_compl_indep {n : Nat} (hDFR : BipartiteDFRSpec)
    (S I : Finset (Fin n)) (hIS : I ⊆ S) (f : (Fin n → Bool) → Real)
    (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1)
    {eps : Real} (heps : 0 < eps) :
    let epsD := min (eps / 32) (1 / 2)
    let deltaD := (hDFR epsD (lt_min (by positivity) (by norm_num)) (min_le_right _ _)).choose
    let r := (hDFR epsD (lt_min (by positivity) (by norm_num)) (min_le_right _ _)).choose_spec.2.choose
    edgeK S f f ≤ (1 / 4 : Real) ^ I.card * deltaD →
    edgeK I (fun x => if x ∈ cubeOn I \ badSet S I f eps r then (1 : Real) else 0)
            (fun x => if x ∈ cubeOn I \ badSet S I f eps r then (1 : Real) else 0) = 0 := by
  intro epsD deltaD r hedge
  have hspec := (hDFR epsD (lt_min (by positivity) (by norm_num)) (min_le_right _ _)).choose_spec.2.choose_spec
  have hr_spec := hspec.2
  rw [edgeK_ind_eq_zero_iff]
  intro w1 hw1 w2 hw2 hw1I hw2I
  by_contra hne
  have hwpos : 0 < wK I w1 w2 := lt_of_le_of_ne (wK_nonneg I w1 w2) (Ne.symm hne)
  have hpow : (1 / 4 : Real) ^ I.card ≤ wK I w1 w2 := wK_ge_pow_quarter_of_pos I hwpos
  have hedge_sub : wK I w1 w2 *
      edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) ≤ edgeK S f f := by
    rw [edgeK_split hIS]
    have houter : ∀ x ∈ cubeOn I, 0 ≤ ∑ y ∈ cubeOn I,
        wK I x y * edgeK (S \ I) (fun z => f (merge I x z)) (fun z => f (merge I y z)) := by
      intro x hx
      refine Finset.sum_nonneg (fun y hy => mul_nonneg (wK_nonneg I x y) ?_)
      unfold edgeK
      exact Finset.sum_nonneg (fun z1 hz1 => Finset.sum_nonneg (fun z2 hz2 =>
        mul_nonneg (mul_nonneg (wK_nonneg (S \ I) z1 z2)
          (hf _ (merge_mem_cubeOn hIS hx hz1)).1)
          (hf _ (merge_mem_cubeOn hIS hy hz2)).1))
    have hterm : wK I w1 w2 * edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) ≤
        ∑ y ∈ cubeOn I, wK I w1 y *
          edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I y z)) := by
      refine Finset.single_le_sum
        (f := fun y => wK I w1 y * edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I y z)))
        (fun y hy => mul_nonneg (wK_nonneg I w1 y) ?_) hw2I
      unfold edgeK
      exact Finset.sum_nonneg (fun z1 hz1 => Finset.sum_nonneg (fun z2 hz2 =>
        mul_nonneg (mul_nonneg (wK_nonneg (S \ I) z1 z2)
          (hf _ (merge_mem_cubeOn hIS hw1I hz1)).1)
          (hf _ (merge_mem_cubeOn hIS hy hz2)).1))
    exact hterm.trans (Finset.single_le_sum houter hw1I)
  have hedge_le : edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) ≤ deltaD := by
    have he_nonneg : 0 ≤ edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) := by
      unfold edgeK
      exact Finset.sum_nonneg (fun z1 hz1 => Finset.sum_nonneg (fun z2 hz2 =>
        mul_nonneg (mul_nonneg (wK_nonneg (S \ I) z1 z2)
          (hf _ (merge_mem_cubeOn hIS hw1I hz1)).1)
          (hf _ (merge_mem_cubeOn hIS hw2I hz2)).1))
    have hmul1 : (1 / 4 : Real) ^ I.card *
        edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) ≤
        (1 / 4 : Real) ^ I.card * deltaD := by
      calc (1 / 4 : Real) ^ I.card *
            edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z))
          ≤ wK I w1 w2 * edgeK (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z)) :=
            mul_le_mul_of_nonneg_right hpow he_nonneg
        _ ≤ edgeK S f f := hedge_sub
        _ ≤ (1 / 4 : Real) ^ I.card * deltaD := hedge
    have hpow_pos : (0 : Real) < (1 / 4 : Real) ^ I.card := by positivity
    exact (mul_le_mul_iff_right₀ hpow_pos).mp hmul1
  rcases hr_spec n (S \ I) (fun z => f (merge I w1 z)) (fun z => f (merge I w2 z))
    (fun z hz => hf _ (merge_mem_cubeOn hIS hw1I hz))
    (fun z hz => hf _ (merge_mem_cubeOn hIS hw2I hz)) hedge_le with
    ⟨flip, J, T, hJsub, hJcard, hTsub, hTprob, hTc⟩
  have hmem_bad : (if flip then w2 else w1) ∈ badSet S I f eps r := by
    rw [badSet, Finset.mem_filter]
    refine ⟨by cases flip <;> assumption, J, hJsub, hJcard, T, hTsub, hTprob, ?_⟩
    cases flip <;> simpa using hTc.trans (min_le_left _ _)
  cases flip
  · exact (Finset.mem_sdiff.mp hw1).2 hmem_bad
  · exact (Finset.mem_sdiff.mp hw2).2 hmem_bad

lemma lem_shatterer {n : Nat} (hDFR : BipartiteDFRSpec) (S I : Finset (Fin n)) (hIS : I ⊆ S)
    (f : (Fin n → Bool) → Real) (hf : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1)
    (hmatch : ∀ W ⊆ cubeOn S,
      edgeK S (fun x => if x ∈ W then (1 : Real) else 0)
              (fun x => if x ∈ W then (1 : Real) else 0) = 0 →
      EK S (fun x => (if x ∈ W then (1 : Real) else 0) * f x) ≤ EK S f / 2)
    {eps : Real} (heps : 0 < eps) :
    let epsD := min (eps / 32) (1 / 2)
    let deltaD := (hDFR epsD (lt_min (by positivity) (by norm_num)) (min_le_right _ _)).choose
    let r := (hDFR epsD (lt_min (by positivity) (by norm_num)) (min_le_right _ _)).choose_spec.2.choose
    edgeK S f f ≤ (1 / 4 : Real) ^ I.card * deltaD →
    EK S f / 2 ≤ EK I (fun x => (if x ∈ badSet S I f eps r then (1 : Real) else 0) *
      EK (S \ I) (fun z => f (merge I x z))) := by
  intro epsD deltaD r hedge
  let W_I : Finset (Fin n → Bool) := cubeOn I \ badSet S I f eps r
  have hWI_indep : edgeK I (fun x => if x ∈ W_I then (1 : Real) else 0)
      (fun x => if x ∈ W_I then (1 : Real) else 0) = 0 :=
    badSet_compl_indep hDFR S I hIS f hf heps hedge
  let W_S : Finset (Fin n → Bool) :=
    (cubeOn S).filter (fun z => (fun i => if i ∈ I then z i else false) ∈ W_I)
  have hWS_sub : W_S ⊆ cubeOn S := Finset.filter_subset _ _
  have hWS_indep : edgeK S (fun z => if z ∈ W_S then (1 : Real) else 0)
      (fun z => if z ∈ W_S then (1 : Real) else 0) = 0 := by
    rw [edgeK_ind_eq_zero_iff]
    intro z1 hz1 z2 hz2 hz1S hz2S
    let w1 : Fin n → Bool := fun i => if i ∈ I then z1 i else false
    let w2 : Fin n → Bool := fun i => if i ∈ I then z2 i else false
    have hw1_WI : w1 ∈ W_I := (Finset.mem_filter.mp hz1).2
    have hw2_WI : w2 ∈ W_I := (Finset.mem_filter.mp hz2).2
    have hw1_I : w1 ∈ cubeOn I := (Finset.mem_sdiff.mp hw1_WI).1
    have hw2_I : w2 ∈ cubeOn I := (Finset.mem_sdiff.mp hw2_WI).1
    have h0 := (edgeK_ind_eq_zero_iff I W_I).mp hWI_indep w1 hw1_WI w2 hw2_WI hw1_I hw2_I
    rw [wK_eq_zero_iff] at h0 ⊢
    rcases h0 with ⟨i, hiI, h1t, h2t⟩
    refine ⟨i, hIS hiI, ?_, ?_⟩
    · simpa [w1, hiI] using h1t
    · simpa [w2, hiI] using h2t
  have hmatch_WS := hmatch W_S hWS_sub hWS_indep
  have hWS_eq : EK S (fun z => (if z ∈ W_S then (1 : Real) else 0) * f z) =
      EK I (fun x => (if x ∈ W_I then (1 : Real) else 0) * EK (S \ I) (fun z => f (merge I x z))) := by
    rw [EK_split hIS]
    unfold EK
    refine Finset.sum_congr rfl (fun x hx => ?_)
    congr 1
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hmerge_S : merge I x y ∈ cubeOn S := merge_mem_cubeOn hIS hx hy
    have hproj : (fun i => if i ∈ I then merge I x y i else false) = x := by
      ext i
      by_cases hi : i ∈ I
      · simp [merge, hi]
      · rw [mem_cubeOn] at hx
        simp [hi, hx i hi]
    have hiff : merge I x y ∈ W_S ↔ x ∈ W_I := by
      simp only [W_S, Finset.mem_filter, hmerge_S, true_and]
      rw [hproj]
    by_cases hw : x ∈ W_I
    · simp [hiff.mpr hw, hw]
    · simp [mt hiff.mp hw, hw]
  have hsplit_I : EK I (fun x => (if x ∈ W_I then (1 : Real) else 0) * EK (S \ I) (fun z => f (merge I x z))) +
      EK I (fun x => (if x ∈ badSet S I f eps r then (1 : Real) else 0) *
        EK (S \ I) (fun z => f (merge I x z))) = EK S f := by
    rw [← EK_add, EK_split hIS]
    unfold EK
    refine Finset.sum_congr rfl (fun x hx => ?_)
    congr 1
    dsimp only
    have hadd : (if x ∈ W_I then (1 : Real) else 0) +
        (if x ∈ badSet S I f eps r then (1 : Real) else 0) = 1 := by
      by_cases hb : x ∈ badSet S I f eps r
      · have hw : x ∉ W_I := fun h => (Finset.mem_sdiff.mp h).2 hb
        simp [hb, hw]
      · have hw : x ∈ W_I := Finset.mem_sdiff.mpr ⟨hx, hb⟩
        simp [hb, hw]
    rw [← add_mul, hadd, one_mul]
  linarith

theorem thm_mainbalanced (hDFR : BipartiteDFRSpec) :
    ∀ eps : Real, 0 < eps →
    ∃ delta > 0,
    ∀ (n : Nat) (S : Finset (Fin n)) (f : (Fin n → Bool) → Real),
      (∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ W ⊆ cubeOn S,
        edgeK S (fun x => if x ∈ W then (1 : Real) else 0)
                (fun x => if x ∈ W then (1 : Real) else 0) = 0 →
        EK S (fun x => (if x ∈ W then (1 : Real) else 0) * f x) ≤ EK S f / 2) →
      eps ≤ EK S f →
      delta < edgeK S f f := by
  intro eps heps
  let epsD := min (eps / 32) (1 / 2)
  have hepsD_pos : 0 < epsD := lt_min (by positivity) (by norm_num)
  have hepsD_le : epsD ≤ 1 / 2 := min_le_right _ _
  let deltaD := (hDFR epsD hepsD_pos hepsD_le).choose
  have hdeltaD_pos : 0 < deltaD := (hDFR epsD hepsD_pos hepsD_le).choose_spec.1
  let r := (hDFR epsD hepsD_pos hepsD_le).choose_spec.2.choose
  have hr_ge : 1 ≤ r := (hDFR epsD hepsD_pos hepsD_le).choose_spec.2.choose_spec.1
  let kB := kBound eps r
  let delta : Real := (1 / 4 : Real) ^ kB * deltaD / 2
  refine ⟨delta, by positivity, ?_⟩
  intro n S f hf hmatch hEK
  by_contra hle
  push Not at hle
  have hedge : edgeK S f f ≤ (1 / 4 : Real) ^ kB * deltaD := by
    dsimp only [delta] at hle
    have : 0 < (1 / 4 : Real) ^ kB * deltaD := by positivity
    linarith
  rcases lem_shatteringsuffices_unnorm S f hf heps hr_ge with ⟨I, hIS, hIcard, hnot⟩
  have hpow : (1 / 4 : Real) ^ kB ≤ (1 / 4 : Real) ^ I.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hIcard
  have hedgeI : edgeK S f f ≤ (1 / 4 : Real) ^ I.card * deltaD :=
    hedge.trans (mul_le_mul_of_nonneg_right hpow hdeltaD_pos.le)
  have hshat := lem_shatterer hDFR S I hIS f hf hmatch heps hedgeI
  apply hnot
  refine ⟨badSet S I f eps r, Finset.filter_subset _ _, ?_, ?_⟩
  · exact (by linarith : eps / 2 ≤ EK S f / 2).trans hshat
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

theorem thm_main (hDFR : BipartiteDFRSpec) :
    ∀ eps : Real, 0 < eps →
    ∃ delta > 0,
    ∀ (n : Nat) (S : Finset (Fin n)) (g : (Fin n → Bool) → Real),
      (∀ x ∈ cubeOn S, 0 ≤ g x ∧ g x ≤ 1) →
      (∀ U ⊆ cubeOn S,
        edgeK S (fun x => if x ∈ U then (1 : Real) else 0)
                (fun x => if x ∈ U then (1 : Real) else 0) = 0 →
        eps < EK S (fun x => (if x ∈ U then (0 : Real) else 1) * g x)) →
      delta < edgeK S g g := by
  intro eps heps
  rcases thm_mainbalanced hDFR eps heps with ⟨delta, hdelta_pos, hbal⟩
  refine ⟨delta, hdelta_pos, ?_⟩
  intro n S g hg hfar
  rcases clm_maxmatching S g hg with ⟨f, hf_le_g, hmatch, hU_indep⟩
  let U : Finset (Fin n → Bool) := (cubeOn S).filter (fun y => f y < g y)
  have hU_sub : U ⊆ cubeOn S := Finset.filter_subset _ _
  have hf_bounds : ∀ x ∈ cubeOn S, 0 ≤ f x ∧ f x ≤ 1 := fun x hx =>
    ⟨(hf_le_g x hx).1, (hf_le_g x hx).2.trans (hg x hx).2⟩
  have hfar_U := hfar U hU_sub hU_indep
  have hEK_f_ge : EK S (fun x => (if x ∈ U then (0 : Real) else 1) * g x) ≤ EK S f := by
    refine EK_le_EK S (fun x hx => ?_)
    by_cases hxU : x ∈ U
    · simp [hxU, (hf_le_g x hx).1]
    · have hfg : f x = g x := by
        have hnotlt : ¬ f x < g x := fun h => hxU (Finset.mem_filter.mpr ⟨hx, h⟩)
        exact le_antisymm (hf_le_g x hx).2 (not_lt.mp hnotlt)
      simp [hxU, hfg]
  have hbal_f := hbal n S f hf_bounds hmatch (by linarith)
  have hedge_le : edgeK S f f ≤ edgeK S g g := by
    unfold edgeK
    refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul (hf_le_g x hx).2 (hf_le_g y hy).2 (hf_le_g y hy).1 (hg x hx).1)
      (wK_nonneg S x y)
  exact hbal_f.trans_le hedge_le

theorem thm_cube (hDFR : BipartiteDFRSpec) :
    ∀ eps : Real, 0 < eps → eps ≤ 1 →
    ∃ delta > 0, ∃ j : Nat,
    ∀ (n : Nat) (S : Finset (Fin n)) (g : (Fin n → Bool) → Real),
      (∀ x ∈ cubeOn S, 0 ≤ g x ∧ g x ≤ 1) →
      edgeK S g g ≤ delta →
      ∃ J ⊆ S, J.card ≤ j ∧
      ∃ T ⊆ cubeOn J,
        (∀ w1 ∈ T, ∀ w2 ∈ T, ∃ i ∈ J, w1 i = true ∧ w2 i = true) ∧
        EK J (fun w => (if w ∈ T then (0 : Real) else 1) *
          EK (S \ J) (fun x => g (merge J w x))) ≤ eps := by
  intro eps heps _heps1
  let epsD := min (eps / 32) (1 / 2)
  have hepsD_pos : 0 < epsD := lt_min (by positivity) (by norm_num)
  have hepsD_le : epsD ≤ 1 / 2 := min_le_right _ _
  let deltaD := (hDFR epsD hepsD_pos hepsD_le).choose
  have hdeltaD_pos : 0 < deltaD := (hDFR epsD hepsD_pos hepsD_le).choose_spec.1
  let r := (hDFR epsD hepsD_pos hepsD_le).choose_spec.2.choose
  have hr_ge : 1 ≤ r := (hDFR epsD hepsD_pos hepsD_le).choose_spec.2.choose_spec.1
  let j : Nat := kBound eps r
  let delta : Real := (1 / 4 : Real) ^ j * deltaD
  refine ⟨delta, by positivity, j, ?_⟩
  intro n S g hg hedge
  rcases lem_shatteringsuffices_unnorm S g hg heps hr_ge with ⟨J, hJS, hJcard, hnot⟩
  have hpow : (1 / 4 : Real) ^ j ≤ (1 / 4 : Real) ^ J.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hJcard
  have hedgeJ : edgeK S g g ≤ (1 / 4 : Real) ^ J.card * deltaD :=
    hedge.trans (mul_le_mul_of_nonneg_right hpow hdeltaD_pos.le)
  let S_bad := badSet S J g eps r
  let T : Finset (Fin n → Bool) := cubeOn J \ S_bad
  have hT_indep : edgeK J (fun w => if w ∈ T then (1 : Real) else 0)
      (fun w => if w ∈ T then (1 : Real) else 0) = 0 :=
    badSet_compl_indep hDFR S J hJS g hg heps hedgeJ
  have hT_inter : ∀ w1 ∈ T, ∀ w2 ∈ T, ∃ i ∈ J, w1 i = true ∧ w2 i = true := by
    intro w1 hw1 w2 hw2
    have hw1J : w1 ∈ cubeOn J := (Finset.mem_sdiff.mp hw1).1
    have hw2J : w2 ∈ cubeOn J := (Finset.mem_sdiff.mp hw2).1
    have h0 := (edgeK_ind_eq_zero_iff J T).mp hT_indep w1 hw1 w2 hw2 hw1J hw2J
    exact (wK_eq_zero_iff J w1 w2).mp h0
  have hSbad_lt : EK J (fun w => (if w ∈ S_bad then (1 : Real) else 0) *
      EK (S \ J) (fun x => g (merge J w x))) < eps / 2 := by
    by_contra hge
    push Not at hge
    apply hnot
    refine ⟨S_bad, Finset.filter_subset _ _, hge, fun x hx => (Finset.mem_filter.mp hx).2⟩
  have hTc_eq : EK J (fun w => (if w ∈ T then (0 : Real) else 1) *
      EK (S \ J) (fun x => g (merge J w x))) =
      EK J (fun w => (if w ∈ S_bad then (1 : Real) else 0) *
      EK (S \ J) (fun x => g (merge J w x))) := by
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hSbad_sub : S_bad ⊆ cubeOn J := Finset.filter_subset _ _
    by_cases hb : w ∈ S_bad
    · have ht : w ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hb
      simp [hb, ht]
    · have ht : w ∈ T := Finset.mem_sdiff.mpr ⟨hw, hb⟩
      simp [hb, ht]
  refine ⟨J, hJS, hJcard, T, Finset.sdiff_subset, hT_inter, ?_⟩
  rw [hTc_eq]
  linarith

end Section5SwissCheese

end SwissPart


namespace UpDownPart


open scoped BigOperators

def cubeOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, i ∉ S → x i = false)

noncomputable def mu1K (b : Bool) : ℝ :=
  if b then (1 / 4 : ℝ) else (3 / 4 : ℝ)

noncomputable def w1K (a b : Bool) : ℝ :=
  if a then (if b then 0 else (1 / 4 : ℝ)) else (if b then (1 / 4 : ℝ) else (1 / 2 : ℝ))

noncomputable def muK {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, mu1K (x i)

noncomputable def wK {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, w1K (x i) (y i)

noncomputable def edgeCube {n : ℕ} (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wK S x y * g x * g y

noncomputable def liftVert {k : ℕ} (f : OMA.S_mo_471291.Vert k → ℝ)
    (x : Fin (4 * k) → Bool) : ℝ :=
  let X := Finset.univ.filter (fun i => x i = true)
  if k ≤ X.card then
    ((Nat.choose X.card k : ℝ))⁻¹ *
      ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0)
  else 0

noncomputable def edgeKneser (k : ℕ) (f : OMA.S_mo_471291.Vert k → ℝ) : ℝ :=
  ((OMA.S_mo_471291.edges k).card : ℝ)⁻¹ *
    ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2

private lemma cubeOn_univ (n : ℕ) : cubeOn (Finset.univ : Finset (Fin n)) = Finset.univ := by
  ext x
  simp [cubeOn]

private lemma cubeOn_empty (n : ℕ) : cubeOn (∅ : Finset (Fin n)) = {fun _ => false} := by
  ext x
  simp [cubeOn, funext_iff]

private lemma muK_nonneg {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : 0 ≤ muK S x := by
  refine Finset.prod_nonneg ?_
  intro i _
  cases x i <;> norm_num [mu1K]

private lemma wK_nonneg {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) : 0 ≤ wK S x y := by
  refine Finset.prod_nonneg ?_
  intro i _
  cases x i <;> cases y i <;> norm_num [w1K]

private lemma sum_cubeOn_insert {n : ℕ} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (F : (Fin n → Bool) → ℝ) :
    ∑ x ∈ cubeOn (insert a S), F x =
      ∑ x ∈ cubeOn S, (F x + F (Function.update x a true)) := by
  have hsub : cubeOn S ⊆ cubeOn (insert a S) := by
    intro x hx
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hx ⊢
    exact fun i hi => hx i hi.2
  have himg : (cubeOn S).image (fun x => Function.update x a true) ⊆ cubeOn (insert a S) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hx ⊢
    intro i hi
    rw [Function.update_of_ne hi.1]
    exact hx i hi.2
  have hdisj : Disjoint (cubeOn S) ((cubeOn S).image (fun x => Function.update x a true)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨x, _, rfl⟩
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
    have h1 := hy1 a ha
    simp [Function.update_self] at h1
  have hunion :
      cubeOn (insert a S) =
        cubeOn S ∪ (cubeOn S).image (fun x => Function.update x a true) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hsub himg)
    intro y hy
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hy
    rw [Finset.mem_union]
    cases hya : y a with
    | false =>
      left
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      by_cases hia : i = a
      · rw [hia, hya]
      · exact hy i ⟨hia, hi⟩
    | true =>
      right
      refine Finset.mem_image.mpr ⟨Function.update y a false, ?_, ?_⟩
      · simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        by_cases hia : i = a
        · rw [hia]; simp [Function.update_self]
        · rw [Function.update_of_ne hia]
          exact hy i ⟨hia, hi⟩
      · ext i
        by_cases hia : i = a
        · rw [hia]; simp [Function.update_self, hya]
        · simp [Function.update_of_ne hia]
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy hxy => ?_),
    ← Finset.sum_add_distrib]
  simp only [Finset.mem_coe, cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  ext i
  by_cases hia : i = a
  · rw [hia, hx a ha, hy a ha]
  · have := congr_fun hxy i
    simpa [Function.update_of_ne hia] using this

private lemma sum_muK_insert {n : ℕ} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (h : (Fin n → Bool) → ℝ) :
    ∑ x ∈ cubeOn (insert a S), muK (insert a S) x * h x =
      ∑ x ∈ cubeOn S,
        muK S x * ((3 / 4 : ℝ) * h x + (1 / 4 : ℝ) * h (Function.update x a true)) := by
  rw [sum_cubeOn_insert ha]
  refine Finset.sum_congr rfl ?_
  intro x hx
  simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxa : x a = false := hx a ha
  have hmu0 : muK (insert a S) x = (3 / 4 : ℝ) * muK S x := by
    simp [muK, mu1K, Finset.prod_insert ha, hxa]
  have hmu1 : muK (insert a S) (Function.update x a true) = (1 / 4 : ℝ) * muK S x := by
    simp only [muK, Finset.prod_insert ha, Function.update_self, mu1K, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [Function.update_of_ne hia]
  rw [hmu0, hmu1]
  ring

private lemma muK_sum_one {n : ℕ} (S : Finset (Fin n)) : ∑ x ∈ cubeOn S, muK S x = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [cubeOn_empty, muK]
  | @insert a S ha ih =>
    have h1 :
        ∑ x ∈ cubeOn (insert a S), muK (insert a S) x =
          ∑ x ∈ cubeOn (insert a S), muK (insert a S) x * 1 := by simp
    rw [h1, sum_muK_insert ha (fun _ => 1)]
    have hadd : (3 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * 1 = 1 := by norm_num
    simp_rw [hadd, mul_one]
    exact ih

private lemma wK_sum_right {n : ℕ} (S : Finset (Fin n)) {x : Fin n → Bool}
    (hx : x ∈ cubeOn S) :
    ∑ y ∈ cubeOn S, wK S x y = muK S x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [cubeOn_empty, Finset.mem_singleton] at hx
    rw [hx]
    simp [cubeOn_empty, wK, muK]
  | @insert a S ha ih =>
    rw [sum_cubeOn_insert ha]
    have hxS : Function.update x a false ∈ cubeOn S := by
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hx ⊢
      intro i hi
      by_cases hia : i = a
      · rw [hia]; simp [Function.update_self]
      · rw [Function.update_of_ne hia]; exact hx i ⟨hia, hi⟩
    have hcon :
        ∀ y ∈ cubeOn S,
          wK (insert a S) x y + wK (insert a S) x (Function.update y a true) =
            mu1K (x a) * wK S (Function.update x a false) y := by
      intro y hy
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hya : y a = false := hy a ha
      have hwS0 : wK S x y = wK S (Function.update x a false) y := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [Function.update_of_ne hia]
      have hwS1 : wK S x (Function.update y a true) = wK S (Function.update x a false) y := by
        refine Finset.prod_congr rfl ?_
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [Function.update_of_ne hia]
      rw [wK, Finset.prod_insert ha, wK, Finset.prod_insert ha, hya, Function.update_self,
        ← wK, ← wK, hwS0, hwS1]
      cases hxa : x a <;> (simp [w1K, mu1K]; try ring)
    rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, ih hxS]
    symm
    rw [muK, Finset.prod_insert ha]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [Function.update_of_ne hia]

private lemma edgeCube_one_le {n : ℕ} (S : Finset (Fin n)) {g : (Fin n → Bool) → ℝ}
    (hg0 : ∀ x ∈ cubeOn S, 0 ≤ g x) (hg1 : ∀ x ∈ cubeOn S, g x ≤ 1) :
    edgeCube S g ≤ 1 := by
  calc
    edgeCube S g
      ≤ ∑ x ∈ cubeOn S, ∑ y ∈ cubeOn S, wK S x y * 1 * 1 := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        have hw := wK_nonneg S x y
        have hgx0 := hg0 x hx
        have hgx1 := hg1 x hx
        have hgy0 := hg0 y hy
        have hgy1 := hg1 y hy
        nlinarith [mul_nonneg hw hgx0]
    _ = ∑ x ∈ cubeOn S, muK S x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp_rw [mul_one]
        exact wK_sum_right S hx
    _ = 1 := muK_sum_one S

private def boolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun X := fun i => decide (i ∈ X)
  left_inv x := by ext i; simp
  right_inv X := by ext i; simp

lemma liftVert_bounds {k : ℕ} (f : OMA.S_mo_471291.Vert k → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (x : Fin (4 * k) → Bool) :
    0 ≤ liftVert f x ∧ liftVert f x ≤ 1 := by
  dsimp [liftVert]
  set X := Finset.univ.filter (fun i => x i = true)
  split_ifs with hkX
  · have hpos : (0 : ℝ) < (Nat.choose X.card k : ℝ) := by
      exact_mod_cast Nat.choose_pos hkX
    have hnonneg :
        0 ≤ ((Nat.choose X.card k : ℝ))⁻¹ *
          ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0) := by
      refine mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg ?_)
      intro u _
      split_ifs
      · exact (hf u).1
      · rfl
    let F : Finset (OMA.S_mo_471291.Vert k) :=
      Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => u.1 ⊆ X)
    have hFcard : F.card = Nat.choose X.card k := by
      rw [← Finset.card_powersetCard]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_powersetCard.mpr ⟨hu, u.2⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro A hA
        rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAk⟩
        refine ⟨⟨A, hAk⟩, ?_, rfl⟩
        simp [F, hAX]
    have hsum_le :
        ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0) ≤
          (Nat.choose X.card k : ℝ) := by
      calc
        ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0)
          ≤ ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · exact (hf u).2
            · rfl
        _ = (F.card : ℝ) := by
            rw [← Finset.sum_filter]
            simp [F]
        _ = (Nat.choose X.card k : ℝ) := by rw [hFcard]
    refine ⟨hnonneg, ?_⟩
    rw [← inv_mul_cancel₀ hpos.ne']
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
  · norm_num

private noncomputable def pairWeight (k a b : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (a + b) * (1 / 2 : ℝ) ^ (4 * k - (a + b))

private lemma wK_univ_eq {k : ℕ} (x y : Fin (4 * k) → Bool) :
    wK Finset.univ x y =
      if Disjoint (boolEquivFinset (4 * k) x) (boolEquivFinset (4 * k) y) then
        pairWeight k (boolEquivFinset (4 * k) x).card (boolEquivFinset (4 * k) y).card
      else 0 := by
  let X := boolEquivFinset (4 * k) x
  let Y := boolEquivFinset (4 * k) y
  change wK Finset.univ x y = if Disjoint X Y then pairWeight k X.card Y.card else 0
  by_cases hdisj : Disjoint X Y
  · simp only [hdisj, ↓reduceIte, pairWeight]
    have hcard : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
    have hcard_c : (X ∪ Y)ᶜ.card = 4 * k - (X.card + Y.card) := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hprod :
        wK Finset.univ x y =
          (∏ i ∈ X ∪ Y, w1K (x i) (y i)) * (∏ i ∈ (X ∪ Y)ᶜ, w1K (x i) (y i)) := by
      rw [wK, ← Finset.prod_mul_prod_compl (X ∪ Y) (fun i => w1K (x i) (y i))]
    have h1 : ∏ i ∈ X ∪ Y, w1K (x i) (y i) = (1 / 4 : ℝ) ^ (X.card + Y.card) := by
      have hcon : ∏ i ∈ X ∪ Y, w1K (x i) (y i) = ∏ _i ∈ X ∪ Y, (1 / 4 : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rcases Finset.mem_union.mp hi with hiX | hiY
        · have hiY : i ∉ Y := Finset.disjoint_left.mp hdisj hiX
          simp only [X, Y, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
            Finset.mem_univ, true_and] at hiX hiY
          have hyf : y i = false := Bool.eq_false_iff.mpr hiY
          simp [w1K, hiX, hyf]
        · have hiX : i ∉ X := Finset.disjoint_right.mp hdisj hiY
          simp only [X, Y, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
            Finset.mem_univ, true_and] at hiX hiY
          have hxf : x i = false := Bool.eq_false_iff.mpr hiX
          simp [w1K, hxf, hiY]
      rw [hcon, Finset.prod_const, hcard]
    have h2 : ∏ i ∈ (X ∪ Y)ᶜ, w1K (x i) (y i) = (1 / 2 : ℝ) ^ (4 * k - (X.card + Y.card)) := by
      have hcon : ∏ i ∈ (X ∪ Y)ᶜ, w1K (x i) (y i) = ∏ _i ∈ (X ∪ Y)ᶜ, (1 / 2 : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [Finset.mem_compl, Finset.mem_union, not_or, X, Y, boolEquivFinset,
          Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hxf : x i = false := Bool.eq_false_iff.mpr hi.1
        have hyf : y i = false := Bool.eq_false_iff.mpr hi.2
        simp [w1K, hxf, hyf]
      rw [hcon, Finset.prod_const, hcard_c]
    rw [hprod, h1, h2]
  · simp only [hdisj, ↓reduceIte]
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨i, hiX, hiY⟩
    simp only [X, Y, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
      true_and] at hiX hiY
    rw [wK]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w1K, hiX, hiY])

private noncomputable def coeffUp (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (2 * k + 1), ∑ b ∈ Finset.range (2 * k + 1),
    (Nat.choose (2 * k) a : ℝ) * (Nat.choose (2 * k - a) b : ℝ) *
      pairWeight k (k + a) (k + b) *
      (Nat.choose (k + a) k : ℝ)⁻¹ * (Nat.choose (k + b) k : ℝ)⁻¹

private lemma coeffUp_nonneg (k : ℕ) : 0 ≤ coeffUp k := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hp : 0 ≤ pairWeight k (k + a) (k + b) := by
    unfold pairWeight
    positivity
  positivity

private lemma edges_card_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (OMA.S_mo_471291.edges k).card := by
  rw [Finset.card_pos]
  let f1 : Fin k → Fin (4 * k) := Fin.castLE (by omega)
  let f2 : Fin k → Fin (4 * k) := fun i => ⟨k + i.1, by omega⟩
  have hf1 : Function.Injective f1 := Fin.castLE_injective _
  have hf2 : Function.Injective f2 := by
    intro i j h
    ext
    have := congrArg Fin.val h
    simpa [f2] using this
  let u₀ : OMA.S_mo_471291.Vert k :=
    ⟨Finset.univ.map ⟨f1, hf1⟩, by simp⟩
  let v₀ : OMA.S_mo_471291.Vert k :=
    ⟨Finset.univ.map ⟨f2, hf2⟩, by simp⟩
  refine ⟨(u₀, v₀), ?_⟩
  simp only [OMA.S_mo_471291.edges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.disjoint_left]
  intro i hi1 hi2
  simp only [u₀, v₀, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and] at hi1 hi2
  rcases hi1 with ⟨a, rfl⟩
  rcases hi2 with ⟨b, hb⟩
  have := congrArg Fin.val hb
  simp [f1, f2] at this
  omega

private lemma sum_powerset_card {α : Type*} [DecidableEq α] (S : Finset α) {N : ℕ}
    (hSN : S.card ≤ N) (h : ℕ → ℝ) :
    ∑ T ∈ S.powerset, h T.card =
      ∑ c ∈ Finset.range (N + 1), (Nat.choose S.card c : ℝ) * h c := by
  have hbi : S.powerset = (Finset.range (N + 1)).biUnion (fun c => S.powersetCard c) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hTS
      exact ⟨T.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_card hTS) hSN), hTS, rfl⟩
    · rintro ⟨_, _, hTS, _⟩
      exact hTS
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) (fun c => S.powersetCard c) := by
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
    rintro T ⟨_, hc₁⟩ ⟨_, hc₂⟩
    exact hne (hc₁.symm.trans hc₂)
  rw [hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcon : ∑ T ∈ S.powersetCard c, h T.card = ∑ _T ∈ S.powersetCard c, h c :=
    Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
  rw [hcon, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma edge_coeff_eq {k : ℕ} {u v : OMA.S_mo_471291.Vert k} (huv : Disjoint u.1 v.1) :
    ∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
      (if u.1 ⊆ X ∧ v.1 ⊆ Y ∧ Disjoint X Y then
        pairWeight k X.card Y.card *
          ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
      else 0) = coeffUp k := by
  let R : Finset (Fin (4 * k)) := (u.1 ∪ v.1)ᶜ
  have hRcard : R.card = 2 * k := by
    have hu_uv : (u.1 ∪ v.1).card = 2 * k := by
      rw [Finset.card_union_of_disjoint huv, u.2, v.2]
      ring
    rw [Finset.card_compl, Fintype.card_fin, hu_uv]
    omega
  let G : ℕ → ℕ → ℝ := fun a b =>
    pairWeight k (k + a) (k + b) *
      ((Nat.choose (k + a) k : ℝ))⁻¹ * ((Nat.choose (k + b) k : ℝ))⁻¹
  have hinner :
      ∀ X : Finset (Fin (4 * k)),
        (∑ Y : Finset (Fin (4 * k)),
          (if u.1 ⊆ X ∧ v.1 ⊆ Y ∧ Disjoint X Y then
            pairWeight k X.card Y.card *
              ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
          else 0)) =
          if u.1 ⊆ X ∧ Disjoint X v.1 then
            ∑ Y' ∈ (R \ (X \ u.1)).powerset, G (X \ u.1).card Y'.card
          else 0 := by
    intro X
    by_cases hX : u.1 ⊆ X ∧ Disjoint X v.1
    · have hX_if :
          (∑ Y : Finset (Fin (4 * k)),
            if u.1 ⊆ X ∧ v.1 ⊆ Y ∧ Disjoint X Y then
              pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
            else 0) =
          ∑ Y : Finset (Fin (4 * k)),
            if v.1 ⊆ Y ∧ Disjoint X Y then
              pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
            else 0 := by
        refine Finset.sum_congr rfl fun Y _ => by simp [hX.1]
      rw [hX_if, ← Finset.sum_filter]
      simp only [hX]
      refine Finset.sum_bij (fun Y _ => Y \ v.1) ?_ ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        rcases hY with ⟨hvY, hXY⟩
        simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, R,
          Finset.mem_compl, Finset.mem_union, not_or]
        intro i hi
        have hiY : i ∈ Y := hi.1
        have hiv : i ∉ v.1 := hi.2
        have hiX : i ∉ X := Finset.disjoint_right.mp hXY hiY
        have hiu : i ∉ u.1 := fun h => hiX (hX.1 h)
        exact ⟨⟨hiu, hiv⟩, fun h => hiX h.1⟩
      · intro Y₁ hY₁ Y₂ hY₂ hdiff
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂
        ext i
        by_cases hiv : i ∈ v.1
        · simp [hY₁.1 hiv, hY₂.1 hiv]
        · have := Finset.ext_iff.mp hdiff i
          simpa [Finset.mem_sdiff, hiv] using this
      · intro Y' hY'
        simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, R,
          Finset.mem_compl, Finset.mem_union, not_or] at hY'
        refine ⟨v.1 ∪ Y', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.subset_union_left, ?_⟩
          rw [Finset.disjoint_union_right]
          refine ⟨hX.2, ?_⟩
          rw [Finset.disjoint_left]
          intro i hiX hiY'
          have h1 := (hY' hiY').2
          by_cases hiu : i ∈ u.1
          · exact (hY' hiY').1.1 hiu
          · exact h1 ⟨hiX, hiu⟩
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hi | hi, hiv⟩
            · exact False.elim (hiv hi)
            · exact hi
          · intro hi
            exact ⟨Or.inr hi, (hY' hi).1.2⟩
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        have hcardX : X.card = k + (X \ u.1).card := by
          have := Finset.card_sdiff_add_card_inter X u.1
          rw [Finset.inter_eq_right.mpr hX.1, u.2] at this
          omega
        have hcardY : Y.card = k + (Y \ v.1).card := by
          have := Finset.card_sdiff_add_card_inter Y v.1
          rw [Finset.inter_eq_right.mpr hY.1, v.2] at this
          omega
        simp [G, hcardX, hcardY]
    · simp only [hX, ↓reduceIte]
      refine Finset.sum_eq_zero fun Y _ => ?_
      split_ifs with h
      · exact False.elim (hX ⟨h.1, h.2.2.mono_right h.2.1⟩)
      · rfl
  simp_rw [hinner, ← Finset.sum_filter]
  have houter :
      (∑ X ∈ Finset.univ.filter (fun X : Finset (Fin (4 * k)) => u.1 ⊆ X ∧ Disjoint X v.1),
        ∑ Y' ∈ (R \ (X \ u.1)).powerset, G (X \ u.1).card Y'.card) =
        ∑ X' ∈ R.powerset, ∑ Y' ∈ (R \ X').powerset, G X'.card Y'.card := by
    refine Finset.sum_bij (fun X _ => X \ u.1) ?_ ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, R,
        Finset.mem_compl, Finset.mem_union, not_or]
      intro i hi
      exact ⟨hi.2, Finset.disjoint_left.mp hX.2 hi.1⟩
    · intro X₁ hX₁ X₂ hX₂ hdiff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX₁ hX₂
      ext i
      by_cases hiu : i ∈ u.1
      · simp [hX₁.1 hiu, hX₂.1 hiu]
      · have := Finset.ext_iff.mp hdiff i
        simpa [Finset.mem_sdiff, hiu] using this
    · intro X' hX'
      simp only [Finset.mem_powerset, Finset.subset_iff, R, Finset.mem_compl,
        Finset.mem_union, not_or] at hX'
      refine ⟨u.1 ∪ X', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.subset_union_left, ?_⟩
        rw [Finset.disjoint_union_left]
        refine ⟨huv, ?_⟩
        rw [Finset.disjoint_left]
        intro i hiX' hiv
        exact (hX' hiX').2 hiv
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hi | hi, hiu⟩
          · exact False.elim (hiu hi)
          · exact hi
        · intro hi
          exact ⟨Or.inr hi, (hX' hi).1⟩
    · intro _ _
      rfl
  rw [houter]
  have hinner2 :
      ∀ X' ∈ R.powerset,
        ∑ Y' ∈ (R \ X').powerset, G X'.card Y'.card =
          ∑ b ∈ Finset.range (2 * k + 1),
            (Nat.choose (2 * k - X'.card) b : ℝ) * G X'.card b := by
    intro X' hX'
    have hX'R : X' ⊆ R := Finset.mem_powerset.mp hX'
    have hcard_sdiff : (R \ X').card = 2 * k - X'.card := by
      have := Finset.card_sdiff_add_card_inter R X'
      rw [Finset.inter_eq_right.mpr hX'R, hRcard] at this
      omega
    have hle : (R \ X').card ≤ 2 * k := by rw [hcard_sdiff]; omega
    rw [sum_powerset_card (R \ X') hle (fun b => G X'.card b), hcard_sdiff]
  rw [Finset.sum_congr rfl hinner2]
  have houter2 :=
    sum_powerset_card R (by rw [hRcard])
      (fun a => ∑ b ∈ Finset.range (2 * k + 1), (Nat.choose (2 * k - a) b : ℝ) * G a b)
  rw [hRcard] at houter2
  rw [houter2]
  simp only [coeffUp, G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma edgeCube_liftVert_eq {k : ℕ} (f : OMA.S_mo_471291.Vert k → ℝ) :
    edgeCube Finset.univ (liftVert f) =
      coeffUp k * ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2 := by
  have heqX :
      ∀ X : Finset (Fin (4 * k)),
        liftVert f ((boolEquivFinset (4 * k)).symm X) =
          if k ≤ X.card then
            ((Nat.choose X.card k : ℝ))⁻¹ *
              ∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0)
          else 0 := by
    intro X
    have hfilt : Finset.univ.filter (fun i => (boolEquivFinset (4 * k)).symm X i = true) = X := by
      ext i; simp [boolEquivFinset]
    simp [liftVert, hfilt]
  rw [edgeCube, cubeOn_univ]
  have hswap :
      ∑ x : Fin (4 * k) → Bool, ∑ y : Fin (4 * k) → Bool,
          wK Finset.univ x y * liftVert f x * liftVert f y =
        ∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
          (if Disjoint X Y ∧ k ≤ X.card ∧ k ≤ Y.card then
            pairWeight k X.card Y.card *
              (((Nat.choose X.card k : ℝ))⁻¹ * ∑ u : OMA.S_mo_471291.Vert k,
                (if u.1 ⊆ X then f u else 0)) *
              (((Nat.choose Y.card k : ℝ))⁻¹ * ∑ v : OMA.S_mo_471291.Vert k,
                (if v.1 ⊆ Y then f v else 0))
          else 0) := by
    rw [Fintype.sum_equiv (boolEquivFinset (4 * k)) _ _ (fun x => ?_)]
    rw [Fintype.sum_equiv (boolEquivFinset (4 * k)) _ _ (fun y => ?_)]
    have hX := heqX ((boolEquivFinset (4 * k)) x)
    have hY := heqX ((boolEquivFinset (4 * k)) y)
    simp only [Equiv.symm_apply_apply] at hX hY
    rw [wK_univ_eq x y, hX, hY]
    by_cases hD : Disjoint (boolEquivFinset (4 * k) x) (boolEquivFinset (4 * k) y)
    · by_cases hkX : k ≤ (boolEquivFinset (4 * k) x).card <;>
        by_cases hkY : k ≤ (boolEquivFinset (4 * k) y).card <;>
        simp [hD, hkX, hkY]
    · simp [hD]
  rw [hswap]
  have hinner :
      ∀ X Y : Finset (Fin (4 * k)),
        (if Disjoint X Y ∧ k ≤ X.card ∧ k ≤ Y.card then
          pairWeight k X.card Y.card *
            (((Nat.choose X.card k : ℝ))⁻¹ * ∑ u : OMA.S_mo_471291.Vert k,
              (if u.1 ⊆ X then f u else 0)) *
            (((Nat.choose Y.card k : ℝ))⁻¹ * ∑ v : OMA.S_mo_471291.Vert k,
              (if v.1 ⊆ Y then f v else 0))
        else 0) =
          ∑ p ∈ OMA.S_mo_471291.edges k,
            (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
              pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
            else 0) * (f p.1 * f p.2) := by
    intro X Y
    have hsum_edges :
        ∀ (H : OMA.S_mo_471291.Vert k × OMA.S_mo_471291.Vert k → ℝ),
          ∑ p ∈ OMA.S_mo_471291.edges k, H p =
            ∑ u : OMA.S_mo_471291.Vert k, ∑ v : OMA.S_mo_471291.Vert k,
              (if Disjoint u.1 v.1 then H (u, v) else 0) := by
      intro H
      rw [OMA.S_mo_471291.edges, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hsum_edges]
    by_cases hD : Disjoint X Y
    · by_cases hkX : k ≤ X.card <;> by_cases hkY : k ≤ Y.card
      · simp only [hD, hkX, hkY, and_self, ↓reduceIte]
        have hfac :
            pairWeight k X.card Y.card *
                (((Nat.choose X.card k : ℝ))⁻¹ * ∑ u : OMA.S_mo_471291.Vert k,
                  (if u.1 ⊆ X then f u else 0)) *
                (((Nat.choose Y.card k : ℝ))⁻¹ * ∑ v : OMA.S_mo_471291.Vert k,
                  (if v.1 ⊆ Y then f v else 0)) =
              (pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹) *
              ((∑ u : OMA.S_mo_471291.Vert k, (if u.1 ⊆ X then f u else 0)) *
                (∑ v : OMA.S_mo_471291.Vert k, (if v.1 ⊆ Y then f v else 0))) := by ring
        rw [hfac, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases hu : u.1 ⊆ X <;> by_cases hv : v.1 ⊆ Y
        · have hduv : Disjoint u.1 v.1 := hD.mono hu hv
          simp only [hu, hv, hduv, ↓reduceIte, and_self]
        · simp [hu, hv]
        · simp [hu, hv]
        · simp [hu, hv]
      · simp only [hD, hkX, hkY, and_false, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hnv : ¬ v.1 ⊆ Y := fun h => hkY (by have := Finset.card_le_card h; rw [v.2] at this; exact this)
        simp [hnv]
      · simp only [hD, hkX, hkY, and_false, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hnu : ¬ u.1 ⊆ X := fun h => hkX (by have := Finset.card_le_card h; rw [u.2] at this; exact this)
        simp [hnu]
      · simp only [hD, hkX, hkY, and_false, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hnu : ¬ u.1 ⊆ X := fun h => hkX (by have := Finset.card_le_card h; rw [u.2] at this; exact this)
        simp [hnu]
    · simp only [hD, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      simp
  simp_rw [hinner]
  have hswap2 :
      ∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
        ∑ p ∈ OMA.S_mo_471291.edges k,
          (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
            pairWeight k X.card Y.card *
              ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
          else 0) * (f p.1 * f p.2) =
        ∑ p ∈ OMA.S_mo_471291.edges k,
          (∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
            (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
              pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
            else 0)) * (f p.1 * f p.2) := by
    calc
      ∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
          ∑ p ∈ OMA.S_mo_471291.edges k,
            (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
              pairWeight k X.card Y.card *
                ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
            else 0) * (f p.1 * f p.2)
        = ∑ X : Finset (Fin (4 * k)), ∑ p ∈ OMA.S_mo_471291.edges k,
            ∑ Y : Finset (Fin (4 * k)),
              (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
                pairWeight k X.card Y.card *
                  ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
              else 0) * (f p.1 * f p.2) :=
          Finset.sum_congr rfl fun X _ => Finset.sum_comm
      _ = ∑ p ∈ OMA.S_mo_471291.edges k, ∑ X : Finset (Fin (4 * k)),
            ∑ Y : Finset (Fin (4 * k)),
              (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
                pairWeight k X.card Y.card *
                  ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
              else 0) * (f p.1 * f p.2) := Finset.sum_comm
      _ = ∑ p ∈ OMA.S_mo_471291.edges k,
            (∑ X : Finset (Fin (4 * k)), ∑ Y : Finset (Fin (4 * k)),
              (if p.1.1 ⊆ X ∧ p.2.1 ⊆ Y ∧ Disjoint X Y then
                pairWeight k X.card Y.card *
                  ((Nat.choose X.card k : ℝ))⁻¹ * ((Nat.choose Y.card k : ℝ))⁻¹
              else 0)) * (f p.1 * f p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun X _ => (Finset.sum_mul _ _ _).symm
  rw [hswap2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [OMA.S_mo_471291.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [edge_coeff_eq hp]

lemma up_lemma {k : ℕ} (hk : 1 ≤ k) (f : OMA.S_mo_471291.Vert k → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    edgeCube Finset.univ (liftVert f) ≤ edgeKneser k f := by
  have hone :
      coeffUp k * ((OMA.S_mo_471291.edges k).card : ℝ) ≤ 1 := by
    have heq := edgeCube_liftVert_eq (fun _ : OMA.S_mo_471291.Vert k => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at heq
    have hbd : ∀ x ∈ cubeOn (Finset.univ : Finset (Fin (4 * k))),
        0 ≤ liftVert (fun _ : OMA.S_mo_471291.Vert k => (1 : ℝ)) x ∧
        liftVert (fun _ : OMA.S_mo_471291.Vert k => (1 : ℝ)) x ≤ 1 :=
      fun x _ => liftVert_bounds _ (fun _ => ⟨by norm_num, le_rfl⟩) x
    have hle := edgeCube_one_le Finset.univ (fun x hx => (hbd x hx).1) (fun x hx => (hbd x hx).2)
    linarith [heq, hle]
  have hepos : (0 : ℝ) < ((OMA.S_mo_471291.edges k).card : ℝ) := by
    exact_mod_cast edges_card_pos hk
  have hcoeff : coeffUp k ≤ ((OMA.S_mo_471291.edges k).card : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hepos]
    exact hone
  rw [edgeCube_liftVert_eq f, edgeKneser]
  have hsum_nonneg : 0 ≤ ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1).1 (hf p.2).1
  exact mul_le_mul_of_nonneg_right hcoeff hsum_nonneg

private noncomputable def pBin (k t : ℕ) : ℝ :=
  (Nat.choose (4 * k) t : ℝ) * (1 / 4 : ℝ) ^ t * (3 / 4 : ℝ) ^ (4 * k - t)

private lemma pBin_nonneg (k t : ℕ) : 0 ≤ pBin k t := by
  unfold pBin
  positivity

private lemma muK_univ_eq {k : ℕ} (x : Fin (4 * k) → Bool) :
    muK Finset.univ x =
      (1 / 4 : ℝ) ^ (boolEquivFinset (4 * k) x).card *
        (3 / 4 : ℝ) ^ (4 * k - (boolEquivFinset (4 * k) x).card) := by
  let X := boolEquivFinset (4 * k) x
  have hprod : muK Finset.univ x = (∏ i ∈ X, mu1K (x i)) * (∏ i ∈ Xᶜ, mu1K (x i)) := by
    rw [muK, ← Finset.prod_mul_prod_compl X (fun i => mu1K (x i))]
  have h1 : ∏ i ∈ X, mu1K (x i) = (1 / 4 : ℝ) ^ X.card := by
    have hcon : ∏ i ∈ X, mu1K (x i) = ∏ _i ∈ X, (1 / 4 : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [X, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      simp [mu1K, hi]
    rw [hcon, Finset.prod_const]
  have h2 : ∏ i ∈ Xᶜ, mu1K (x i) = (3 / 4 : ℝ) ^ (4 * k - X.card) := by
    have hcon : ∏ i ∈ Xᶜ, mu1K (x i) = ∏ _i ∈ Xᶜ, (3 / 4 : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_compl, X, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi
      have hxf : x i = false := Bool.eq_false_iff.mpr hi
      simp [mu1K, hxf]
    rw [hcon, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hprod, h1, h2]

private lemma sum_muK_card_eq (k t : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k) → Bool =>
      (boolEquivFinset (4 * k) x).card = t), muK Finset.univ x = pBin k t := by
  have hcon :
      ∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k) → Bool =>
        (boolEquivFinset (4 * k) x).card = t), muK Finset.univ x =
        ∑ _x ∈ Finset.univ.filter (fun x : Fin (4 * k) → Bool =>
          (boolEquivFinset (4 * k) x).card = t), (1 / 4 : ℝ) ^ t * (3 / 4 : ℝ) ^ (4 * k - t) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [muK_univ_eq, hx]
  have hcard :
      (Finset.univ.filter (fun x : Fin (4 * k) → Bool =>
        (boolEquivFinset (4 * k) x).card = t)).card = Nat.choose (4 * k) t := by
    have hpc : (Finset.univ.powersetCard t : Finset (Finset (Fin (4 * k)))).card =
        Nat.choose (4 * k) t := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    rw [← hpc]
    refine Finset.card_bij (fun x _ => boolEquivFinset (4 * k) x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ h
      exact (boolEquivFinset (4 * k)).injective h
    · intro X hX
      rcases Finset.mem_powersetCard.mp hX with ⟨_, hXt⟩
      refine ⟨(boolEquivFinset (4 * k)).symm X, ?_, (boolEquivFinset (4 * k)).apply_symm_apply X⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        (boolEquivFinset (4 * k)).apply_symm_apply, hXt]
  rw [hcon, Finset.sum_const, hcard, nsmul_eq_mul, pBin]
  ring

private noncomputable def Ysum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ S, ((if x i then (1 : ℝ) else 0) - 1 / 4)

private lemma E_Ysum_sq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x ∈ cubeOn S, muK S x * (Ysum S x) ^ 2 = (3 / 16 : ℝ) * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp [cubeOn_empty, Ysum]
  | @insert a S ha ih =>
    rw [sum_muK_insert ha (fun x => (Ysum (insert a S) x) ^ 2)]
    have hcon :
        ∀ x ∈ cubeOn S,
          muK S x * ((3 / 4 : ℝ) * (Ysum (insert a S) x) ^ 2 +
            (1 / 4 : ℝ) * (Ysum (insert a S) (Function.update x a true)) ^ 2) =
          muK S x * (Ysum S x) ^ 2 + (3 / 16 : ℝ) * muK S x := by
      intro x hx
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxa : x a = false := hx a ha
      have hY0 : Ysum (insert a S) x = Ysum S x - 1 / 4 := by
        rw [Ysum, Finset.sum_insert ha, hxa]
        simp only [Bool.false_eq_true, ↓reduceIte, Ysum]
        ring
      have hY1 : Ysum (insert a S) (Function.update x a true) = Ysum S x + 3 / 4 := by
        rw [Ysum, Finset.sum_insert ha, Function.update_self]
        have hsum :
            ∑ i ∈ S, ((if Function.update x a true i then (1 : ℝ) else 0) - 1 / 4) = Ysum S x := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [Function.update_of_ne hia]
        rw [hsum]
        simp only [↓reduceIte]
        ring
      rw [hY0, hY1]
      ring
    rw [Finset.sum_congr rfl hcon, Finset.sum_add_distrib, ← Finset.mul_sum, ih, muK_sum_one S,
      Finset.card_insert_of_notMem ha]
    push_cast
    ring

private lemma pBin_succ_rel {k t : ℕ} (ht : t < 4 * k) :
    3 * ((t : ℝ) + 1) * pBin k (t + 1) = (4 * (k : ℝ) - t) * pBin k t := by
  have hch := Nat.choose_succ_right_eq (4 * k) t
  have hchR :
      (Nat.choose (4 * k) (t + 1) : ℝ) * ((t : ℝ) + 1) =
        (Nat.choose (4 * k) t : ℝ) * (4 * (k : ℝ) - t) := by
    have hcast :
        ((Nat.choose (4 * k) (t + 1) * (t + 1) : ℕ) : ℝ) =
          ((Nat.choose (4 * k) t * (4 * k - t) : ℕ) : ℝ) := by
      exact_mod_cast hch
    have h4k : ((4 * k - t : ℕ) : ℝ) = 4 * (k : ℝ) - t := by
      rw [Nat.cast_sub (le_of_lt ht), Nat.cast_mul]
      norm_num
    push_cast at hcast
    rw [h4k] at hcast
    exact hcast
  have hpow1 : (1 / 4 : ℝ) ^ (t + 1) = (1 / 4 : ℝ) ^ t * (1 / 4 : ℝ) := pow_succ _ _
  have hpow2 : (3 / 4 : ℝ) ^ (4 * k - t) = (3 / 4 : ℝ) ^ (4 * k - (t + 1)) * (3 / 4 : ℝ) := by
    have hsub : 4 * k - t = 4 * k - (t + 1) + 1 := by omega
    rw [hsub, pow_succ]
  unfold pBin
  rw [hpow1, hpow2]
  calc
    3 * ((t : ℝ) + 1) *
        ((Nat.choose (4 * k) (t + 1) : ℝ) * ((1 / 4 : ℝ) ^ t * (1 / 4 : ℝ)) *
          (3 / 4 : ℝ) ^ (4 * k - (t + 1)))
      = ((Nat.choose (4 * k) (t + 1) : ℝ) * ((t : ℝ) + 1)) *
          (3 * (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t * (3 / 4 : ℝ) ^ (4 * k - (t + 1))) := by ring
    _ = ((Nat.choose (4 * k) t : ℝ) * (4 * (k : ℝ) - t)) *
          ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ t * (3 / 4 : ℝ) ^ (4 * k - (t + 1))) := by
        rw [hchR]
        ring
    _ = (4 * (k : ℝ) - t) *
          ((Nat.choose (4 * k) t : ℝ) * (1 / 4 : ℝ) ^ t *
            ((3 / 4 : ℝ) ^ (4 * k - (t + 1)) * (3 / 4 : ℝ))) := by ring

private lemma pBin_le_of_le_k {k t : ℕ} (ht : t ≤ k) : pBin k t ≤ pBin k k := by
  have hmono : ∀ u d, u + d ≤ k → pBin k u ≤ pBin k (u + d) := by
    intro u d hud
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans (ih (by omega)) ?_
      have hrel := pBin_succ_rel (k := k) (t := u + d) (by omega)
      have hpos : (0 : ℝ) < 3 * (((u + d : ℕ) : ℝ) + 1) := by positivity
      have hpu : 0 ≤ pBin k (u + d) := pBin_nonneg k (u + d)
      have h1 : 3 * (((u + d : ℕ) : ℝ) + 1) ≤ 4 * (k : ℝ) - ((u + d : ℕ) : ℝ) := by
        have hcast : ((u + d : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hud
        linarith
      have h2 : 3 * (((u + d : ℕ) : ℝ) + 1) * pBin k (u + d) ≤
          3 * (((u + d : ℕ) : ℝ) + 1) * pBin k (u + d + 1) := by
        rw [hrel]
        exact mul_le_mul_of_nonneg_right h1 hpu
      exact le_of_mul_le_mul_left h2 hpos
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hmono t d le_rfl

private lemma pBin_k_add_ge {k j : ℕ} (hk : 100 ≤ k) (hj : j ≤ Nat.sqrt k) :
    (3 / 10 : ℝ) * pBin k k ≤ pBin k (k + j) := by
  set s := Nat.sqrt k
  have hs10 : 10 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs2k : s ^ 2 ≤ k := Nat.sqrt_le' k
  have hsk : s ≤ k := Nat.sqrt_le_self k
  have hbound : ∀ t ≤ s, ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k) ≤ 7 / 10 := by
    intro t ht
    have hnat1 : 2 * t ^ 2 + t ≤ 2 * s ^ 2 + s := by
      have : t ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left ht 2
      omega
    have hnat2 : 10 * (2 * s ^ 2 + s) ≤ 21 * k := by
      have : 10 * s ≤ s * s := Nat.mul_le_mul_right s hs10
      have hs2 : s * s = s ^ 2 := by ring
      omega
    have hnat3 : (2 * t ^ 2 + t) * 10 ≤ 21 * k := by
      calc
        (2 * t ^ 2 + t) * 10 = 10 * (2 * t ^ 2 + t) := by ring
        _ ≤ 10 * (2 * s ^ 2 + s) := Nat.mul_le_mul_left 10 hnat1
        _ ≤ 21 * k := hnat2
    have hreal : ((2 * t ^ 2 + t : ℕ) : ℝ) * 10 ≤ 21 * k := by exact_mod_cast hnat3
    have hkpos : (0 : ℝ) < 3 * k := by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      linarith
    rw [div_le_iff₀ hkpos]
    linarith
  have hstep : ∀ t ≤ s, (1 - ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k)) * pBin k k ≤ pBin k (k + t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hts : t ≤ s := Nat.le_of_succ_le ht
      have ih' := ih hts
      have hrel := pBin_succ_rel (k := k) (t := k + t) (by omega)
      have hpos3 : (0 : ℝ) < 3 * (((k + t : ℕ) : ℝ) + 1) := by positivity
      have hkpos : (0 : ℝ) < 3 * k := by
        have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        linarith
      have hratio :
          (1 - (4 * (t : ℝ) + 3) / (3 * k)) * pBin k (k + t) ≤ pBin k (k + (t + 1)) := by
        have hmul_le :
            (1 - (4 * (t : ℝ) + 3) / (3 * k)) * (3 * (((k + t : ℕ) : ℝ) + 1)) ≤
              4 * (k : ℝ) - ((k + t : ℕ) : ℝ) := by
          have h1 : (1 - (4 * (t : ℝ) + 3) / (3 * k)) * (3 * (((k + t : ℕ) : ℝ) + 1)) =
              (3 * (k : ℝ) - (4 * t + 3)) * (3 * k + 3 * t + 3) / (3 * k) := by
            push_cast
            field_simp
          rw [h1, div_le_iff₀ hkpos]
          have hsub : 4 * (k : ℝ) - ((k + t : ℕ) : ℝ) = 3 * k - t := by
            push_cast
            ring
          rw [hsub]
          nlinarith
        have h2 :
            3 * (((k + t : ℕ) : ℝ) + 1) * ((1 - (4 * (t : ℝ) + 3) / (3 * k)) * pBin k (k + t)) ≤
              3 * (((k + t : ℕ) : ℝ) + 1) * pBin k (k + (t + 1)) := by
          rw [← Nat.add_assoc, hrel]
          calc
            3 * (((k + t : ℕ) : ℝ) + 1) * ((1 - (4 * (t : ℝ) + 3) / (3 * k)) * pBin k (k + t))
              = (1 - (4 * (t : ℝ) + 3) / (3 * k)) * (3 * (((k + t : ℕ) : ℝ) + 1)) * pBin k (k + t) := by
                ring
            _ ≤ (4 * (k : ℝ) - ((k + t : ℕ) : ℝ)) * pBin k (k + t) :=
                mul_le_mul_of_nonneg_right hmul_le (pBin_nonneg k (k + t))
        exact le_of_mul_le_mul_left h2 hpos3
      have ha_nonneg : 0 ≤ (4 * (t : ℝ) + 3) / (3 * k) := by positivity
      have hc_nonneg : 0 ≤ ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k) := by positivity
      have hc_next : ((2 * (t + 1) ^ 2 + (t + 1) : ℕ) : ℝ) / (3 * k) =
          ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k) + (4 * (t : ℝ) + 3) / (3 * k) := by
        push_cast
        ring
      have ha_le1 : (4 * (t : ℝ) + 3) / (3 * k) ≤ 1 := by
        have hb := hbound (t + 1) ht
        linarith [hc_next, hc_nonneg]
      have h1a : 0 ≤ 1 - (4 * (t : ℝ) + 3) / (3 * k) := by linarith
      have hprod :
          (1 - ((2 * (t + 1) ^ 2 + (t + 1) : ℕ) : ℝ) / (3 * k)) ≤
            (1 - (4 * (t : ℝ) + 3) / (3 * k)) * (1 - ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k)) := by
        rw [hc_next]
        nlinarith
      calc
        (1 - ((2 * (t + 1) ^ 2 + (t + 1) : ℕ) : ℝ) / (3 * k)) * pBin k k
          ≤ (1 - (4 * (t : ℝ) + 3) / (3 * k)) * (1 - ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k)) * pBin k k :=
            mul_le_mul_of_nonneg_right hprod (pBin_nonneg k k)
        _ = (1 - (4 * (t : ℝ) + 3) / (3 * k)) *
              ((1 - ((2 * t ^ 2 + t : ℕ) : ℝ) / (3 * k)) * pBin k k) := by ring
        _ ≤ (1 - (4 * (t : ℝ) + 3) / (3 * k)) * pBin k (k + t) :=
            mul_le_mul_of_nonneg_left ih' h1a
        _ ≤ pBin k (k + (t + 1)) := hratio
  have h1 : (3 / 10 : ℝ) ≤ 1 - ((2 * j ^ 2 + j : ℕ) : ℝ) / (3 * k) := by
    linarith [hbound j hj]
  exact le_trans (mul_le_mul_of_nonneg_right h1 (pBin_nonneg k k)) (hstep j hj)

private lemma sum_union_le {α : Type*} [DecidableEq α] (A B : Finset α) {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  have hunion : A ∪ B = A ∪ (B \ A) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint A (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [hunion, Finset.sum_union hdisj]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hg x))

private lemma sum_biUnion_le {α β : Type*} [DecidableEq α] (s : Finset β) (t : β → Finset α)
    {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact le_trans (sum_union_le (t b) (s.biUnion t) hg) (add_le_add le_rfl ih)

private lemma sum_pBin_ge {k : ℕ} (hk : 100 ≤ k) :
    (3 / 52 : ℝ) ≤ ∑ j ∈ Finset.range (Nat.sqrt k + 1), pBin k (k + j) := by
  set s := Nat.sqrt k
  have hsk : s ≤ k := Nat.sqrt_le_self k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let Xcard : (Fin (4 * k) → Bool) → ℕ := fun x => (boolEquivFinset (4 * k) x).card
  let Amid : Finset (Fin (4 * k) → Bool) :=
    Finset.univ.filter (fun x => Int.natAbs ((Xcard x : ℤ) - k) ≤ s)
  have hvar :
      ∑ x : Fin (4 * k) → Bool, muK Finset.univ x * ((Xcard x : ℝ) - k) ^ 2 = (3 / 4 : ℝ) * k := by
    have hE := E_Ysum_sq (Finset.univ : Finset (Fin (4 * k)))
    rw [cubeOn_univ, Finset.card_fin] at hE
    have hcon :
        ∑ x : Fin (4 * k) → Bool, muK Finset.univ x * ((Xcard x : ℝ) - k) ^ 2 =
          ∑ x : Fin (4 * k) → Bool, muK Finset.univ x * (Ysum Finset.univ x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hY : Ysum Finset.univ x = (Xcard x : ℝ) - k := by
        rw [Ysum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hsum1 :
            ∑ i : Fin (4 * k), (if x i then (1 : ℝ) else 0) = (Xcard x : ℝ) := by
          rw [← Finset.sum_filter]
          simp [Xcard, boolEquivFinset]
        rw [hsum1]
        push_cast
        ring
      rw [hY]
    rw [hcon, hE]
    push_cast
    ring
  have htail : ∑ x ∈ Finset.univ \ Amid, muK Finset.univ x ≤ 3 / 4 := by
    have h1 :
        (k : ℝ) * ∑ x ∈ Finset.univ \ Amid, muK Finset.univ x ≤
          ∑ x ∈ Finset.univ \ Amid, muK Finset.univ x * ((Xcard x : ℝ) - k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [mul_comm (k : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (muK_nonneg Finset.univ x)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Amid, Finset.mem_filter,
        not_le] at hx
      have hs1 : s + 1 ≤ Int.natAbs ((Xcard x : ℤ) - k) := hx
      have hlt : k < (s + 1) ^ 2 := by simpa [s, pow_two] using Nat.lt_succ_sqrt k
      have hsq : k ≤ (Int.natAbs ((Xcard x : ℤ) - k)) ^ 2 := by
        exact le_trans (le_of_lt hlt) (Nat.pow_le_pow_left hs1 2)
      have hsqR : (k : ℝ) ≤ ((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hsq
      have habs : ((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℝ) ^ 2 = ((Xcard x : ℝ) - k) ^ 2 := by
        have hz : ((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℤ) ^ 2 = ((Xcard x : ℤ) - k) ^ 2 := by
          rw [Int.natAbs_sq]
        have hzr : (((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℤ) ^ 2 : ℝ) =
            (((Xcard x : ℤ) - k) ^ 2 : ℝ) := by
          exact_mod_cast hz
        calc
          ((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℝ) ^ 2
            = (((Int.natAbs ((Xcard x : ℤ) - k) : ℕ) : ℤ) ^ 2 : ℝ) := by norm_cast
          _ = (((Xcard x : ℤ) - k) ^ 2 : ℝ) := hzr
          _ = ((Xcard x : ℝ) - k) ^ 2 := by push_cast; rfl
      linarith
    have h2 :
        ∑ x ∈ Finset.univ \ Amid, muK Finset.univ x * ((Xcard x : ℝ) - k) ^ 2 ≤
          ∑ x : Fin (4 * k) → Bool, muK Finset.univ x * ((Xcard x : ℝ) - k) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) ?_
      intro x _ _
      exact mul_nonneg (muK_nonneg Finset.univ x) (sq_nonneg _)
    have h3 : (k : ℝ) * ∑ x ∈ Finset.univ \ Amid, muK Finset.univ x ≤ (3 / 4 : ℝ) * k := by
      linarith [h1, h2, hvar]
    nlinarith
  have hmid : (1 / 4 : ℝ) ≤ ∑ x ∈ Amid, muK Finset.univ x := by
    have hadd := Finset.sum_sdiff (Finset.subset_univ Amid) (f := fun x => muK Finset.univ x)
    have hsum1 := muK_sum_one (Finset.univ : Finset (Fin (4 * k)))
    rw [cubeOn_univ] at hsum1
    linarith [hadd, hsum1, htail]
  have hcover :
      Amid ⊆
        (Finset.range (s + 1)).biUnion
            (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k + j)) ∪
          (Finset.Icc 1 s).biUnion
            (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k - j)) := by
    intro x hx
    simp only [Amid, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    by_cases hkx : k ≤ Xcard x
    · left
      refine ⟨Xcard x - k, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · simp; omega
    · right
      refine ⟨k - Xcard x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp; omega
  have hmid_le :
      ∑ x ∈ Amid, muK Finset.univ x ≤
        ∑ j ∈ Finset.range (s + 1), pBin k (k + j) + ∑ j ∈ Finset.Icc 1 s, pBin k (k - j) := by
    calc
      ∑ x ∈ Amid, muK Finset.univ x
        ≤ ∑ x ∈
            (Finset.range (s + 1)).biUnion
              (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k + j)) ∪
            (Finset.Icc 1 s).biUnion
              (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k - j)),
            muK Finset.univ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => muK_nonneg Finset.univ x)
      _ ≤ (∑ x ∈ (Finset.range (s + 1)).biUnion
              (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k + j)),
            muK Finset.univ x) +
          (∑ x ∈ (Finset.Icc 1 s).biUnion
              (fun j => Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k - j)),
            muK Finset.univ x) :=
          sum_union_le _ _ (fun x => muK_nonneg Finset.univ x)
      _ ≤ ∑ j ∈ Finset.range (s + 1),
              ∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k + j),
                muK Finset.univ x +
          ∑ j ∈ Finset.Icc 1 s,
              ∑ x ∈ Finset.univ.filter (fun x : Fin (4 * k) → Bool => Xcard x = k - j),
                muK Finset.univ x := by
          gcongr
          · exact sum_biUnion_le _ _ (fun x => muK_nonneg Finset.univ x)
          · exact sum_biUnion_le _ _ (fun x => muK_nonneg Finset.univ x)
      _ = ∑ j ∈ Finset.range (s + 1), pBin k (k + j) + ∑ j ∈ Finset.Icc 1 s, pBin k (k - j) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ => sum_muK_card_eq k (k + j)
          · exact Finset.sum_congr rfl fun j _ => sum_muK_card_eq k (k - j)
  set U := ∑ j ∈ Finset.range (s + 1), pBin k (k + j)
  have hU_lb : ((s : ℝ) + 1) * ((3 / 10 : ℝ) * pBin k k) ≤ U := by
    calc
      ((s : ℝ) + 1) * ((3 / 10 : ℝ) * pBin k k)
        = ∑ _j ∈ Finset.range (s + 1), (3 / 10 : ℝ) * pBin k k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ ∑ j ∈ Finset.range (s + 1), pBin k (k + j) := by
          refine Finset.sum_le_sum fun j hj => pBin_k_add_ge hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hL_ub : ∑ j ∈ Finset.Icc 1 s, pBin k (k - j) ≤ (s : ℝ) * pBin k k := by
    calc
      ∑ j ∈ Finset.Icc 1 s, pBin k (k - j)
        ≤ ∑ _j ∈ Finset.Icc 1 s, pBin k k := by
          refine Finset.sum_le_sum fun j hj => pBin_le_of_le_k (Nat.sub_le k j)
      _ = (s : ℝ) * pBin k k := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : s + 1 - 1 = s := by omega
          rw [this]
  have hL_vs_U : ∑ j ∈ Finset.Icc 1 s, pBin k (k - j) ≤ (10 / 3 : ℝ) * U := by
    have hpk := pBin_nonneg k k
    have hs1 : (s : ℝ) * pBin k k ≤ ((s : ℝ) + 1) * pBin k k := by nlinarith
    nlinarith
  linarith [hmid, hmid_le, hL_vs_U]

private lemma descFactorial_ratio_ge {k m r j : ℕ} (hk : 100 ≤ k)
    (hmk : 100 * m ^ 2 ≤ k) (hr : r ≤ m) (hj : j ≤ Nat.sqrt k) :
    ((3 * k).descFactorial j : ℝ) ≤ 2 * ((3 * k - (m - r)).descFactorial j : ℝ) := by
  have h10mj : 10 * m * j ≤ k := by
    have hs2 : (Nat.sqrt k) ^ 2 ≤ k := Nat.sqrt_le' k
    have hj2 : j ^ 2 ≤ k := le_trans (Nat.pow_le_pow_left hj 2) hs2
    have hsq : (10 * m * j) ^ 2 ≤ k ^ 2 := by
      calc
        (10 * m * j) ^ 2 = (100 * m ^ 2) * j ^ 2 := by ring
        _ ≤ k * k := Nat.mul_le_mul hmk hj2
        _ = k ^ 2 := by ring
    by_contra h
    push Not at h
    have hlt : k ^ 2 < (10 * m * j) ^ 2 := Nat.pow_lt_pow_left h (by omega)
    omega
  have hmlt : m < k := by
    have hle : m ≤ m ^ 2 := by
      cases hm0 : m with
      | zero => simp
      | succ m' => nlinarith
    omega
  have hjk : j ≤ k := le_trans hj (Nat.sqrt_le_self k)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hstep :
      ∀ t ≤ j, (1 - ((m * t : ℕ) : ℝ) / (2 * k)) * ((3 * k).descFactorial t : ℝ) ≤
        ((3 * k - m).descFactorial t : ℝ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : t ≤ j := Nat.le_of_succ_le ht
      have ih' := ih ht'
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul]
      have h3km : ((3 * k - m - t : ℕ) : ℝ) = 3 * (k : ℝ) - m - t := by
        have : m + t ≤ 3 * k := by omega
        rw [Nat.cast_sub (by omega : t ≤ 3 * k - m), Nat.cast_sub (by omega : m ≤ 3 * k),
          Nat.cast_mul]
        norm_num
      have h3k : ((3 * k - t : ℕ) : ℝ) = 3 * (k : ℝ) - t := by
        rw [Nat.cast_sub (by omega : t ≤ 3 * k), Nat.cast_mul]
        norm_num
      have hlin : (1 - (m : ℝ) / (2 * k)) * ((3 * k - t : ℕ) : ℝ) ≤ ((3 * k - m - t : ℕ) : ℝ) := by
        rw [h3km, h3k]
        have h2kt : 2 * (k : ℝ) ≤ 3 * k - t := by
          have : (t : ℝ) ≤ k := by exact_mod_cast (le_trans ht' hjk)
          linarith
        have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hdiv : (m : ℝ) / (2 * k) * (3 * (k : ℝ) - t) ≥ m := by
          calc
            (m : ℝ) / (2 * k) * (3 * (k : ℝ) - t) ≥ (m : ℝ) / (2 * k) * (2 * k) := by
              gcongr
            _ = m := by field_simp
        linarith
      have h3km_nonneg : 0 ≤ ((3 * k - m - t : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1mt_nonneg : 0 ≤ 1 - ((m * t : ℕ) : ℝ) / (2 * k) := by
        have : (m * t : ℝ) ≤ k := by exact_mod_cast (by nlinarith [h10mj])
        rw [sub_nonneg, div_le_one (by linarith)]
        push_cast at this ⊢
        linarith
      have ha_nonneg : 0 ≤ (m : ℝ) / (2 * k) := by positivity
      have hc_nonneg : 0 ≤ ((m * t : ℕ) : ℝ) / (2 * k) := by positivity
      have hc_next :
          ((m * (t + 1) : ℕ) : ℝ) / (2 * k) = ((m * t : ℕ) : ℝ) / (2 * k) + (m : ℝ) / (2 * k) := by
        push_cast
        ring
      have hprod :
          1 - (m : ℝ) * ((t : ℝ) + 1) / (2 * k) ≤
            (1 - (m : ℝ) / (2 * k)) * (1 - ((m * t : ℕ) : ℝ) / (2 * k)) := by
        have hm_cast0 : ((m * (t + 1) : ℕ) : ℝ) = (m : ℝ) * ((t : ℝ) + 1) := by push_cast; ring
        rw [← hm_cast0, hc_next]
        nlinarith
      have h3kdesc_nonneg : 0 ≤ ((3 * k).descFactorial t : ℝ) := Nat.cast_nonneg _
      have h3k_nonneg : 0 ≤ ((3 * k - t : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm_cast2 : ((3 * k - m - t : ℕ) : ℝ) * ((3 * k - m).descFactorial t : ℝ) =
          (((3 * k - m - t) * (3 * k - m).descFactorial t : ℕ) : ℝ) := by push_cast; ring
      have ht_cast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      calc
        (1 - (m : ℝ) * ((t + 1 : ℕ) : ℝ) / (2 * k)) *
            (((3 * k - t : ℕ) : ℝ) * ((3 * k).descFactorial t : ℝ))
          = (1 - (m : ℝ) * ((t : ℝ) + 1) / (2 * k)) *
              (((3 * k - t : ℕ) : ℝ) * ((3 * k).descFactorial t : ℝ)) := by rw [ht_cast]
        _ ≤ (1 - (m : ℝ) / (2 * k)) * (1 - ((m * t : ℕ) : ℝ) / (2 * k)) *
              (((3 * k - t : ℕ) : ℝ) * ((3 * k).descFactorial t : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hprod (mul_nonneg h3k_nonneg h3kdesc_nonneg)
        _ = ((1 - (m : ℝ) / (2 * k)) * ((3 * k - t : ℕ) : ℝ)) *
              ((1 - ((m * t : ℕ) : ℝ) / (2 * k)) * ((3 * k).descFactorial t : ℝ)) := by ring
        _ ≤ ((3 * k - m - t : ℕ) : ℝ) * ((3 * k - m).descFactorial t : ℝ) := by
            exact mul_le_mul hlin ih' (mul_nonneg h1mt_nonneg h3kdesc_nonneg) h3km_nonneg
        _ = (((3 * k - m - t) * (3 * k - m).descFactorial t : ℕ) : ℝ) := hm_cast2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ((m * j : ℕ) : ℝ) / (2 * k) := by
    have : ((m * j : ℕ) : ℝ) ≤ k := by exact_mod_cast (by nlinarith [h10mj])
    have hdiv : ((m * j : ℕ) : ℝ) / (2 * k) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hmono : (3 * k - m).descFactorial j ≤ (3 * k - (m - r)).descFactorial j :=
    Nat.descFactorial_le j (by omega : 3 * k - m ≤ 3 * k - (m - r))
  have hmonoR : ((3 * k - m).descFactorial j : ℝ) ≤ ((3 * k - (m - r)).descFactorial j : ℝ) := by
    exact_mod_cast hmono
  have hle := hstep j le_rfl
  have h3kd_nonneg : 0 ≤ ((3 * k).descFactorial j : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma choose_mul_choose_k_add_j {k j : ℕ} (hj : j ≤ 3 * k) :
    Nat.choose (4 * k) (k + j) * Nat.choose (k + j) k =
      Nat.choose (4 * k) k * Nat.choose (3 * k) j := by
  have hpos : 0 < Nat.factorial k * Nat.factorial j * Nat.factorial (3 * k - j) :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hkj1 : k + j - k = j := by omega
  have h4kj : 4 * k - (k + j) = 3 * k - j := by omega
  calc
    Nat.choose (4 * k) (k + j) * Nat.choose (k + j) k *
        (Nat.factorial k * Nat.factorial j * Nat.factorial (3 * k - j))
      = Nat.choose (4 * k) (k + j) *
          (Nat.choose (k + j) k * Nat.factorial k * Nat.factorial (k + j - k)) *
          Nat.factorial (4 * k - (k + j)) := by
        rw [hkj1, h4kj]; ring
    _ = Nat.choose (4 * k) (k + j) * Nat.factorial (k + j) * Nat.factorial (4 * k - (k + j)) := by
        rw [Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + j)]
    _ = Nat.factorial (4 * k) :=
        Nat.choose_mul_factorial_mul_factorial (by omega : k + j ≤ 4 * k)
    _ = Nat.choose (4 * k) k * Nat.factorial k * Nat.factorial (3 * k) := by
        have h3k : 4 * k - k = 3 * k := by omega
        rw [← h3k, Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 4 * k)]
    _ = Nat.choose (4 * k) k * Nat.factorial k *
          (Nat.choose (3 * k) j * Nat.factorial j * Nat.factorial (3 * k - j)) := by
        rw [Nat.choose_mul_factorial_mul_factorial hj]
    _ = Nat.choose (4 * k) k * Nat.choose (3 * k) j *
          (Nat.factorial k * Nat.factorial j * Nat.factorial (3 * k - j)) := by ring

lemma down_lemma {k : ℕ} (_hk : 1 ≤ k) (J : Finset (Fin (4 * k)))
    (hmk : max 100 (100 * J.card ^ 2) ≤ k)
    (f : OMA.S_mo_471291.Vert k → ℝ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1)
    {w : Fin (4 * k) → Bool} (hwJ : w ∈ cubeOn J) :
    ((Nat.choose (4 * k) k : ℝ))⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
          (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w), f u ≤
      40 * ∑ x ∈ (cubeOn Finset.univ).filter (fun x =>
        (fun i => if i ∈ J then x i else false) = w), muK Finset.univ x * liftVert f x := by
  set m := J.card
  set s := Nat.sqrt k
  have hk100 : 100 ≤ k := le_trans (le_max_left _ _) hmk
  have hm2k : 100 * m ^ 2 ≤ k := le_trans (le_max_right _ _) hmk
  have hsk : s ≤ k := Nat.sqrt_le_self k
  have hm_lt_k : m < k := by
    have hle : m ≤ m ^ 2 := by
      cases hm0 : m with
      | zero => simp
      | succ m' => nlinarith
    omega
  let A : Finset (Fin (4 * k)) := J.filter (fun i => w i = true)
  let r : ℕ := A.card
  have hAJ : A ⊆ J := Finset.filter_subset _ _
  have hr_le_m : r ≤ m := Finset.card_le_card hAJ
  let Wu : Finset (OMA.S_mo_471291.Vert k) :=
    Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
      (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w)
  let Wx : Finset (Fin (4 * k) → Bool) :=
    (cubeOn Finset.univ).filter (fun x => (fun i => if i ∈ J then x i else false) = w)
  have hu_inter : ∀ u ∈ Wu, u.1 ∩ J = A := by
    intro u hu
    simp only [Wu, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    ext i
    have hpi := congr_fun hu i
    by_cases hiJ : i ∈ J
    · simp only [hiJ, true_and] at hpi
      simp only [Finset.mem_inter, hiJ, and_true, A, Finset.mem_filter, true_and]
      rw [← hpi, decide_eq_true_iff]
    · simp [A, hiJ]
  have hx_inter : ∀ x ∈ Wx, boolEquivFinset (4 * k) x ∩ J = A := by
    intro x hx
    simp only [Wx, cubeOn_univ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    ext i
    have hpi := congr_fun hx i
    by_cases hiJ : i ∈ J
    · simp only [hiJ, ↓reduceIte] at hpi
      simp only [Finset.mem_inter, boolEquivFinset, Equiv.coe_fn_mk, Finset.mem_filter,
        Finset.mem_univ, true_and, hiJ, and_true, A, hpi]
    · simp [A, hiJ]
  have hWx_bi :
      (Finset.range (s + 1)).biUnion
        (fun j => Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j)) ⊆ Wx := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact (Finset.mem_filter.mp hxj).1
  have hWx_disj :
      Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ)
        (fun j => Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j)) := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (by omega)
  have hRHS_lb :
      ∑ j ∈ Finset.range (s + 1),
        ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
          muK Finset.univ x * liftVert f x ≤
        ∑ x ∈ Wx, muK Finset.univ x * liftVert f x := by
    rw [← Finset.sum_biUnion hWx_disj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hWx_bi ?_
    intro x _ _
    exact mul_nonneg (muK_nonneg Finset.univ x) (liftVert_bounds f hf x).1
  have hstep_j :
      ∀ j ∈ Finset.range (s + 1),
        ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) ≤
          ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
            muK Finset.univ x * liftVert f x := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≤ k := le_trans hjs hsk
    have hch_pos : (0 : ℝ) < (Nat.choose (k + j) k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ k + j)
    have hch4k_pos : (0 : ℝ) < (Nat.choose (4 * k) k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ 4 * k)
    have hterm_ge :
        ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
          muK Finset.univ x * liftVert f x ≥
        ((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
          ∑ u ∈ Wu,
            ((Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j ∧
              u.1 ⊆ boolEquivFinset (4 * k) x)).card : ℝ) * f u := by
      have h1 :
          ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
            muK Finset.univ x * liftVert f x ≥
          ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
            ((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
              ∑ u ∈ Wu, (if u.1 ⊆ boolEquivFinset (4 * k) x then f u else 0) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxcard : (boolEquivFinset (4 * k) x).card = k + j := (Finset.mem_filter.mp hx).2
        have hmu : muK Finset.univ x = (1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) := by
          rw [muK_univ_eq, hxcard]
          have hsub : 4 * k - (k + j) = 3 * k - j := by omega
          rw [hsub]
        have hlift :
            ((Nat.choose (k + j) k : ℝ))⁻¹ *
                ∑ u ∈ Wu, (if u.1 ⊆ boolEquivFinset (4 * k) x then f u else 0) ≤
              liftVert f x := by
          dsimp [liftVert]
          have hX : Finset.univ.filter (fun i => x i = true) = boolEquivFinset (4 * k) x := rfl
          rw [hX, hxcard]
          simp only [show k ≤ k + j by omega, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hch_pos.le)
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Wu) ?_
          intro u _ _
          split_ifs
          · exact (hf u).1
          · rfl
        rw [hmu, mul_assoc]
        exact mul_le_mul_of_nonneg_left hlift (by positivity)
      refine le_trans ?_ h1
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap :
          ∑ u ∈ Wu, ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
              (if u.1 ⊆ boolEquivFinset (4 * k) x then f u else 0) =
            ∑ u ∈ Wu,
              ((Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j ∧
                u.1 ⊆ boolEquivFinset (4 * k) x)).card : ℝ) * f u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hs_eq :
            (Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j)).filter
                (fun x => u.1 ⊆ boolEquivFinset (4 * k) x) =
              Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j ∧
                u.1 ⊆ boolEquivFinset (4 * k) x) := by
          ext x
          simp [Finset.mem_filter, and_assoc]
        rw [hs_eq]
      rw [hswap]
    have hfib_card :
        ∀ u ∈ Wu,
          (Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j ∧
            u.1 ⊆ boolEquivFinset (4 * k) x)).card =
          Nat.choose (3 * k - (m - r)) j := by
      intro u hu
      have huJ := hu_inter u hu
      have hJu_card : (J ∪ u.1).card = m + k - r := by
        have h := Finset.card_union_add_card_inter J u.1
        rw [Finset.inter_comm, huJ, u.2] at h
        have hm_eq : m = J.card := rfl
        have hr_eq : r = A.card := rfl
        omega
      have hJuc_card : (J ∪ u.1)ᶜ.card = 3 * k - (m - r) := by
        rw [Finset.card_compl, Fintype.card_fin, hJu_card]
        omega
      rw [← hJuc_card, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun x _ => boolEquivFinset (4 * k) x \ (J ∪ u.1)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter] at hx
        rcases hx with ⟨hxW, hxc, hux⟩
        have hxJ := hx_inter x hxW
        rw [Finset.mem_powersetCard]
        constructor
        · intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_compl] at hi ⊢
          exact hi.2
        · have hJu_sub_X : (boolEquivFinset (4 * k) x) ∩ (J ∪ u.1) = A ∪ u.1 := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hiX, hiJ | hiu⟩
              · left
                rw [← hxJ]
                exact Finset.mem_inter.mpr ⟨hiX, hiJ⟩
              · right
                exact hiu
            · rintro (hiA | hiu)
              · have hiJ : i ∈ J := hAJ hiA
                have hiX : i ∈ boolEquivFinset (4 * k) x := by
                  have hmem : i ∈ boolEquivFinset (4 * k) x ∩ J := hxJ.symm ▸ hiA
                  exact (Finset.mem_inter.mp hmem).1
                exact ⟨hiX, Or.inl hiJ⟩
              · exact ⟨hux hiu, Or.inr hiu⟩
          have hAu_card : (A ∪ u.1).card = k := by
            have hAu : A ⊆ u.1 := by
              rw [← huJ]
              exact Finset.inter_subset_left
            rw [Finset.union_eq_right.mpr hAu, u.2]
          have hpart := Finset.card_sdiff_add_card_inter (boolEquivFinset (4 * k) x) (J ∪ u.1)
          rw [hJu_sub_X, hAu_card, hxc] at hpart
          omega
      · intro x₁ hx₁ x₂ hx₂ hdiff
        simp only [Finset.mem_filter] at hx₁ hx₂
        have hxJ1 := hx_inter x₁ hx₁.1
        have hxJ2 := hx_inter x₂ hx₂.1
        apply (boolEquivFinset (4 * k)).injective
        ext i
        by_cases hiJ : i ∈ J
        · have h1 : i ∈ boolEquivFinset (4 * k) x₁ ↔ i ∈ A := by
            rw [← hxJ1]; simp [hiJ]
          have h2 : i ∈ boolEquivFinset (4 * k) x₂ ↔ i ∈ A := by
            rw [← hxJ2]; simp [hiJ]
          exact h1.trans h2.symm
        · by_cases hiu : i ∈ u.1
          · simp [hx₁.2.2 hiu, hx₂.2.2 hiu]
          · have := Finset.ext_iff.mp hdiff i
            simpa [Finset.mem_sdiff, hiJ, hiu] using this
      · intro Z hZ
        rcases Finset.mem_powersetCard.mp hZ with ⟨hZsub, hZcard⟩
        let X := u.1 ∪ A ∪ Z
        let x := (boolEquivFinset (4 * k)).symm X
        have hX_eq : boolEquivFinset (4 * k) x = X :=
          (boolEquivFinset (4 * k)).apply_symm_apply X
        have hAu : A ⊆ u.1 := by rw [← huJ]; exact Finset.inter_subset_left
        have hdisj_uZ : Disjoint u.1 Z := by
          rw [Finset.disjoint_left]
          intro i hiu hiZ
          have := hZsub hiZ
          simp only [Finset.mem_compl, Finset.mem_union, not_or] at this
          exact this.2 hiu
        have hdisj_AZ : Disjoint A Z := by
          rw [Finset.disjoint_left]
          intro i hiA hiZ
          have := hZsub hiZ
          simp only [Finset.mem_compl, Finset.mem_union, not_or] at this
          exact this.1 (hAJ hiA)
        have hXcard : X.card = k + j := by
          have h1 : u.1 ∪ A = u.1 := Finset.union_eq_left.mpr hAu
          rw [show X = u.1 ∪ A ∪ Z by rfl, h1, Finset.card_union_of_disjoint hdisj_uZ, u.2, hZcard]
        have hxW : x ∈ Wx := by
          simp only [Wx, cubeOn_univ, Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          by_cases hiJ : i ∈ J
          · simp only [hiJ, ↓reduceIte]
            have hiZ : i ∉ Z := fun h => by
              have := hZsub h
              simp only [Finset.mem_compl, Finset.mem_union, not_or] at this
              exact this.1 hiJ
            have hiuA : i ∈ u.1 ∪ A ↔ w i = true := by
              rw [Finset.union_eq_left.mpr hAu]
              have h := congr_fun (Finset.mem_filter.mp hu).2 i
              simp only [hiJ, true_and] at h
              rw [← h, decide_eq_true_iff]
            have hxi : x i = decide (i ∈ X) := rfl
            rw [hxi]
            have hiX : i ∈ X ↔ w i = true := by
              simp only [X, Finset.mem_union, hiZ, or_false]
              rw [← Finset.mem_union]
              exact hiuA
            cases hwi : w i <;> simp_all
          · have hw0 : w i = false := by
              simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hwJ
              exact hwJ i hiJ
            simp [hiJ, hw0]
        refine ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter, hxW, hX_eq, hXcard, true_and]
          intro i hiu
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hiu)
        · rw [hX_eq]
          ext i
          simp only [Finset.mem_sdiff, X, Finset.mem_union]
          constructor
          · rintro ⟨(hiu | hiA) | hiZ, hiJu⟩
            · exact False.elim (hiJu (Or.inr hiu))
            · exact False.elim (hiJu (Or.inl (hAJ hiA)))
            · exact hiZ
          · intro hiZ
            have hiJu : ¬ (i ∈ J ∨ i ∈ u.1) := by
              have := hZsub hiZ
              simpa [Finset.mem_compl, Finset.mem_union] using this
            exact ⟨Or.inr hiZ, hiJu⟩
    have hcoeff_ge :
        ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) ≤
          ((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
            (Nat.choose (3 * k - (m - r)) j : ℝ) := by
      have hdesc_pos : (0 : ℝ) < ((3 * k).descFactorial j : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr (by omega : j ≤ 3 * k)
      have hchoose_eq :
          (Nat.choose (4 * k) k : ℝ) * (Nat.choose (3 * k - (m - r)) j : ℝ) *
              ((3 * k).descFactorial j : ℝ) =
            (Nat.choose (4 * k) (k + j) : ℝ) * (Nat.choose (k + j) k : ℝ) *
              ((3 * k - (m - r)).descFactorial j : ℝ) := by
        have h1 := choose_mul_choose_k_add_j (by omega : j ≤ 3 * k)
        have h2 :
            Nat.choose (3 * k - (m - r)) j * (3 * k).descFactorial j =
              Nat.choose (3 * k) j * (3 * k - (m - r)).descFactorial j := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
          ring
        have hnat :
            Nat.choose (4 * k) k * Nat.choose (3 * k - (m - r)) j * (3 * k).descFactorial j =
              Nat.choose (4 * k) (k + j) * Nat.choose (k + j) k *
                (3 * k - (m - r)).descFactorial j := by
          calc
            Nat.choose (4 * k) k * Nat.choose (3 * k - (m - r)) j * (3 * k).descFactorial j
              = Nat.choose (4 * k) k * (Nat.choose (3 * k - (m - r)) j * (3 * k).descFactorial j) := by
                ring
            _ = Nat.choose (4 * k) k * (Nat.choose (3 * k) j * (3 * k - (m - r)).descFactorial j) := by
                rw [h2]
            _ = (Nat.choose (4 * k) k * Nat.choose (3 * k) j) * (3 * k - (m - r)).descFactorial j := by
                ring
            _ = Nat.choose (4 * k) (k + j) * Nat.choose (k + j) k * (3 * k - (m - r)).descFactorial j := by
                rw [h1]
        exact_mod_cast hnat
      have hdesc_rat := descFactorial_ratio_ge hk100 hm2k hr_le_m hjs
      have hsub_eq : 4 * k - (k + j) = 3 * k - j := by omega
      have hid :
          ((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
              (Nat.choose (3 * k - (m - r)) j : ℝ) =
            ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) *
              (((3 * k - (m - r)).descFactorial j : ℝ) / ((3 * k).descFactorial j : ℝ)) := by
        rw [pBin, hsub_eq]
        field_simp
        nlinarith [hchoose_eq]
      rw [hid]
      have hhalf : (1 / 2 : ℝ) ≤ ((3 * k - (m - r)).descFactorial j : ℝ) / ((3 * k).descFactorial j : ℝ) := by
        rw [le_div_iff₀ hdesc_pos]
        linarith
      have hpf : 0 ≤ ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) :=
        mul_nonneg (inv_nonneg.mpr hch4k_pos.le) (pBin_nonneg k (k + j))
      exact mul_le_mul_of_nonneg_left hhalf hpf
    have hsum_con :
        ∑ u ∈ Wu,
          ((Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j ∧
            u.1 ⊆ boolEquivFinset (4 * k) x)).card : ℝ) * f u =
          (Nat.choose (3 * k - (m - r)) j : ℝ) * ∑ u ∈ Wu, f u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hfib_card u hu]
    rw [hsum_con] at hterm_ge
    have hsum_f_nonneg : 0 ≤ ∑ u ∈ Wu, f u :=
      Finset.sum_nonneg fun u _ => (hf u).1
    calc
      ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) * ∑ u ∈ Wu, f u
        ≤ (((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
            (Nat.choose (3 * k - (m - r)) j : ℝ)) * ∑ u ∈ Wu, f u :=
          mul_le_mul_of_nonneg_right hcoeff_ge hsum_f_nonneg
      _ = ((1 / 4 : ℝ) ^ (k + j) * (3 / 4 : ℝ) ^ (3 * k - j) * ((Nat.choose (k + j) k : ℝ))⁻¹) *
            ((Nat.choose (3 * k - (m - r)) j : ℝ) * ∑ u ∈ Wu, f u) := by ring
      _ ≤ ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
            muK Finset.univ x * liftVert f x := hterm_ge
  have hsum_j :
      ((Nat.choose (4 * k) k : ℝ))⁻¹ * (∑ j ∈ Finset.range (s + 1), pBin k (k + j)) *
          (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) ≤
        ∑ x ∈ Wx, muK Finset.univ x * liftVert f x := by
    have hmul_j :
        ((Nat.choose (4 * k) k : ℝ))⁻¹ * (∑ j ∈ Finset.range (s + 1), pBin k (k + j)) *
            (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) =
          ∑ j ∈ Finset.range (s + 1),
            ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) := by
      have h1 :
          ((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ j ∈ Finset.range (s + 1), pBin k (k + j) =
            ∑ j ∈ Finset.range (s + 1), ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) :=
        Finset.mul_sum _ _ _
      have h2 :
          (∑ j ∈ Finset.range (s + 1), ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j)) *
              (1 / 2 : ℝ) =
            ∑ j ∈ Finset.range (s + 1), ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) :=
        Finset.sum_mul _ _ _
      have h3 :
          (∑ j ∈ Finset.range (s + 1), ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ)) *
              (∑ u ∈ Wu, f u) =
            ∑ j ∈ Finset.range (s + 1),
              ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) :=
        Finset.sum_mul _ _ _
      rw [h1, h2, h3]
    calc
      ((Nat.choose (4 * k) k : ℝ))⁻¹ * (∑ j ∈ Finset.range (s + 1), pBin k (k + j)) *
          (1 / 2 : ℝ) * (∑ u ∈ Wu, f u)
        = ∑ j ∈ Finset.range (s + 1),
            ((Nat.choose (4 * k) k : ℝ))⁻¹ * pBin k (k + j) * (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) := hmul_j
      _ ≤ ∑ j ∈ Finset.range (s + 1),
            ∑ x ∈ Wx.filter (fun x => (boolEquivFinset (4 * k) x).card = k + j),
              muK Finset.univ x * liftVert f x :=
          Finset.sum_le_sum hstep_j
      _ ≤ ∑ x ∈ Wx, muK Finset.univ x * liftVert f x := hRHS_lb
  have hpbin := sum_pBin_ge hk100
  have hL_nonneg : 0 ≤ ((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u := by
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
    exact Finset.sum_nonneg fun u _ => (hf u).1
  have hnum : (1 / 40 : ℝ) * (((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u) ≤
      ∑ x ∈ Wx, muK Finset.univ x * liftVert f x := by
    calc
      (1 / 40 : ℝ) * (((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u)
        ≤ ((3 / 52 : ℝ) * (1 / 2 : ℝ)) * (((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) hL_nonneg
      _ ≤ ((∑ j ∈ Finset.range (s + 1), pBin k (k + j)) * (1 / 2 : ℝ)) *
            (((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpbin (by norm_num)) hL_nonneg
      _ = ((Nat.choose (4 * k) k : ℝ))⁻¹ * (∑ j ∈ Finset.range (s + 1), pBin k (k + j)) *
            (1 / 2 : ℝ) * (∑ u ∈ Wu, f u) := by ring
      _ ≤ ∑ x ∈ Wx, muK Finset.univ x * liftVert f x := hsum_j
  change ((Nat.choose (4 * k) k : ℝ))⁻¹ * ∑ u ∈ Wu, f u ≤
      40 * ∑ x ∈ Wx, muK Finset.univ x * liftVert f x
  linarith


end UpDownPart

namespace KleitmanPart


open scoped BigOperators

def cubeOn {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i, i ∉ S → x i = false)

noncomputable def muOn {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (1 / 4 : ℝ) else (3 / 4 : ℝ)

lemma muOn_nonneg {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : 0 ≤ muOn S x := by
  refine Finset.prod_nonneg ?_
  intro i _
  split_ifs <;> norm_num

private lemma cubeOn_empty (n : ℕ) :
    cubeOn (∅ : Finset (Fin n)) = {fun _ => false} := by
  ext x
  simp [cubeOn, funext_iff]

private lemma sum_cubeOn_insert {n : ℕ} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (F : (Fin n → Bool) → ℝ) :
    ∑ x ∈ cubeOn (insert a S), F x =
      ∑ x ∈ cubeOn S, (F x + F (Function.update x a true)) := by
  have hsub : cubeOn S ⊆ cubeOn (insert a S) := by
    intro x hx
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hx ⊢
    intro i hi
    exact hx i hi.2
  have himg : (cubeOn S).image (fun x => Function.update x a true) ⊆ cubeOn (insert a S) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hx ⊢
    intro i hi
    rw [Function.update_of_ne hi.1]
    exact hx i hi.2
  have hdisj : Disjoint (cubeOn S) ((cubeOn S).image (fun x => Function.update x a true)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy2 with ⟨x, _, rfl⟩
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
    have h1 := hy1 a ha
    simp [Function.update_self] at h1
  have hunion :
      cubeOn (insert a S) =
        cubeOn S ∪ (cubeOn S).image (fun x => Function.update x a true) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hsub himg)
    intro y hy
    simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or] at hy
    rw [Finset.mem_union]
    cases hya : y a with
    | false =>
      left
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      by_cases hia : i = a
      · subst hia; exact hya
      · exact hy i ⟨hia, hi⟩
    | true =>
      right
      refine Finset.mem_image.mpr ⟨Function.update y a false, ?_, ?_⟩
      · simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        by_cases hia : i = a
        · subst hia; simp [Function.update_self]
        · rw [Function.update_of_ne hia]
          exact hy i ⟨hia, hi⟩
      · ext i
        by_cases hia : i = a
        · subst hia; simp [Function.update_self, hya]
        · simp [Function.update_of_ne hia]
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun x hx y hy hxy => ?_), ← Finset.sum_add_distrib]
  simp only [Finset.mem_coe, cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  ext i
  by_cases hia : i = a
  · rw [hia, hx a ha, hy a ha]
  · have := congr_fun hxy i
    simpa [Function.update_of_ne hia] using this

private lemma sum_muOn_insert {n : ℕ} {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S)
    (h : (Fin n → Bool) → ℝ) :
    ∑ x ∈ cubeOn (insert a S), muOn (insert a S) x * h x =
      ∑ x ∈ cubeOn S,
        muOn S x * ((3 / 4 : ℝ) * h x + (1 / 4 : ℝ) * h (Function.update x a true)) := by
  rw [sum_cubeOn_insert ha]
  refine Finset.sum_congr rfl ?_
  intro x hx
  simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxa : x a = false := hx a ha
  have hmu0 : muOn (insert a S) x = (3 / 4 : ℝ) * muOn S x := by
    simp [muOn, Finset.prod_insert ha, hxa]
  have hmu1 : muOn (insert a S) (Function.update x a true) = (1 / 4 : ℝ) * muOn S x := by
    simp only [muOn, Finset.prod_insert ha, Function.update_self, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [Function.update_of_ne hia]
  rw [hmu0, hmu1]
  ring

lemma muOn_sum_one {n : ℕ} (S : Finset (Fin n)) : ∑ x ∈ cubeOn S, muOn S x = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [cubeOn_empty, muOn]
  | @insert a S ha ih =>
    have h1 :
        ∑ x ∈ cubeOn (insert a S), muOn (insert a S) x =
          ∑ x ∈ cubeOn (insert a S), muOn (insert a S) x * 1 := by
      simp
    rw [h1, sum_muOn_insert ha (fun _ => 1)]
    have hadd : (3 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * 1 = 1 := by norm_num
    simp_rw [hadd, mul_one]
    exact ih

private def slice {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Fin 4) (r : Fin 4) :
    Fin n → Bool :=
  fun i => decide (i ∈ S ∧ z i = r)

private lemma slice_mem_cubeOn {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Fin 4) (r : Fin 4) :
    slice S z r ∈ cubeOn S := by
  simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi
  simp [slice, hi]

private def fiberFun {n : ℕ} (S : Finset (Fin n)) (r : Fin 4) (x : Fin n → Bool)
    (i : Fin n) : Finset (Fin 4) :=
  if i ∈ S then (if x i then {r} else Finset.univ.erase r) else Finset.univ

private lemma fiber_card_eq {n : ℕ} (S : Finset (Fin n)) (r : Fin 4)
    {x : Fin n → Bool} (hx : x ∈ cubeOn S) :
    ((Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r = x)).card : ℝ) =
      (4 : ℝ) ^ n * muOn S x := by
  have hset :
      Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r = x) =
        Fintype.piFinset (fiberFun S r x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiberFun,
      funext_iff, slice]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hzi := h i
        cases hxi : x i <;> simp_all
      · simp [hi]
    · intro h i
      by_cases hi : i ∈ S
      · have hzi := h i
        simp only [hi, ↓reduceIte] at hzi
        cases hxi : x i <;> simp_all
      · simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hi, hx i hi]
  rw [hset, Fintype.card_piFinset, Nat.cast_prod]
  have hpow : (4 : ℝ) ^ n = ∏ _i : Fin n, (4 : ℝ) := by simp
  have hmu :
      muOn S x =
        ∏ i : Fin n, if i ∈ S then (if x i then (1 / 4 : ℝ) else (3 / 4 : ℝ)) else 1 := by
    symm
    rw [Finset.prod_ite_mem, Finset.univ_inter, muOn]
  rw [hpow, hmu, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hi : i ∈ S
  · cases hxi : x i <;> (simp [fiberFun, hi, hxi]; try norm_num)
  · simp [fiberFun, hi]

lemma muOn_intersecting_le_quarter {n : ℕ} (S : Finset (Fin n)) (T : Finset (Fin n → Bool))
    (hTsub : T ⊆ cubeOn S)
    (hTint : ∀ x ∈ T, ∀ y ∈ T, ∃ i ∈ S, x i = true ∧ y i = true) :
    ∑ x ∈ T, muOn S x ≤ 1 / 4 := by
  have hslice_le :
      ∀ z : Fin n → Fin 4,
        (Finset.univ.filter (fun r : Fin 4 => slice S z r ∈ T)).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    rcases hTint (slice S z r₁) hr₁ (slice S z r₂) hr₂ with ⟨i, _, hi₁, hi₂⟩
    simp only [slice, decide_eq_true_eq] at hi₁ hi₂
    exact hi₁.2.symm.trans hi₂.2
  have hdouble :
      ∑ r : Fin 4, ((Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r ∈ T)).card : ℝ) ≤
        (4 : ℝ) ^ n := by
    have h1 :
        ∑ r : Fin 4, ((Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r ∈ T)).card : ℝ) =
          ∑ z : Fin n → Fin 4,
            ((Finset.univ.filter (fun r : Fin 4 => slice S z r ∈ T)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    rw [h1]
    calc
      ∑ z : Fin n → Fin 4,
          ((Finset.univ.filter (fun r : Fin 4 => slice S z r ∈ T)).card : ℝ)
        ≤ ∑ _z : Fin n → Fin 4, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro z _
          exact_mod_cast hslice_le z
      _ = (4 : ℝ) ^ n := by simp
  have hfib :
      ∀ r : Fin 4,
        ((Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r ∈ T)).card : ℝ) =
          (4 : ℝ) ^ n * ∑ x ∈ T, muOn S x := by
    intro r
    have hbi :
        Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r ∈ T) =
          T.biUnion (fun x => Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r = x)) := by
      ext z
      simp [eq_comm]
    have hdisj :
        Set.PairwiseDisjoint (T : Set (Fin n → Bool))
          (fun x => Finset.univ.filter (fun z : Fin n → Fin 4 => slice S z r = x)) := by
      intro x _ y _ hxy
      simp only [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact hxy (hz1.symm.trans hz2)
    rw [hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact fiber_card_eq S r (hTsub hx)
  simp_rw [hfib] at hdouble
  have hsumr :
      ∑ _r : Fin 4, (4 : ℝ) ^ n * ∑ x ∈ T, muOn S x =
        4 * ((4 : ℝ) ^ n * ∑ x ∈ T, muOn S x) := by
    simp
  rw [hsumr] at hdouble
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  nlinarith

lemma harris_kleitman_antitone {n : ℕ} (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ)
    (hf : ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S, (∀ i ∈ S, x i = true → y i = true) → f y ≤ f x)
    (hg : ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S, (∀ i ∈ S, x i = true → y i = true) → g y ≤ g x) :
    (∑ x ∈ cubeOn S, muOn S x * f x) * (∑ x ∈ cubeOn S, muOn S x * g x) ≤
      ∑ x ∈ cubeOn S, muOn S x * (f x * g x) := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    simp [cubeOn_empty, muOn]
  | @insert a S ha ih =>
    let F : (Fin n → Bool) → ℝ :=
      fun x => (3 / 4 : ℝ) * f x + (1 / 4 : ℝ) * f (Function.update x a true)
    let G : (Fin n → Bool) → ℝ :=
      fun x => (3 / 4 : ℝ) * g x + (1 / 4 : ℝ) * g (Function.update x a true)
    have hsub : ∀ x ∈ cubeOn S, x ∈ cubeOn (insert a S) := by
      intro x hx
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hx ⊢
      exact fun i hi => hx i hi.2
    have hup : ∀ x ∈ cubeOn S, Function.update x a true ∈ cubeOn (insert a S) := by
      intro x hx
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hx ⊢
      intro i hi
      rw [Function.update_of_ne hi.1]
      exact hx i hi.2
    have hanti :
        ∀ (u : (Fin n → Bool) → ℝ),
          (∀ x ∈ cubeOn (insert a S), ∀ y ∈ cubeOn (insert a S),
            (∀ i ∈ insert a S, x i = true → y i = true) → u y ≤ u x) →
          ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S, (∀ i ∈ S, x i = true → y i = true) →
            (3 / 4 : ℝ) * u y + (1 / 4 : ℝ) * u (Function.update y a true) ≤
              (3 / 4 : ℝ) * u x + (1 / 4 : ℝ) * u (Function.update x a true) := by
      intro u hu x hx y hy hxy
      have hxa : x a = false := by
        simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx a ha
      have h0 : u y ≤ u x := by
        refine hu x (hsub x hx) y (hsub y hy) ?_
        intro i hi hxi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [hxa] at hxi
        · exact hxy i hiS hxi
      have h1 : u (Function.update y a true) ≤ u (Function.update x a true) := by
        refine hu (Function.update x a true) (hup x hx) (Function.update y a true) (hup y hy) ?_
        intro i hi hxi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [Function.update_self]
        · have hia : i ≠ a := fun h => ha (h ▸ hiS)
          rw [Function.update_of_ne hia] at hxi ⊢
          exact hxy i hiS hxi
      linarith
    have hih := ih F G (hanti f hf) (hanti g hg)
    rw [sum_muOn_insert ha f, sum_muOn_insert ha g, sum_muOn_insert ha (fun x => f x * g x)]
    refine le_trans hih (Finset.sum_le_sum ?_)
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (muOn_nonneg S x)
    have hxa : x a = false := by
      simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx a ha
    have hstep : ∀ i ∈ insert a S, x i = true → Function.update x a true i = true := by
      intro i hi hxi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · simp [Function.update_self]
      · have hia : i ≠ a := fun h => ha (h ▸ hiS)
        simpa [Function.update_of_ne hia] using hxi
    have hf1 : f (Function.update x a true) ≤ f x :=
      hf x (hsub x hx) (Function.update x a true) (hup x hx) hstep
    have hg1 : g (Function.update x a true) ≤ g x :=
      hg x (hsub x hx) (Function.update x a true) (hup x hx) hstep
    have hdiff :
        ((3 / 4 : ℝ) * (f x * g x) +
          (1 / 4 : ℝ) * (f (Function.update x a true) * g (Function.update x a true))) -
          F x * G x =
          (3 / 16 : ℝ) * (f x - f (Function.update x a true)) *
            (g x - g (Function.update x a true)) := by
      dsimp [F, G]
      ring
    have hnonneg :
        0 ≤ (3 / 16 : ℝ) * (f x - f (Function.update x a true)) *
          (g x - g (Function.update x a true)) := by
      positivity [sub_nonneg.mpr hf1, sub_nonneg.mpr hg1]
    linarith

private lemma harris_kleitman_antitone_prod {n m : ℕ} (S : Finset (Fin n))
    (f : Fin m → (Fin n → Bool) → ℝ)
    (hf_nonneg : ∀ k, ∀ x ∈ cubeOn S, 0 ≤ f k x)
    (hf_anti : ∀ k, ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S,
      (∀ i ∈ S, x i = true → y i = true) → f k y ≤ f k x) :
    ∏ k : Fin m, (∑ x ∈ cubeOn S, muOn S x * f k x) ≤
      ∑ x ∈ cubeOn S, muOn S x * (∏ k : Fin m, f k x) := by
  induction m with
  | zero =>
    simp [muOn_sum_one S]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ]
    let g : (Fin n → Bool) → ℝ := fun x => ∏ k : Fin m, f k.succ x
    have hg_nonneg : ∀ x ∈ cubeOn S, 0 ≤ g x := fun x hx =>
      Finset.prod_nonneg fun k _ => hf_nonneg k.succ x hx
    have hg_anti : ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S,
        (∀ i ∈ S, x i = true → y i = true) → g y ≤ g x := by
      intro x hx y hy hxy
      refine Finset.prod_le_prod (fun k _ => hf_nonneg k.succ y hy) ?_
      intro k _
      exact hf_anti k.succ x hx y hy hxy
    have hf0_sum_nonneg : 0 ≤ ∑ x ∈ cubeOn S, muOn S x * f 0 x :=
      Finset.sum_nonneg fun x hx => mul_nonneg (muOn_nonneg S x) (hf_nonneg 0 x hx)
    have hih := ih (fun k => f k.succ) (fun k => hf_nonneg k.succ) (fun k => hf_anti k.succ)
    calc
      (∑ x ∈ cubeOn S, muOn S x * f 0 x) * ∏ k : Fin m, ∑ x ∈ cubeOn S, muOn S x * f k.succ x
        ≤ (∑ x ∈ cubeOn S, muOn S x * f 0 x) * ∑ x ∈ cubeOn S, muOn S x * g x :=
          mul_le_mul_of_nonneg_left hih hf0_sum_nonneg
      _ ≤ ∑ x ∈ cubeOn S, muOn S x * (f 0 x * g x) :=
          harris_kleitman_antitone S (f 0) g (hf_anti 0) hg_anti

private def upClosure {n : ℕ} (S : Finset (Fin n)) (A : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  (cubeOn S).filter (fun y => ∃ x ∈ A, ∀ i ∈ S, x i = true → y i = true)

lemma five_intersecting_uncovered {n : ℕ} (S : Finset (Fin n))
    (T : Fin 5 → Finset (Fin n → Bool))
    (hTsub : ∀ k, T k ⊆ cubeOn S)
    (hTint : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, ∃ i ∈ S, x i = true ∧ y i = true) :
    (243 / 1024 : ℝ) ≤
      ∑ x ∈ (cubeOn S \ Finset.biUnion Finset.univ T), muOn S x := by
  classical
  let U : Fin 5 → Finset (Fin n → Bool) := fun k => upClosure S (T k)
  have hTU : ∀ k, T k ⊆ U k := by
    intro k x hx
    simp only [U, upClosure, Finset.mem_filter]
    exact ⟨hTsub k hx, x, hx, fun _ _ h => h⟩
  have hUsub : ∀ k, U k ⊆ cubeOn S := by
    intro k y hy
    simp only [U, upClosure, Finset.mem_filter] at hy
    exact hy.1
  have hUint : ∀ k, ∀ y₁ ∈ U k, ∀ y₂ ∈ U k, ∃ i ∈ S, y₁ i = true ∧ y₂ i = true := by
    intro k y₁ hy₁ y₂ hy₂
    simp only [U, upClosure, Finset.mem_filter] at hy₁ hy₂
    rcases hy₁.2 with ⟨x₁, hx₁, h1⟩
    rcases hy₂.2 with ⟨x₂, hx₂, h2⟩
    rcases hTint k x₁ hx₁ x₂ hx₂ with ⟨i, hiS, hi1, hi2⟩
    exact ⟨i, hiS, h1 i hiS hi1, h2 i hiS hi2⟩
  let f : Fin 5 → (Fin n → Bool) → ℝ := fun k x => if x ∈ U k then 0 else 1
  have hf_nonneg : ∀ k, ∀ x ∈ cubeOn S, 0 ≤ f k x := by
    intro k x _
    dsimp [f]
    split_ifs <;> norm_num
  have hf_anti : ∀ k, ∀ x ∈ cubeOn S, ∀ y ∈ cubeOn S,
      (∀ i ∈ S, x i = true → y i = true) → f k y ≤ f k x := by
    intro k x _ y hy hxy
    dsimp [f]
    by_cases hyU : y ∈ U k
    · simp only [hyU, ↓reduceIte]
      split_ifs <;> norm_num
    · have hxU : x ∉ U k := by
        intro hxU
        apply hyU
        simp only [U, upClosure, Finset.mem_filter] at hxU ⊢
        rcases hxU.2 with ⟨z, hz, hzx⟩
        exact ⟨hy, z, hz, fun i hiS hzi => hxy i hiS (hzx i hiS hzi)⟩
      simp [hyU, hxU]
  have hfactor : ∀ k : Fin 5, (3 / 4 : ℝ) ≤ ∑ x ∈ cubeOn S, muOn S x * f k x := by
    intro k
    have hsplit :
        ∑ x ∈ cubeOn S, muOn S x * f k x =
          ∑ x ∈ cubeOn S, muOn S x - ∑ x ∈ U k, muOn S x := by
      have hite :
          ∑ x ∈ cubeOn S, muOn S x * f k x =
            ∑ x ∈ cubeOn S, (muOn S x - if x ∈ U k then muOn S x else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        dsimp [f]
        split_ifs <;> ring
      rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hUsub k)]
    rw [hsplit, muOn_sum_one S]
    linarith [muOn_intersecting_le_quarter S (U k) (hUsub k) (hUint k)]
  have hhk := harris_kleitman_antitone_prod S f hf_nonneg hf_anti
  have hlhs : (243 / 1024 : ℝ) ≤ ∏ k : Fin 5, ∑ x ∈ cubeOn S, muOn S x * f k x := by
    have hpow : (243 / 1024 : ℝ) = ∏ _k : Fin 5, (3 / 4 : ℝ) := by norm_num
    rw [hpow]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) (fun k _ => hfactor k)
  have hrhs :
      ∑ x ∈ cubeOn S, muOn S x * (∏ k : Fin 5, f k x) ≤
        ∑ x ∈ (cubeOn S \ Finset.biUnion Finset.univ T), muOn S x := by
    calc
      ∑ x ∈ cubeOn S, muOn S x * (∏ k : Fin 5, f k x)
        ≤ ∑ x ∈ cubeOn S,
            (if x ∉ Finset.biUnion Finset.univ T then muOn S x else 0) := by
          refine Finset.sum_le_sum ?_
          intro x _
          by_cases hxT : x ∈ Finset.biUnion Finset.univ T
          · simp only [hxT, not_true_eq_false, ↓reduceIte]
            rcases Finset.mem_biUnion.mp hxT with ⟨k, _, hxk⟩
            have hprod0 : ∏ j : Fin 5, f j x = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, hTU k hxk])
            rw [hprod0, mul_zero]
          · simp only [hxT, not_false_eq_true, ↓reduceIte]
            refine mul_le_of_le_one_right (muOn_nonneg S x) ?_
            exact Finset.prod_le_one (fun j _ => by dsimp [f]; split_ifs <;> norm_num)
              (fun j _ => by dsimp [f]; split_ifs <;> norm_num)
      _ = ∑ x ∈ (cubeOn S \ Finset.biUnion Finset.univ T), muOn S x := by
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp [Finset.mem_sdiff]
  exact le_trans hlhs (le_trans hhk hrhs)

private lemma pow_sub_le_descFactorial {a m r : ℕ} (hrm : r ≤ m) :
    (a - m) ^ r ≤ a.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    refine Nat.mul_le_mul ?_ (ih (Nat.le_of_succ_le hrm))
    exact Nat.sub_le_sub_left (Nat.le_of_succ_le hrm) a

private lemma descFactorial_le_pow (a m : ℕ) : a.descFactorial m ≤ a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le a m) ih

private lemma descFactorial_mul_factorial {N m : ℕ} (hm : m ≤ N) :
    N.descFactorial m * Nat.factorial (N - m) = Nat.factorial N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ N := Nat.le_of_succ_le hm
    have hpos : 0 < N - m := Nat.sub_pos_of_lt hm
    rw [Nat.descFactorial_succ, mul_assoc]
    have hfac : (N - m) * Nat.factorial (N - (m + 1)) = Nat.factorial (N - m) := by
      rw [← Nat.sub_sub, ← Nat.mul_factorial_pred hpos.ne']
    rw [mul_left_comm, hfac]
    exact ih hm'

private lemma choose_sub_mul_descFactorial {N K m r : ℕ}
    (hKN : K ≤ N) (hrK : r ≤ K) (hrm : r ≤ m) (hmrNK : m - r ≤ N - K) :
    (N - m).choose (K - r) * N.descFactorial m =
      N.choose K * K.descFactorial r * (N - K).descFactorial (m - r) := by
  have hmN : m ≤ N := by omega
  have hKrNm : K - r ≤ N - m := by omega
  have hrem : (N - m) - (K - r) = (N - K) - (m - r) := by omega
  have hpos : 0 < Nat.factorial (K - r) * Nat.factorial ((N - K) - (m - r)) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (N - m).choose (K - r) * N.descFactorial m *
        (Nat.factorial (K - r) * Nat.factorial ((N - K) - (m - r)))
      = ((N - m).choose (K - r) * Nat.factorial (K - r) * Nat.factorial ((N - m) - (K - r))) *
          N.descFactorial m := by
        rw [hrem]; ring
    _ = Nat.factorial (N - m) * N.descFactorial m := by
        rw [Nat.choose_mul_factorial_mul_factorial hKrNm]
    _ = Nat.factorial N := by
        rw [mul_comm, descFactorial_mul_factorial hmN]
    _ = N.choose K * Nat.factorial K * Nat.factorial (N - K) := by
        rw [Nat.choose_mul_factorial_mul_factorial hKN]
    _ = N.choose K * (K.descFactorial r * Nat.factorial (K - r)) *
          ((N - K).descFactorial (m - r) * Nat.factorial ((N - K) - (m - r))) := by
        rw [descFactorial_mul_factorial hrK, descFactorial_mul_factorial hmrNK]
    _ = N.choose K * K.descFactorial r * (N - K).descFactorial (m - r) *
          (Nat.factorial (K - r) * Nat.factorial ((N - K) - (m - r))) := by
        ring

lemma kneser_uncovered_lower_bound {k : ℕ} (hk : 1 ≤ k) (J : Finset (Fin (4 * k)))
    (m : ℕ) (hm : m = J.card) (hmk : 10 * m ^ 2 + 1 ≤ k)
    (W : Finset (Fin (4 * k) → Bool)) (hW : W ⊆ cubeOn J) :
    (9 / 10 : ℝ) * (∑ w ∈ W, muOn J w) ≤
      ((Nat.choose (4 * k) k : ℝ))⁻¹ *
        ((Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
          (fun i => decide (i ∈ J ∧ i ∈ u.1)) ∈ W)).card : ℝ) := by
  have hm_lt_k : m < k := by
    have hsq : m ≤ m ^ 2 := by
      cases m with
      | zero => simp
      | succ m =>
        have : 1 ≤ m + 1 := Nat.succ_pos m
        simp [pow_two]
    omega
  have hm_le_k : m ≤ k := Nat.le_of_lt hm_lt_k
  let proj : OMA.S_mo_471291.Vert k → Fin (4 * k) → Bool :=
    fun u i => decide (i ∈ J ∧ i ∈ u.1)
  have hfib_sum :
      ((Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u ∈ W)).card : ℝ) =
        ∑ w ∈ W, ((Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u = w)).card : ℝ) := by
    have hbi :
        Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u ∈ W) =
          W.biUnion (fun w => Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u = w)) := by
      ext u
      simp [eq_comm]
    have hdisj :
        Set.PairwiseDisjoint (W : Set (Fin (4 * k) → Bool))
          (fun w => Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u = w)) := by
      intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact hne (hu1.symm.trans hu2)
    rw [hbi, Finset.card_biUnion hdisj, Nat.cast_sum]
  rw [hfib_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro w hw
  have hwJ : w ∈ cubeOn J := hW hw
  let A : Finset (Fin (4 * k)) := J.filter (fun i => w i = true)
  let r : ℕ := A.card
  have hAJ : A ⊆ J := Finset.filter_subset _ _
  have hrm : r ≤ m := by rw [hm]; exact Finset.card_le_card hAJ
  have hrk : r ≤ k := le_trans hrm hm_le_k
  have hJc_card : Jᶜ.card = 4 * k - m := by
    rw [Finset.card_compl, Fintype.card_fin, hm]
  have hinter : ∀ u : OMA.S_mo_471291.Vert k, proj u = w → u.1 ∩ J = A := by
    intro u hu
    ext i
    have hpi := congr_fun hu i
    by_cases hiJ : i ∈ J
    · simp only [proj, hiJ, true_and] at hpi
      simp only [Finset.mem_inter, hiJ, and_true, A, Finset.mem_filter, true_and]
      rw [← hpi, decide_eq_true_iff]
    · simp [A, hiJ]
  have hpart_set : ∀ s : Finset (Fin (4 * k)), s ∩ J ∪ s \ J = s := by
    intro s
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  have hfib_card :
      (Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k => proj u = w)).card =
        Nat.choose (4 * k - m) (k - r) := by
    rw [← hJc_card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun u _ => u.1 \ J) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Finset.mem_powersetCard]
      constructor
      · intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_compl] at hi ⊢
        exact hi.2
      · have hpart := Finset.card_inter_add_card_sdiff u.1 J
        rw [hinter u hu, u.2] at hpart
        change r + (u.1 \ J).card = k at hpart
        omega
    · intro u₁ hu₁ u₂ hu₂ hdiff
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      apply Subtype.ext
      rw [← hpart_set u₁.1, ← hpart_set u₂.1, hinter u₁ hu₁, hinter u₂ hu₂, hdiff]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      rcases hB with ⟨hBJc, hBcard⟩
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        have hiJ : i ∈ J := hAJ hiA
        have hiJc : i ∉ J := by simpa [Finset.mem_compl] using hBJc hiB
        exact hiJc hiJ
      have hcardAB : (A ∪ B).card = k := by
        rw [Finset.card_union_of_disjoint hdisjAB]
        change r + B.card = k
        rw [hBcard]
        omega
      refine ⟨⟨A ∪ B, hcardAB⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i
        by_cases hiJ : i ∈ J
        · have hiB : i ∉ B := fun hi => absurd hiJ (by simpa [Finset.mem_compl] using hBJc hi)
          simp [proj, A, hiJ, hiB]
        · have hw0 : w i = false := by
            simp only [cubeOn, Finset.mem_filter, Finset.mem_univ, true_and] at hwJ
            exact hwJ i hiJ
          simp [proj, hiJ, hw0]
      · ext i
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hiAB, hiJ⟩
          rcases Finset.mem_union.mp hiAB with hiA | hiB
          · exact False.elim (hiJ (hAJ hiA))
          · exact hiB
        · intro hiB
          exact ⟨Finset.mem_union_right _ hiB, by simpa [Finset.mem_compl] using hBJc hiB⟩
  rw [hfib_card]
  have hmu_eq : muOn J w = (1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not J (fun i => w i = true)
      (fun i => if w i then (1 / 4 : ℝ) else (3 / 4 : ℝ))
    have h1 :
        ∏ i ∈ J.filter (fun i => w i = true), (if w i then (1 / 4 : ℝ) else (3 / 4 : ℝ)) =
          (1 / 4 : ℝ) ^ r := by
      calc
        ∏ i ∈ J.filter (fun i => w i = true), (if w i then (1 / 4 : ℝ) else (3 / 4 : ℝ))
          = ∏ _i ∈ A, (1 / 4 : ℝ) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp only [A, Finset.mem_filter] at hi
            simp [hi.2]
        _ = (1 / 4 : ℝ) ^ r := by simp [r]
    have hnot_eq : J.filter (fun i => ¬ w i = true) = J \ A := by
      ext i
      by_cases hi : i ∈ J <;> simp [A, hi]
    have hcard_not : (J \ A).card = m - r := by
      have hcard := Finset.card_sdiff_add_card_inter J A
      rw [Finset.inter_eq_right.mpr hAJ, ← hm] at hcard
      change (J \ A).card + r = m at hcard
      omega
    have h2 :
        ∏ i ∈ J.filter (fun i => ¬ w i = true), (if w i then (1 / 4 : ℝ) else (3 / 4 : ℝ)) =
          (3 / 4 : ℝ) ^ (m - r) := by
      calc
        ∏ i ∈ J.filter (fun i => ¬ w i = true), (if w i then (1 / 4 : ℝ) else (3 / 4 : ℝ))
          = ∏ _i ∈ J \ A, (3 / 4 : ℝ) := by
            rw [hnot_eq]
            refine Finset.prod_congr rfl ?_
            intro i hi
            simp only [Finset.mem_sdiff, A, Finset.mem_filter, not_and] at hi
            have hwf : w i = false := Bool.eq_false_iff.mpr (hi.2 hi.1)
            simp [hwf]
        _ = (3 / 4 : ℝ) ^ (m - r) := by
            rw [Finset.prod_const, hcard_not]
    rw [muOn, ← hsplit, h1, h2]
  rw [hmu_eq]
  have hchoose_pos : (0 : ℝ) < (Nat.choose (4 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 4 * k)
  have hnat :=
    choose_sub_mul_descFactorial (by omega : k ≤ 4 * k) hrk hrm (by omega : m - r ≤ 4 * k - k)
  have hnat_ineq :
      Nat.choose (4 * k) k * (k - m) ^ r * (3 * k - m) ^ (m - r) ≤
        Nat.choose (4 * k - m) (k - r) * (4 * k) ^ m := by
    have hdesc1 : (k - m) ^ r ≤ k.descFactorial r := pow_sub_le_descFactorial hrm
    have hdesc2 : (3 * k - m) ^ (m - r) ≤ (3 * k).descFactorial (m - r) := by
      have := pow_sub_le_descFactorial (a := 3 * k) (m := m) (r := m - r) (Nat.sub_le m r)
      exact this
    have hdesc3 : (4 * k).descFactorial m ≤ (4 * k) ^ m := descFactorial_le_pow (4 * k) m
    have h3k : 4 * k - k = 3 * k := by omega
    rw [h3k] at hnat
    calc
      Nat.choose (4 * k) k * (k - m) ^ r * (3 * k - m) ^ (m - r)
        ≤ Nat.choose (4 * k) k * k.descFactorial r * (3 * k).descFactorial (m - r) := by
          gcongr
      _ = Nat.choose (4 * k - m) (k - r) * (4 * k).descFactorial m := hnat.symm
      _ ≤ Nat.choose (4 * k - m) (k - r) * (4 * k) ^ m := by gcongr
  have hreal_ineq :
      ((k : ℝ) - (m : ℝ)) ^ r * (3 * (k : ℝ) - (m : ℝ)) ^ (m - r) * (Nat.choose (4 * k) k : ℝ) ≤
        (Nat.choose (4 * k - m) (k - r) : ℝ) * (4 * (k : ℝ)) ^ m := by
    have hcast :
        ((Nat.choose (4 * k) k * (k - m) ^ r * (3 * k - m) ^ (m - r) : ℕ) : ℝ) ≤
          ((Nat.choose (4 * k - m) (k - r) * (4 * k) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub hm_le_k]
    have h3km : ((3 * k - m : ℕ) : ℝ) = 3 * (k : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ 3 * k), Nat.cast_mul]
      norm_num
    push_cast at hcast
    rw [hkm, h3km] at hcast
    linarith [hcast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h4k_pos : (0 : ℝ) < (4 : ℝ) * k := by linarith
  have h4km_pos : (0 : ℝ) < (4 * (k : ℝ)) ^ m := pow_pos h4k_pos m
  have hkm_nonneg : (0 : ℝ) ≤ (k : ℝ) - m := by
    have : (m : ℝ) ≤ k := by exact_mod_cast hm_le_k
    linarith
  have h1mk_nonneg : 0 ≤ 1 - (m : ℝ) / k := by
    have : (m : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hm_le_k)
    linarith
  have h1mk_le_3k : 1 - (m : ℝ) / k ≤ 1 - (m : ℝ) / (3 * k) := by
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdiv : (m : ℝ) / (3 * k) ≤ (m : ℝ) / k := by
      gcongr
      linarith
    linarith
  have hbern : (9 / 10 : ℝ) ≤ (1 - (m : ℝ) / k) ^ m := by
    have hge_neg2 : (-2 : ℝ) ≤ -((m : ℝ) / k) := by linarith
    have hb := one_add_mul_le_pow hge_neg2 m
    have hm2k : (m : ℝ) ^ 2 / k ≤ 1 / 10 := by
      have h10 : 10 * (m : ℝ) ^ 2 ≤ k := by exact_mod_cast (by omega : 10 * m ^ 2 ≤ k)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hid : 1 + (m : ℝ) * -((m : ℝ) / k) = 1 - (m : ℝ) ^ 2 / k := by ring
    have hadd : 1 + -((m : ℝ) / k) = 1 - (m : ℝ) / k := by ring
    rw [hadd] at hb
    rw [hid] at hb
    linarith
  have hpow_split : (4 * (k : ℝ)) ^ m = (4 * (k : ℝ)) ^ r * (4 * (k : ℝ)) ^ (m - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrm]
  have h1 :
      (1 / 4 : ℝ) ^ r * (1 - (m : ℝ) / k) ^ r = (((k : ℝ) - m) / (4 * k)) ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h2 :
      (3 / 4 : ℝ) ^ (m - r) * (1 - (m : ℝ) / (3 * k)) ^ (m - r) =
        ((3 * (k : ℝ) - m) / (4 * k)) ^ (m - r) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h3 :
      (9 / 10 : ℝ) * ((1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r)) ≤
        (((k : ℝ) - m) / (4 * k)) ^ r * ((3 * (k : ℝ) - m) / (4 * k)) ^ (m - r) := by
    calc
      (9 / 10 : ℝ) * ((1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r))
        ≤ (1 - (m : ℝ) / k) ^ m * ((1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r)) := by
          gcongr
      _ = ((1 - (m : ℝ) / k) ^ r * (1 - (m : ℝ) / k) ^ (m - r)) *
            ((1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r)) := by
          rw [← pow_add, Nat.add_sub_of_le hrm]
      _ ≤ ((1 - (m : ℝ) / k) ^ r * (1 - (m : ℝ) / (3 * k)) ^ (m - r)) *
            ((1 / 4 : ℝ) ^ r * (3 / 4 : ℝ) ^ (m - r)) := by
          gcongr
      _ = (((k : ℝ) - m) / (4 * k)) ^ r * ((3 * (k : ℝ) - m) / (4 * k)) ^ (m - r) := by
          rw [← h1, ← h2]
          ring
  have h4 :
      (((k : ℝ) - m) / (4 * k)) ^ r * ((3 * (k : ℝ) - m) / (4 * k)) ^ (m - r) ≤
        ((Nat.choose (4 * k) k : ℝ))⁻¹ * (Nat.choose (4 * k - m) (k - r) : ℝ) := by
    rw [div_pow, div_pow, div_mul_div_comm, ← hpow_split, inv_mul_eq_div, div_le_div_iff₀ h4km_pos hchoose_pos]
    exact hreal_ineq
  exact le_trans h3 h4

end KleitmanPart


section FinalDisproof

private lemma mo_bipartite_dfr_spec : SwissPart.BipartiteDFRSpec := by
  intro ε hε0 hε1
  obtain ⟨δ, hδ, r, hr, hmain⟩ := MO471291.thm_bipartitedfr ε hε0 hε1
  refine ⟨δ, hδ, r, hr, ?_⟩
  intro n S f₁ f₂ hf₁ hf₂ hedge
  have hw_eq : ∀ (J : Finset (Fin n)) (x y : Fin n → Bool),
      MO471291.wGen (fun _ => false) J x y = SwissPart.wK J x y := by
    intro J x y
    refine Finset.prod_congr rfl (fun i _ => ?_)
    cases x i <;> cases y i <;> norm_num [MO471291.w₁, SwissPart.w1K]
  have hedge_eq : MO471291.edgeGen (fun _ => false) S f₁ f₂ = SwissPart.edgeK S f₁ f₂ := by
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [hw_eq]
  rw [← hedge_eq] at hedge
  exact hmain n S f₁ f₂ hf₁ hf₂ hedge

private lemma kneser_edges_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (OMA.S_mo_471291.edges k).Nonempty := by
  let A : Finset (Fin (4 * k)) := (Finset.range k).image (fun i =>
    if h : i < 4 * k then ⟨i, h⟩ else ⟨0, by omega⟩)
  let B : Finset (Fin (4 * k)) := (Finset.range k).image (fun i =>
    if h : k + i < 4 * k then ⟨k + i, h⟩ else ⟨0, by omega⟩)
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < 4 * k := by have := Finset.mem_range.mp hi; omega
    have hj' : j < 4 * k := by have := Finset.mem_range.mp hj; omega
    simp only [dif_pos hi', dif_pos hj', Fin.mk.injEq] at hij
    exact hij
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : k + i < 4 * k := by have := Finset.mem_range.mp hi; omega
    have hj' : k + j < 4 * k := by have := Finset.mem_range.mp hj; omega
    simp only [dif_pos hi', dif_pos hj', Fin.mk.injEq] at hij
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, hj, hEq⟩
    have hi' : i < 4 * k := by have := Finset.mem_range.mp hi; omega
    have hj' : k + j < 4 * k := by have := Finset.mem_range.mp hj; omega
    simp only [dif_pos hi', dif_pos hj', Fin.mk.injEq] at hEq
    have := Finset.mem_range.mp hi
    omega
  refine ⟨(⟨A, hA_card⟩, ⟨B, hB_card⟩), ?_⟩
  rw [OMA.S_mo_471291.edges, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hdisj⟩

private lemma edgeKneser_col_le {k : ℕ} (hk : 1 ≤ k)
    (c : OMA.S_mo_471291.Vert k → Fin 5) (r : Fin 5)
    (ε : ℝ) (hmono : ((OMA.S_mo_471291.monoEdges k c).card : ℝ) ≤ ε * (OMA.S_mo_471291.edges k).card) :
    UpDownPart.edgeKneser k (fun u => if c u = r then (1 : ℝ) else 0) ≤ ε := by
  have hne := kneser_edges_nonempty hk
  have hcard_pos : (0 : ℝ) < (OMA.S_mo_471291.edges k).card := by
    exact_mod_cast hne.card_pos
  let f : OMA.S_mo_471291.Vert k → ℝ := fun u => if c u = r then 1 else 0
  have hsum_le : ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2 ≤
      ((OMA.S_mo_471291.monoEdges k c).card : ℝ) := by
    have hpt : ∀ p ∈ OMA.S_mo_471291.edges k,
        f p.1 * f p.2 ≤ if p ∈ OMA.S_mo_471291.monoEdges k c then (1 : ℝ) else 0 := by
      intro p hp
      dsimp only [f]
      by_cases h1 : c p.1 = r <;> by_cases h2 : c p.2 = r
      · have hpm : p ∈ OMA.S_mo_471291.monoEdges k c := by
          rw [OMA.S_mo_471291.monoEdges, Finset.mem_filter]
          exact ⟨hp, by rw [h1, h2]⟩
        simp [h1, h2, hpm]
      · simp [h1, h2]; split_ifs <;> norm_num
      · simp [h1, h2]; split_ifs <;> norm_num
      · simp [h1, h2]; split_ifs <;> norm_num
    calc
      ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2
        ≤ ∑ p ∈ OMA.S_mo_471291.edges k, if p ∈ OMA.S_mo_471291.monoEdges k c then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hpt
      _ = ((OMA.S_mo_471291.monoEdges k c).card : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not (OMA.S_mo_471291.edges k)
            (fun p => p ∈ OMA.S_mo_471291.monoEdges k c)]
          have hz : ∑ p ∈ (OMA.S_mo_471291.edges k).filter
              (fun p => p ∉ OMA.S_mo_471291.monoEdges k c),
              (if p ∈ OMA.S_mo_471291.monoEdges k c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun p hp => ?_)
            rw [if_neg (Finset.mem_filter.mp hp).2]
          rw [hz, add_zero]
          have hfilt : (OMA.S_mo_471291.edges k).filter (fun p => p ∈ OMA.S_mo_471291.monoEdges k c) =
              OMA.S_mo_471291.monoEdges k c := by
            ext p; simp only [Finset.mem_filter, OMA.S_mo_471291.monoEdges]; tauto
          rw [hfilt]
          simp
  rw [UpDownPart.edgeKneser]
  calc
    ((OMA.S_mo_471291.edges k).card : ℝ)⁻¹ * ∑ p ∈ OMA.S_mo_471291.edges k, f p.1 * f p.2
      ≤ ((OMA.S_mo_471291.edges k).card : ℝ)⁻¹ * ((OMA.S_mo_471291.monoEdges k c).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ ≤ ((OMA.S_mo_471291.edges k).card : ℝ)⁻¹ * (ε * (OMA.S_mo_471291.edges k).card) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hcard_pos.le)
    _ = ε := by
        rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

private lemma lift_junta_expectation {n : ℕ} {J₀ J : Finset (Fin n)} (hJ₀J : J₀ ⊆ J)
    (T₀ : Finset (Fin n → Bool)) (g : (Fin n → Bool) → ℝ) :
    let T' : Finset (Fin n → Bool) := (SwissPart.cubeOn J).filter
      (fun w => (fun i => if i ∈ J₀ then w i else false) ∈ T₀)
    SwissPart.EK J (fun w => (if w ∈ T' then (0 : ℝ) else 1) *
      SwissPart.EK (Finset.univ \ J) (fun x => g (SwissPart.merge J w x))) =
    SwissPart.EK J₀ (fun v => (if v ∈ T₀ then (0 : ℝ) else 1) *
      SwissPart.EK (Finset.univ \ J₀) (fun y => g (SwissPart.merge J₀ v y))) := by
  intro T'
  let D : Finset (Fin n) := J \ J₀
  have hDJ : D ⊆ Finset.univ \ J₀ := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩
  have hDdiff : (Finset.univ \ J₀) \ D = Finset.univ \ J := by
    ext i; simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  rw [SwissPart.EK, SwissPart.sum_cubeOn_split hJ₀J]
  have hleft :
      ∑ v ∈ SwissPart.cubeOn J₀, ∑ u ∈ SwissPart.cubeOn D,
        SwissPart.muK J (SwissPart.merge J₀ v u) *
          ((if SwissPart.merge J₀ v u ∈ T' then (0 : ℝ) else 1) *
            SwissPart.EK (Finset.univ \ J) (fun x => g (SwissPart.merge J (SwissPart.merge J₀ v u) x))) =
      ∑ v ∈ SwissPart.cubeOn J₀, SwissPart.muK J₀ v *
        ((if v ∈ T₀ then (0 : ℝ) else 1) *
          ∑ u ∈ SwissPart.cubeOn D, SwissPart.muK D u *
            SwissPart.EK (Finset.univ \ J) (fun x => g (SwissPart.merge J₀ v (SwissPart.merge D u x)))) := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have hmemJ : SwissPart.merge J₀ v u ∈ SwissPart.cubeOn J :=
      SwissPart.merge_mem_cubeOn hJ₀J hv hu
    have hproj : (fun i => if i ∈ J₀ then SwissPart.merge J₀ v u i else false) = v := by
      ext i
      by_cases hi : i ∈ J₀
      · simp [SwissPart.merge, hi]
      · simp [hi, SwissPart.mem_cubeOn.mp hv i hi]
    have hiff : SwissPart.merge J₀ v u ∈ T' ↔ v ∈ T₀ := by
      simp only [T', Finset.mem_filter, hmemJ, true_and, hproj]
    have hμ : SwissPart.muK J (SwissPart.merge J₀ v u) = SwissPart.muK J₀ v * SwissPart.muK D u :=
      SwissPart.muK_merge hJ₀J v u
    have hm : ∀ x, SwissPart.merge J (SwissPart.merge J₀ v u) x =
        SwissPart.merge J₀ v (SwissPart.merge D u x) := by
      intro x; ext i
      by_cases hi0 : i ∈ J₀
      · simp [SwissPart.merge, hi0, hJ₀J hi0]
      · by_cases hiJ : i ∈ J
        · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiJ, hi0⟩
          simp [SwissPart.merge, hi0, hiJ, hiD]
        · have hiD : i ∉ D := fun h => hiJ (Finset.mem_sdiff.mp h).1
          simp [SwissPart.merge, hi0, hiJ, hiD]
    rw [hμ]
    by_cases hvT : v ∈ T₀
    · have huT : SwissPart.merge J₀ v u ∈ T' := hiff.mpr hvT
      simp [hvT, huT]
    · have huT : SwissPart.merge J₀ v u ∉ T' := fun h => hvT (hiff.mp h)
      simp only [hvT, huT, ↓reduceIte, one_mul]
      simp_rw [hm]
      ring
  rw [hleft]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 2
  rw [SwissPart.EK_split hDJ (fun y => g (SwissPart.merge J₀ v y)), hDdiff]
  rfl

private lemma down_rhs_eq_EK {k : ℕ} (J : Finset (Fin (4 * k)))
    (g : (Fin (4 * k) → Bool) → ℝ) {w : Fin (4 * k) → Bool} (hw : w ∈ SwissPart.cubeOn J) :
    ∑ x ∈ (UpDownPart.cubeOn Finset.univ).filter (fun x =>
        (fun i => if i ∈ J then x i else false) = w),
      UpDownPart.muK Finset.univ x * g x =
    SwissPart.muK J w *
      SwissPart.EK (Finset.univ \ J) (fun y => g (SwissPart.merge J w y)) := by
  rw [SwissPart.EK, Finset.mul_sum]
  refine Finset.sum_bij (fun x _ => fun i => if i ∈ J then false else x i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, UpDownPart.cubeOn, Finset.mem_univ] at hx
    rw [SwissPart.mem_cubeOn]
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  · intro x₁ hx1 x₂ hx2 heq
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    ext i
    by_cases hi : i ∈ J
    · have p1 := congrFun h1 i; have p2 := congrFun h2 i
      simp only [hi, ↓reduceIte] at p1 p2
      rw [p1, p2]
    · have q := congrFun heq i
      simpa [hi] using q
  · intro y hy
    refine ⟨SwissPart.merge J w y, ?_, ?_⟩
    · simp only [Finset.mem_filter, UpDownPart.cubeOn, Finset.mem_univ, Finset.mem_filter,
        not_true_eq_false, IsEmpty.forall_iff, implies_true, true_and]
      ext i
      by_cases hi : i ∈ J
      · simp [SwissPart.merge, hi]
      · simp [hi, SwissPart.mem_cubeOn.mp hw i hi]
    · ext i
      by_cases hi : i ∈ J
      · simp [hi, SwissPart.mem_cubeOn.mp hy i (fun h => (Finset.mem_sdiff.mp h).2 hi)]
      · simp [SwissPart.merge, hi]
  · intro x hx
    have hpx : (fun i => if i ∈ J then x i else false) = w := (Finset.mem_filter.mp hx).2
    have hmerge : SwissPart.merge J w (fun i => if i ∈ J then false else x i) = x := by
      ext i
      by_cases hi : i ∈ J
      · have pi := congrFun hpx i
        simp only [hi, ↓reduceIte] at pi
        simp [SwissPart.merge, hi, pi]
      · simp [SwissPart.merge, hi]
    have hμ : UpDownPart.muK Finset.univ x =
        SwissPart.muK J w * SwissPart.muK (Finset.univ \ J) (fun i => if i ∈ J then false else x i) := by
      calc
        UpDownPart.muK Finset.univ x = SwissPart.muK Finset.univ x := rfl
        _ = SwissPart.muK Finset.univ (SwissPart.merge J w (fun i => if i ∈ J then false else x i)) := by
            rw [hmerge]
        _ = SwissPart.muK J w * SwissPart.muK (Finset.univ \ J) (fun i => if i ∈ J then false else x i) :=
            SwissPart.muK_merge (Finset.subset_univ J) w _
    rw [hμ, hmerge]
    ring

end FinalDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471291.main) := by
  intro hmain
  obtain ⟨δ, hδ_pos, j, hcube⟩ :=
    SwissPart.thm_cube mo_bipartite_dfr_spec (1 / 2000 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hmain δ hδ_pos
  let k : ℕ := max 1 (max K₀ (max 100 (100 * (5 * j) ^ 2)))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkK₀ : K₀ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk100 : 100 ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hk5j : 100 * (5 * j) ^ 2 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨c, hmono⟩ := hK₀ k hkK₀
  let f : Fin 5 → OMA.S_mo_471291.Vert k → ℝ := fun r u => if c u = r then 1 else 0
  have hf_bounds : ∀ r u, 0 ≤ f r u ∧ f r u ≤ 1 := fun r u => by
    dsimp only [f]; split_ifs <;> norm_num
  have hg_bounds : ∀ r, ∀ x ∈ SwissPart.cubeOn (Finset.univ : Finset (Fin (4 * k))),
      0 ≤ UpDownPart.liftVert (f r) x ∧ UpDownPart.liftVert (f r) x ≤ 1 := fun r x _ =>
    UpDownPart.liftVert_bounds (f r) (hf_bounds r) x
  have hcolor : ∀ r : Fin 5,
      ∃ J₀ ⊆ (Finset.univ : Finset (Fin (4 * k))), J₀.card ≤ j ∧
      ∃ T₀ ⊆ SwissPart.cubeOn J₀,
        (∀ w₁ ∈ T₀, ∀ w₂ ∈ T₀, ∃ i ∈ J₀, w₁ i = true ∧ w₂ i = true) ∧
        SwissPart.EK J₀ (fun w => (if w ∈ T₀ then (0 : ℝ) else 1) *
          SwissPart.EK (Finset.univ \ J₀) (fun x => UpDownPart.liftVert (f r) (SwissPart.merge J₀ w x))) ≤
            (1 / 2000 : ℝ) := by
    intro r
    have heK : UpDownPart.edgeCube Finset.univ (UpDownPart.liftVert (f r)) ≤ δ :=
      (UpDownPart.up_lemma hk1 (f r) (hf_bounds r)).trans (edgeKneser_col_le hk1 c r δ hmono)
    exact hcube (4 * k) Finset.univ (UpDownPart.liftVert (f r)) (hg_bounds r) heK
  let J_of : Fin 5 → Finset (Fin (4 * k)) := fun r => (hcolor r).choose
  let T_of : Fin 5 → Finset (Fin (4 * k) → Bool) := fun r =>
    (hcolor r).choose_spec.2.2.choose
  let J : Finset (Fin (4 * k)) := Finset.univ.biUnion J_of
  have hJ_card : J.card ≤ 5 * j := by
    calc
      J.card ≤ ∑ r ∈ (Finset.univ : Finset (Fin 5)), (J_of r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin 5)), j :=
          Finset.sum_le_sum (fun r _ => (hcolor r).choose_spec.2.1)
      _ = 5 * j := by simp
  have hm_down : max 100 (100 * J.card ^ 2) ≤ k := by
    rw [max_le_iff]
    refine ⟨hk100, ?_⟩
    calc
      100 * J.card ^ 2 ≤ 100 * (5 * j) ^ 2 :=
        Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hJ_card 2)
      _ ≤ k := hk5j
  have hm_kleit : 10 * J.card ^ 2 + 1 ≤ k := by
    have : 10 * J.card ^ 2 + 1 ≤ max 100 (100 * J.card ^ 2) := by
      rw [le_max_iff]
      by_cases hj0 : J.card = 0
      · left; simp [hj0]
      · right; have : 1 ≤ J.card ^ 2 := Nat.pos_of_ne_zero (by positivity)
        omega
    exact this.trans hm_down
  let T' : Fin 5 → Finset (Fin (4 * k) → Bool) := fun r =>
    (KleitmanPart.cubeOn J).filter (fun w => (fun i => if i ∈ J_of r then w i else false) ∈ T_of r)
  have hT'_sub : ∀ r, T' r ⊆ KleitmanPart.cubeOn J := fun r => Finset.filter_subset _ _
  have hT'_int : ∀ r, ∀ w₁ ∈ T' r, ∀ w₂ ∈ T' r, ∃ i ∈ J, w₁ i = true ∧ w₂ i = true := by
    intro r w₁ hw1 w₂ hw2
    have hT0_int := (hcolor r).choose_spec.2.2.choose_spec.2.1
    obtain ⟨i, hiJr, h1, h2⟩ := hT0_int _ (Finset.mem_filter.mp hw1).2 _ (Finset.mem_filter.mp hw2).2
    have hiJ : i ∈ J := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hiJr⟩
    have h1' : w₁ i = true := by
      change (if i ∈ J_of r then w₁ i else false) = true at h1
      rwa [if_pos hiJr] at h1
    have h2' : w₂ i = true := by
      change (if i ∈ J_of r then w₂ i else false) = true at h2
      rwa [if_pos hiJr] at h2
    exact ⟨i, hiJ, h1', h2'⟩
  have huncov := KleitmanPart.five_intersecting_uncovered J T' hT'_sub hT'_int
  let W : Finset (Fin (4 * k) → Bool) := KleitmanPart.cubeOn J \ Finset.biUnion Finset.univ T'
  have hW_sub : W ⊆ KleitmanPart.cubeOn J := Finset.sdiff_subset
  have hkleit := KleitmanPart.kneser_uncovered_lower_bound hk1 J J.card rfl hm_kleit W hW_sub
  let VertW := Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
    (fun i => decide (i ∈ J ∧ i ∈ u.1)) ∈ W)
  have hvert_sum :
      ((VertW.card : ℝ)) =
      ∑ r : Fin 5, ∑ w ∈ W, ∑ u ∈ Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
        (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w), f r u := by
    have h1 : (VertW.card : ℝ) = ∑ u ∈ VertW, ∑ r : Fin 5, f r u := by
      have hconst : ∀ u ∈ VertW, ∑ r : Fin 5, f r u = (1 : ℝ) := by
        intro u _
        dsimp only [f]
        simp
      rw [Finset.card_eq_sum_ones]
      push_cast
      exact (Finset.sum_congr rfl (fun u hu => hconst u hu)).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := VertW) (t := W)
      (g := fun u : OMA.S_mo_471291.Vert k => (fun i => decide (i ∈ J ∧ i ∈ u.1)))
      (fun u hu => (Finset.mem_filter.mp hu).2) (f r)
    rw [← hfib]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hfilt_eq : VertW.filter (fun u => (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w) =
        Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
          (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w) := by
      ext u
      simp only [VertW, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h.symm ▸ hw, h⟩
    rw [hfilt_eq]
  have hupper_r : ∀ r : Fin 5,
      ((Nat.choose (4 * k) k : ℝ))⁻¹ *
        ∑ w ∈ W, ∑ u ∈ Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
          (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w), f r u ≤ (1 / 50 : ℝ) := by
    intro r
    have hJr_sub : J_of r ⊆ J := Finset.subset_biUnion_of_mem J_of (Finset.mem_univ r)
    have hdown_sum :
        ((Nat.choose (4 * k) k : ℝ))⁻¹ *
          ∑ w ∈ W, ∑ u ∈ Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
            (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w), f r u ≤
        40 * ∑ w ∈ W, SwissPart.muK J w *
          SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hwJ : w ∈ UpDownPart.cubeOn J := hW_sub hw
      have hd := UpDownPart.down_lemma hk1 J hm_down (f r) (hf_bounds r) hwJ
      rw [down_rhs_eq_EK J (UpDownPart.liftVert (f r)) hwJ] at hd
      exact hd
    have hW_compl : ∀ w ∈ W, w ∉ T' r := by
      intro w hw hwr
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hwr⟩)
    have hEK_le :
        ∑ w ∈ W, SwissPart.muK J w *
          SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y)) ≤
        SwissPart.EK J (fun w => (if w ∈ T' r then (0 : ℝ) else 1) *
          SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))) := by
      calc
        ∑ w ∈ W, SwissPart.muK J w *
            SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))
          = ∑ w ∈ W, SwissPart.muK J w * ((if w ∈ T' r then (0 : ℝ) else 1) *
              SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))) := by
            refine Finset.sum_congr rfl (fun w hw => ?_)
            rw [if_neg (hW_compl w hw), one_mul]
        _ ≤ ∑ w ∈ SwissPart.cubeOn J, SwissPart.muK J w * ((if w ∈ T' r then (0 : ℝ) else 1) *
              SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hW_sub (fun w hw _ => ?_)
            have hmu0 : 0 ≤ SwissPart.muK J w := SwissPart.muK_nonneg J w
            have hEK0 : 0 ≤ SwissPart.EK (Finset.univ \ J)
                (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y)) :=
              Finset.sum_nonneg (fun y hy => mul_nonneg (SwissPart.muK_nonneg _ y)
                (hg_bounds r _ (SwissPart.merge_mem_cubeOn (Finset.subset_univ J) hw hy)).1)
            refine mul_nonneg hmu0 (mul_nonneg ?_ hEK0)
            split_ifs <;> norm_num
    have hlift_eq := lift_junta_expectation hJr_sub (T_of r) (UpDownPart.liftVert (f r))
    have hT0_spec := (hcolor r).choose_spec.2.2.choose_spec.2.2
    have hEK_bound : SwissPart.EK J (fun w => (if w ∈ T' r then (0 : ℝ) else 1) *
        SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))) ≤
        (1 / 2000 : ℝ) := by
      change SwissPart.EK J (fun w => (if w ∈ (SwissPart.cubeOn J).filter
          (fun w => (fun i => if i ∈ J_of r then w i else false) ∈ T_of r) then (0 : ℝ) else 1) *
          SwissPart.EK (Finset.univ \ J) (fun y => UpDownPart.liftVert (f r) (SwissPart.merge J w y))) ≤
          (1 / 2000 : ℝ)
      rw [hlift_eq]
      exact hT0_spec
    linarith [hdown_sum, hEK_le, hEK_bound]
  have hupper_tot : ((Nat.choose (4 * k) k : ℝ))⁻¹ * (VertW.card : ℝ) ≤ 1 / 10 := by
    rw [hvert_sum, Finset.mul_sum]
    calc
      ∑ r : Fin 5, ((Nat.choose (4 * k) k : ℝ))⁻¹ *
          ∑ w ∈ W, ∑ u ∈ Finset.univ.filter (fun u : OMA.S_mo_471291.Vert k =>
            (fun i => decide (i ∈ J ∧ i ∈ u.1)) = w), f r u
        ≤ ∑ _r : Fin 5, (1 / 50 : ℝ) := Finset.sum_le_sum (fun r _ => hupper_r r)
      _ = 1 / 10 := by norm_num
  have hlower_tot : (9 / 10 : ℝ) * (243 / 1024 : ℝ) ≤
      ((Nat.choose (4 * k) k : ℝ))⁻¹ * (VertW.card : ℝ) := by
    calc
      (9 / 10 : ℝ) * (243 / 1024 : ℝ)
        ≤ (9 / 10 : ℝ) * (∑ w ∈ W, KleitmanPart.muOn J w) :=
          mul_le_mul_of_nonneg_left huncov (by norm_num)
      _ ≤ ((Nat.choose (4 * k) k : ℝ))⁻¹ * (VertW.card : ℝ) := hkleit
  linarith
