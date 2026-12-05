import OMAStatements.S_mo_103491

/- Chromatic-root density via generalized theta graphs, following Sokal.
   The Lean development below is adapted from julianibarz, proofs/mo-167928.lean,
   https://github.com/lefttosolve2/open-math-agents/pull/99128. -/
namespace OMA.Mo103491.ChromaticDensity
open Complex Filter Set Metric Asymptotics Polynomial SimpleGraph
open scoped BigOperators Topology

-- Count paths with their two terminal colors fixed.
def pathAt {α : Type} {n : ℕ} (a b : α) (f : Fin n → α) (i : ℕ) : α :=
  if h0 : i = 0 then a else if h : i ≤ n then f ⟨i - 1, by omega⟩ else b

def GoodPath {α : Type} {n : ℕ} (a b : α) (f : Fin n → α) : Prop :=
  ∀ i ≤ n, pathAt a b f i ≠ pathAt a b f (i + 1)

abbrev PathColors (α : Type) (n : ℕ) (a b : α) :=
  {f : Fin n → α // GoodPath a b f}

lemma pathAt_succ {α : Type} {n : ℕ} (a b : α) (f : Fin (n + 1) → α) (i : ℕ) :
    pathAt a b f (i + 1) = pathAt (f 0) b (fun j : Fin n => f j.succ) i := by
  by_cases h : i = 0
  · subst i
    simp [pathAt]
  · by_cases hi : i ≤ n
    · simp only [pathAt, dif_neg (Nat.add_one_ne_zero i), dif_neg h, dif_pos hi, dif_pos (by omega : i + 1 ≤ n + 1)]
      congr 1
      apply Fin.ext
      simp
      omega
    · simp [pathAt, h, hi, show ¬ i + 1 ≤ n + 1 by omega]

lemma goodPath_succ {α : Type} {n : ℕ} (a b : α) (f : Fin (n + 1) → α) :
    GoodPath a b f ↔ a ≠ f 0 ∧ GoodPath (f 0) b (fun j : Fin n => f j.succ) := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [pathAt] using h 0 (by omega)
    · simpa only [pathAt_succ] using h (i + 1) (by omega)
  · rintro ⟨h, hf⟩ i hi
    cases i with
    | zero => simpa [pathAt] using h
    | succ i => simpa only [pathAt_succ] using hf i (by omega)

def pathSuccEquiv {α : Type} (n : ℕ) (a b : α) :
    PathColors α (n + 1) a b ≃ (Σ d : {x : α // x ≠ a}, PathColors α n d.1 b) where
  toFun f :=
    let h := (goodPath_succ a b f.1).mp f.2
    ⟨⟨f.1 0, h.1.symm⟩, ⟨fun j => f.1 j.succ, h.2⟩⟩
  invFun d :=
    ⟨Fin.cons d.1.1 d.2.1, (goodPath_succ a b _).mpr (by simpa using And.intro d.1.2.symm d.2.2)⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  right_inv d := by
    obtain ⟨⟨d, hd⟩, ⟨f, hf⟩⟩ := d
    have he : (Fin.cons (α := fun _ => α) d f) 0 = d := Fin.cons_zero _ _
    apply Sigma.ext
    · exact Subtype.ext he
    · refine (Subtype.heq_iff_coe_heq rfl ?_).mpr ?_
      · change GoodPath ((Fin.cons (α := fun _ => α) d f) 0) b ≍ GoodPath d b
        rw [he]
      · apply heq_of_eq
        funext i
        exact Fin.cons_succ (α := fun _ => α) d f i

noncomputable def pathDiff : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => (X - 1) * pathDiff n + C ((-1 : ℂ) ^ (n + 1))

noncomputable def pathSame (n : ℕ) : Polynomial ℂ :=
  pathDiff n + C ((-1 : ℂ) ^ (n + 1))

theorem path_card {m : ℕ} (n : ℕ) (a b : Fin m) :
    (Nat.card (PathColors (Fin m) n a b) : ℂ) =
      (pathDiff n).eval (m : ℂ) + if a = b then (-1 : ℂ) ^ (n + 1) else 0 := by
  classical
  induction n generalizing a with
  | zero =>
    have h0 (f : Fin 0 → Fin m) : GoodPath a b f ↔ a ≠ b := by
      unfold GoodPath
      constructor
      · intro h
        simpa [pathAt] using h 0 (by omega)
      · intro h i hi
        have : i = 0 := by omega
        subst i
        simpa [pathAt] using h
    by_cases hab : a = b
    · let _ : IsEmpty (PathColors (Fin m) 0 a b) :=
        ⟨fun f => (h0 f.1).mp f.2 hab⟩
      have hcard : Nat.card (PathColors (Fin m) 0 a b) = 0 := by simp
      rw [hcard, if_pos hab]
      simp [pathDiff]
    · let _ : Unique (PathColors (Fin m) 0 a b) :=
        ⟨⟨⟨Fin.elim0, (h0 _).mpr hab⟩⟩, fun f => by
          apply Subtype.ext
          funext i
          exact Fin.elim0 i⟩
      simp [hab, pathDiff]
  | succ n ih =>
    rw [Nat.card_congr (pathSuccEquiv n a b)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    simp_rw [← Nat.card_eq_fintype_card, ih]
    have hsub : ∑ d : {x : Fin m // x ≠ a},
        ((pathDiff n).eval (m : ℂ) + if d.1 = b then (-1 : ℂ) ^ (n + 1) else 0) =
      (∑ d : Fin m, ((pathDiff n).eval (m : ℂ) +
        if d = b then (-1 : ℂ) ^ (n + 1) else 0)) -
        ((pathDiff n).eval (m : ℂ) + if a = b then (-1 : ℂ) ^ (n + 1) else 0) := by
      let F := fun d : Fin m => (pathDiff n).eval (m : ℂ) +
        if d = b then (-1 : ℂ) ^ (n + 1) else 0
      change ∑ d : {x : Fin m // x ≠ a}, F d.1 = ∑ d, F d - F a
      rw [← Finset.sum_erase_add _ F (Finset.mem_univ a), add_sub_cancel_right]
      exact (Finset.sum_subtype _ (by simp) _).symm
    rw [hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
    simp only [pathDiff, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    split <;> (try rw [pow_succ (-1 : ℂ) (n + 1)]) <;> ring

theorem pathDiff_closed (n : ℕ) (z : ℂ) :
    z * (pathDiff n).eval z = (z - 1) ^ (n + 1) - (-1 : ℂ) ^ (n + 1) := by
  induction n with
  | zero => simp [pathDiff]
  | succ n ih =>
    simp only [pathDiff, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    calc
      _ = (z - 1) * (z * (pathDiff n).eval z) + z * (-1 : ℂ) ^ (n + 1) := by ring
      _ = _ := by rw [ih, pow_succ (z - 1) (n + 1), pow_succ (-1 : ℂ) (n + 1)]; ring

theorem pathSame_closed (n : ℕ) (z : ℂ) :
    z * (pathSame n).eval z = (z - 1) ^ (n + 1) + (z - 1) * (-1 : ℂ) ^ (n + 1) := by
  simp only [pathSame, eval_add, eval_C, mul_add, pathDiff_closed]
  ring

-- The paths have disjoint interiors and share their two terminals.
abbrev ThetaVerts (n p : ℕ) := Bool ⊕ (Fin p × Fin n)

def thetaAt {n p : ℕ} (j : Fin p) (i : ℕ) : ThetaVerts n p :=
  pathAt (.inl false) (.inl true) (fun v : Fin n => .inr (j, v)) i

lemma thetaAt_ne_succ {n p : ℕ} (j : Fin p) {i : ℕ} (hi : i ≤ n) :
    thetaAt (n := n) j i ≠ thetaAt (n := n) j (i + 1) := by
  by_cases hz : i = 0
  · subst i
    by_cases h : 1 ≤ n <;> simp [thetaAt, pathAt, h]
  · by_cases hn : i + 1 ≤ n
    · simp only [thetaAt, pathAt, dif_neg hz, dif_pos hi, dif_neg (Nat.add_one_ne_zero i),
        dif_pos hn]
      intro h
      have := congrArg (fun x : Fin p × Fin n => x.2.val) (Sum.inr.inj h)
      dsimp at this
      omega
    · simp [thetaAt, pathAt, hz, hi, hn]

def theta (n p : ℕ) : SimpleGraph (ThetaVerts n p) where
  Adj a b := ∃ (j : Fin p) (i : ℕ), i ≤ n ∧
    (a = thetaAt j i ∧ b = thetaAt j (i + 1) ∨ b = thetaAt j i ∧ a = thetaAt j (i + 1))
  symm := ⟨by
    rintro a b ⟨j, i, hi, h⟩
    exact ⟨j, i, hi, h.symm⟩⟩
  loopless := ⟨by
    rintro a ⟨j, i, hi, h | h⟩
    all_goals exact thetaAt_ne_succ j hi (h.1.symm.trans h.2)⟩

lemma pathAt_comp {α β : Type} {n : ℕ} (g : α → β) (a b : α) (f : Fin n → α) (i : ℕ) :
    g (pathAt a b f i) = pathAt (g a) (g b) (fun j => g (f j)) i := by
  by_cases h0 : i = 0 <;> by_cases h : i ≤ n <;> simp [pathAt, h0, h]

def thetaColors (n p : ℕ) (α : Type) :
    (theta n p).Coloring α ≃ (Σ a : α, Σ b : α, Fin p → PathColors α n a b) where
  toFun f := ⟨f (.inl false), f (.inl true), fun j =>
    ⟨fun v => f (.inr (j, v)), fun i hi => by
      simpa only [thetaAt, pathAt_comp (f : ThetaVerts n p → α)]
        using f.valid (show (theta n p).Adj (thetaAt j i) (thetaAt j (i + 1))
          from ⟨j, i, hi, Or.inl ⟨rfl, rfl⟩⟩)⟩⟩
  invFun f := Coloring.mk
    (fun v => v.elim (fun e => if e then f.2.1 else f.1) (fun x => (f.2.2 x.1).1 x.2)) (by
      let g : ThetaVerts n p → α :=
        fun v => v.elim (fun e => if e then f.2.1 else f.1) (fun x => (f.2.2 x.1).1 x.2)
      have h (j : Fin p) (i : ℕ) (hi : i ≤ n) : g (thetaAt j i) ≠ g (thetaAt j (i + 1)) := by
        simp only [thetaAt, pathAt_comp g]
        exact (f.2.2 j).2 i hi
      rintro _ _ ⟨j, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h j i hi
      · exact (h j i hi).symm)
  left_inv f := by
    apply RelHom.ext
    rintro (_ | ⟨j, v⟩)
    · rename_i e
      cases e <;> rfl
    · rfl
  right_inv := by
    rintro ⟨a, b, f⟩
    rfl

noncomputable def thetaPolynomial (n p : ℕ) : Polynomial ℂ :=
  X * (pathSame n ^ p + (X - 1) * pathDiff n ^ p)

theorem theta_counts (n p m : ℕ) :
    (thetaPolynomial n p).eval (m : ℂ) = (Nat.card ((theta n p).Coloring (Fin m)) : ℂ) := by
  classical
  rw [Nat.card_congr (thetaColors n p (Fin m))]
  simp only [thetaPolynomial, eval_mul, eval_X, eval_add, eval_pow, eval_sub, eval_one,
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  simp_rw [← Nat.card_eq_fintype_card, path_card]
  let A := ((pathSame n).eval (m : ℂ)) ^ p
  let B := ((pathDiff n).eval (m : ℂ)) ^ p
  have h (a b : Fin m) :
      ((pathDiff n).eval (m : ℂ) + (if a = b then (-1 : ℂ) ^ (n + 1) else 0)) ^ p =
        B + if b = a then A - B else 0 := by
    by_cases hab : b = a
    · subst b
      simp [A, pathSame]
    · simp [hab, Ne.symm hab, B]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (m : ℂ) * (A + (m - 1) * B) = (m : ℂ) * ((m : ℂ) * B) + (m : ℂ) * (A - B)
  ring

theorem theta_eval_normalized (n p : ℕ) {q : ℂ} (hq : q ≠ 0) (h1 : q ≠ 1) :
    (thetaPolynomial n p).eval q =
      q * (((q - 1) ^ (n + 1)) / q) ^ p *
        ((1 + (q - 1) * ((1 - q)⁻¹) ^ (n + 1)) ^ p +
          (q - 1) * (1 - ((1 - q)⁻¹) ^ (n + 1)) ^ p) := by
  have hsub : q - 1 ≠ 0 := sub_ne_zero.mpr h1
  have ht : ((1 - q)⁻¹) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) / (q - 1) ^ (n + 1) := by
    rw [show (1 - q)⁻¹ = -1 / (q - 1) by field_simp; ring, div_pow]
  have hA : (pathSame n).eval q =
      ((q - 1) ^ (n + 1) / q) * (1 + (q - 1) * ((1 - q)⁻¹) ^ (n + 1)) := by
    rw [ht]
    apply (mul_left_cancel₀ hq)
    rw [pathSame_closed]
    field_simp
  have hB : (pathDiff n).eval q =
      ((q - 1) ^ (n + 1) / q) * (1 - ((1 - q)⁻¹) ^ (n + 1)) := by
    rw [ht]
    apply (mul_left_cancel₀ hq)
    rw [pathDiff_closed]
    field_simp
  simp only [thetaPolynomial, eval_mul, eval_X, eval_add, eval_pow, eval_sub, eval_one,
    hA, hB, mul_pow]
  ring

-- A universal vertex removes its own color from the palette of the original graph.
def cone {α : Type} (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj x y :=
    match x, y with
    | none, none => False
    | some a, some b => G.Adj a b
    | _, _ => True
  symm := ⟨by
    rintro (_ | a) (_ | b) h <;> first | trivial | exact G.adj_symm h⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

def coneRestrict {α : Type} (G : SimpleGraph α) (m : ℕ)
    (f : (cone G).Coloring (Fin (m + 1))) (a : α) : {x : Fin (m + 1) // x ≠ f none} :=
  ⟨f (some a), f.valid (show (cone G).Adj (some a) none from trivial)⟩

def coneColors {α : Type} (G : SimpleGraph α) (m : ℕ) :
    (cone G).Coloring (Fin (m + 1)) ≃ Fin (m + 1) × G.Coloring (Fin m) where
  toFun f := ⟨f none,
    Coloring.mk (fun a => (finSuccAboveEquiv (f none)).symm (coneRestrict G m f a)) (by
      intro a b h hEq
      apply f.valid (show (cone G).Adj (some a) (some b) from h)
      exact congrArg Subtype.val ((finSuccAboveEquiv (f none)).symm.injective hEq))⟩
  invFun v := Coloring.mk (fun o => o.elim v.1 (fun a => (finSuccAboveEquiv v.1 (v.2 a)).1)) (by
    rintro (_ | a) (_ | b) h
    · exact h.elim
    · exact (finSuccAboveEquiv v.1 (v.2 b)).2.symm
    · exact (finSuccAboveEquiv v.1 (v.2 a)).2
    · intro he
      exact v.2.valid h ((finSuccAboveEquiv v.1).injective (Subtype.ext he)))
  left_inv f := by
    apply RelHom.ext
    intro o
    cases o with
    | none => rfl
    | some a =>
      exact congrArg Subtype.val ((finSuccAboveEquiv (f none)).apply_symm_apply
        (coneRestrict G m f a))
  right_inv v := by
    apply Prod.ext
    · rfl
    apply RelHom.ext
    intro a
    exact (finSuccAboveEquiv v.1).symm_apply_apply (v.2 a)

def CountsColors {α : Type} (G : SimpleGraph α) (p : Polynomial ℂ) : Prop :=
  ∀ m : ℕ, p.eval (m : ℂ) = (Nat.card (G.Coloring (Fin m)) : ℂ)

theorem cone_counts {α : Type} (G : SimpleGraph α) (p : Polynomial ℂ) (hp : CountsColors G p) :
    CountsColors (cone G) (X * p.comp (X - 1)) := by
  intro m
  cases m with
  | zero =>
    let _ : IsEmpty ((cone G).Coloring (Fin 0)) := ⟨fun f => Fin.elim0 (f none)⟩
    simp
  | succ m =>
    rw [Nat.card_congr (coneColors G m), Nat.card_prod, Nat.card_fin]
    simp [Polynomial.eval_comp, hp m]

def ConeVerts (α : Type) : ℕ → Type
  | 0 => α
  | k + 1 => Option (ConeVerts α k)

instance coneFintype {α : Type} [Fintype α] (k : ℕ) : Fintype (ConeVerts α k) :=
  match k with
  | 0 => inferInstanceAs (Fintype α)
  | k + 1 => by
    letI := coneFintype (α := α) k
    exact inferInstanceAs (Fintype (Option (ConeVerts α k)))

def cones {α : Type} (k : ℕ) (G : SimpleGraph α) :
    SimpleGraph (ConeVerts α k) :=
  match k with
  | 0 => G
  | k + 1 => cone (cones k G)

noncomputable def conePolynomial (k : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  match k with
  | 0 => p
  | k + 1 => X * (conePolynomial k p).comp (X - 1)

theorem cones_counts {α : Type} (k : ℕ) (G : SimpleGraph α) (p : Polynomial ℂ)
    (hp : CountsColors G p) : CountsColors (cones k G) (conePolynomial k p) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact cone_counts _ _ ih

noncomputable def coneFactor (k : ℕ) : Polynomial ℂ :=
  conePolynomial k 1

theorem conePolynomial_eval (k : ℕ) (p : Polynomial ℂ) (z : ℂ) :
    (conePolynomial k p).eval z = (coneFactor k).eval z * p.eval (z - (k : ℂ)) := by
  induction k generalizing z with
  | zero => simp [coneFactor, conePolynomial]
  | succ k ih =>
    have hz : z - 1 - (k : ℂ) = z - ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    simp only [coneFactor, conePolynomial, eval_mul, eval_X, eval_comp, eval_sub, eval_one]
    rw [ih, hz, ← mul_assoc]
    rfl

theorem coneFactor_ne (k : ℕ) {z : ℂ} (hz : z.im ≠ 0) : (coneFactor k).eval z ≠ 0 := by
  induction k generalizing z with
  | zero => simp [coneFactor, conePolynomial]
  | succ k ih =>
    have h0 : z ≠ 0 := by intro h; simp [h] at hz
    have hi : (z - 1).im ≠ 0 := by simpa
    simpa only [coneFactor, conePolynomial, eval_mul, eval_X, eval_comp, eval_sub, eval_one]
      using mul_ne_zero h0 (ih hi)

theorem relabel_count {α : Type} [Fintype α] (G : SimpleGraph α) (p : Polynomial ℂ)
    (hp : CountsColors G p) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), CountsColors H p := by
  let e := Fintype.equivFin α
  refine ⟨Fintype.card α, G.map e, fun m => ?_⟩
  rw [hp m, Nat.card_congr (SimpleGraph.coloringCongr (SimpleGraph.Iso.map e G) (Equiv.refl (Fin m)))]

-- Euler convergence and persistence of zeros on complex disks.
theorem inv_nat_tendsto {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun i => (N i : ℂ)⁻¹) l (𝓝 0) := by
  simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).ofReal

theorem variable_pow_zero {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {f : ι → ℂ} {a : ℂ}
    (hf : Tendsto f l (𝓝 a)) (ha : ‖a‖ < 1) : Tendsto (fun i => f i ^ N i) l (𝓝 0) := by
  obtain ⟨r, har, hr⟩ := exists_between ha
  apply squeeze_zero_norm' _ ((tendsto_pow_atTop_nhds_zero_of_lt_one
    ((norm_nonneg a).trans har.le) hr).comp hN)
  filter_upwards [hf.norm.eventually (gt_mem_nhds har)] with i hi
  exact (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) hi.le _)

theorem euler_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {f : ι → ℂ} {a : ℂ}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (1 + f i / (N i : ℂ)) ^ N i) l (𝓝 (Complex.exp a)) := by
  let g : ι → ℂ := fun i => f i / (N i : ℂ)
  have hg : Tendsto g l (𝓝 0) := by
    simpa only [g, div_eq_mul_inv, mul_zero] using hf.mul (inv_nat_tendsto hN)
  have hN0 : ∀ᶠ i in l, (N i : ℂ) ≠ 0 :=
    (hN.eventually (eventually_ne_atTop 0)).mono fun i hi => Nat.cast_ne_zero.mpr hi
  have hmul : ∀ᶠ i in l, (N i : ℂ) * g i = f i := by
    filter_upwards [hN0] with i hi using mul_div_cancel₀ (f i) hi
  have hbig : (fun i => (N i : ℂ) * (Complex.log (1 + g i) - g i)) =O[l]
      (fun i => f i * g i) := by
    refine ((isBigO_refl (fun i => (N i : ℂ)) l).mul
      (Complex.log_sub_self_isBigO.comp_tendsto hg)).congr' EventuallyEq.rfl ?_
    filter_upwards [hmul] with i hi
    change (N i : ℂ) * g i ^ 2 = f i * g i
    rw [pow_two, ← mul_assoc, hi]
  have herr : Tendsto (fun i => (N i : ℂ) * (Complex.log (1 + g i) - g i)) l (𝓝 0) :=
    hbig.trans_tendsto (by simpa using hf.mul hg)
  have hlog : Tendsto (fun i => (N i : ℂ) * Complex.log (1 + g i)) l (𝓝 a) := by
    have h : Tendsto (fun i => f i + (N i : ℂ) * (Complex.log (1 + g i) - g i)) l (𝓝 a) := by simpa only [add_zero] using hf.add herr
    apply h.congr'
    filter_upwards [hmul] with i hi
    rw [mul_sub, hi]
    ring
  apply ((Complex.continuous_exp.tendsto _).comp hlog).congr'
  filter_upwards [hg.eventually_ne (by norm_num : (0 : ℂ) ≠ -1)] with i hi
  have hi' : 1 + g i ≠ 0 := by
    intro h
    apply hi
    linear_combination h
  change Complex.exp ((N i : ℂ) * Complex.log (1 + g i)) = (1 + g i) ^ N i
  rw [Complex.exp_nat_mul, Complex.exp_log hi']

theorem simple_zero_radius {f : ℂ → ℂ} {a d : ℂ} (hf : HasDerivAt f d a)
    (hd : d ≠ 0) :
    ∃ r > 0, ∀ z ∈ sphere a r, f z ≠ 0 := by
  have h := eventually_nhdsWithin_iff.mp (hf.eventually_ne (c := 0) hd)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r / 2, by positivity, fun z hz => hball ?_ ?_⟩
  · rw [mem_sphere] at hz
    rw [hz]
    linarith
  · have hdist := Metric.mem_sphere.mp hz
    intro hz'
    have : z = a := hz'
    subst z
    simp at hdist
    linarith

theorem stable_zero {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : TendstoUniformlyOn F f atTop (closedBall a r))
    (hf : Continuous f) (ha : f a = 0) (hn : ∀ z ∈ sphere a r, f z ≠ 0)
    (hhol : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball a r)) :
    ∀ᶠ n in atTop, ∃ z ∈ ball a r, F n z = 0 := by
  obtain ⟨b, hb, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hf.norm.continuousOn
  let m := ‖f b‖
  have hm : 0 < m := norm_pos_iff.mpr (hn b hb)
  have hu := (Metric.tendstoUniformlyOn_iff.mp hF) (m / 3) (by positivity)
  filter_upwards [hu, hhol] with n hn' hnHol
  by_contra h
  push Not at h
  have hac : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hc : ‖F n a‖ < m / 3 := by
    simpa [ha, dist_eq_norm_sub', dist_comm] using hn' a hac
  have hsphere : ∀ z ∈ sphere a r, m / 3 < ‖F n z‖ := by
    intro z hz
    have hzdist := hn' z (sphere_subset_closedBall hz)
    have hh : m ≤ ‖f z‖ := hmin hz
    have htri := norm_sub_norm_le (f z) (F n z)
    rw [← dist_eq_norm] at htri
    linarith
  have hclosure : closure (ball a r) = closedBall a r := closure_ball a hr.ne'
  have hne : ∀ z ∈ closure (ball a r), F n z ≠ 0 := by
    rw [hclosure]
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
    · exact h _ (mem_ball.mpr hlt)
    · exact norm_pos_iff.mp ((by positivity : 0 < m / 3).trans (hsphere _ (mem_sphere.mpr heq)))
  have hinv : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball a r) :=
    ⟨hnHol.differentiableOn.inv fun z hz => h z hz, hnHol.continuousOn.inv₀ hne⟩
  obtain ⟨y, hy, hymax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball (nonempty_ball.mpr hr) hinv
  have hys : y ∈ sphere a r := by rwa [frontier_ball a hr.ne'] at hy
  have hle := hymax (show a ∈ closure (ball a r) from subset_closure (mem_ball_self hr))
  change ‖(F n a)⁻¹‖ ≤ ‖(F n y)⁻¹‖ at hle
  simp only [norm_inv] at hle
  have hapos : 0 < ‖F n a‖ := norm_pos_iff.mpr (h a (mem_ball_self hr))
  have hypos : 0 < ‖F n y‖ := (by positivity : 0 < m / 3).trans (hsphere _ hys)
  have hcomp := (inv_le_inv₀ hapos hypos).mp hle
  linarith [hsphere _ hys]

-- Choose the number of parallel paths and rescale around the target point.
noncomputable def pathNumber (z : ℂ) (n : ℕ) : ℕ :=
  ⌈‖1 - z‖ ^ (n + 1)⌉₊

theorem pathNumber_tendsto {z : ℂ} (hz : 1 < ‖1 - z‖) :
    Tendsto (pathNumber z) atTop atTop := by
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt hz).comp (tendsto_add_atTop_nat 1))

theorem pathNumber_pos {z : ℂ} (hz : 1 < ‖1 - z‖) (n : ℕ) : 0 < pathNumber z n := by
  exact Nat.ceil_pos.mpr (pow_pos ((by norm_num : 0 < (1 : ℝ)).trans hz) _)

theorem pathNumber_ratio {z : ℂ} (hz : 1 < ‖1 - z‖) :
    Tendsto (fun n => (pathNumber z n : ℝ) / ‖1 - z‖ ^ (n + 1)) atTop (𝓝 1) := by
  let r := fun n : ℕ => ‖1 - z‖ ^ (n + 1)
  have hr (n) : 0 < r n :=
    pow_pos ((by norm_num : 0 < (1 : ℝ)).trans hz) _
  have hrt : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hz).comp (tendsto_add_atTop_nat 1)
  apply tendsto_const_nhds.squeeze (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hrt))
  · intro n
    change 1 ≤ (⌈r n⌉₊ : ℝ) / r n
    rw [le_div_iff₀ (hr n), one_mul]
    exact Nat.le_ceil (r n)
  · intro n
    change (pathNumber z n : ℝ) / r n ≤ 1 + (r n)⁻¹
    rw [div_le_iff₀ (hr n), add_mul, one_mul, inv_mul_cancel₀ (hr n).ne']
    exact (Nat.ceil_lt_add_one (hr n).le).le

noncomputable def phaseLog (z a : ℂ) (n : ℕ) : ℂ :=
  Complex.log ((pathNumber z n : ℂ) * ((1 - z)⁻¹) ^ (n + 1) / a)

theorem log_div_tendsto {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {u : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : Tendsto (fun n => ‖u n‖) l (𝓝 r)) :
    Tendsto (fun n => Complex.log (u n) / (N n : ℂ)) l (𝓝 0) := by
  have hi : Tendsto (fun n => (N n : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hlog := (Real.continuousAt_log hr.ne').tendsto.comp hu
  have hbound : Tendsto (fun n => (|Real.log ‖u n‖| + Real.pi) * (N n : ℝ)⁻¹) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (hlog.abs.add_const Real.pi).mul hi
  apply squeeze_zero_norm _ hbound
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    ‖Complex.log (u n)‖ ≤ |Real.log ‖u n‖| + |(u n).arg| := by
      simpa [Complex.log, norm_mul] using
        (norm_add_le ((Real.log ‖u n‖ : ℝ) : ℂ) (((u n).arg : ℂ) * Complex.I))
    _ ≤ _ := add_le_add_right (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩) _

theorem phaseLog_tendsto {z a : ℂ} (hz : 1 < ‖1 - z‖) (ha : a ≠ 0) :
    Tendsto (fun n => phaseLog z a n / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
  apply log_div_tendsto (tendsto_add_atTop_nat 1) (r := ‖a‖⁻¹) (by positivity)
  simpa [norm_div, norm_mul, norm_pow, norm_inv, div_eq_mul_inv, inv_pow]
    using (pathNumber_ratio hz).mul_const ‖a‖⁻¹

noncomputable def thetaPoint (z a : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  1 - (1 - z) * Complex.exp ((phaseLog z a n - x) / ((n + 1 : ℕ) : ℂ))

theorem thetaPoint_tendsto {z a : ℂ} (hz : 1 < ‖1 - z‖) (ha : a ≠ 0) (x : ℂ) :
    Tendsto (fun p : ℕ × ℂ => thetaPoint z a p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 z) := by
  have ht : Tendsto (fun p : ℕ × ℂ => (phaseLog z a p.1 - p.2) / ((p.1 + 1 : ℕ) : ℂ))
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    have h₁ := (phaseLog_tendsto hz ha).comp (tendsto_fst (g := 𝓝 x))
    have h₂ := inv_nat_tendsto ((tendsto_add_atTop_nat 1).comp (tendsto_fst (g := 𝓝 x)))
    simpa [sub_div, div_eq_mul_inv, sub_mul, mul_zero, sub_zero, Function.comp_def] using
      h₁.sub ((tendsto_snd (f := atTop)).mul h₂)
  have h := (tendsto_const_nhds (x := (1 : ℂ))).sub
    (((Complex.continuous_exp.tendsto 0).comp ht).const_mul (1 - z))
  simpa [thetaPoint, Function.comp_def] using h

theorem thetaPoint_ne_one {z a : ℂ} (hz : 1 < ‖1 - z‖) (n : ℕ) (x : ℂ) :
    thetaPoint z a n x ≠ 1 := by
  have hz0 : 1 - z ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)).trans hz)
  unfold thetaPoint
  intro h
  exact mul_ne_zero hz0 (Complex.exp_ne_zero _) (by linear_combination -h)

theorem thetaPoint_phase {z a : ℂ} (hz : 1 < ‖1 - z‖) (ha : a ≠ 0) (n : ℕ) (x : ℂ) :
    ((1 - thetaPoint z a n x)⁻¹) ^ (n + 1) = a * Complex.exp x / (pathNumber z n : ℂ) := by
  have hz0 : 1 - z ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)).trans hz)
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  have hp : (pathNumber z n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pathNumber_pos hz n).ne'
  have hlog : (pathNumber z n : ℂ) * ((1 - z)⁻¹) ^ (n + 1) / a ≠ 0 :=
    div_ne_zero (mul_ne_zero hp (pow_ne_zero _ (inv_ne_zero hz0))) ha
  rw [thetaPoint, sub_sub_cancel, mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have h : ((n + 1 : ℕ) : ℂ) * -((phaseLog z a n - x) / ((n + 1 : ℕ) : ℂ)) =
      x - phaseLog z a n := by field_simp; ring
  rw [h, Complex.exp_sub, phaseLog, Complex.exp_log hlog]
  field_simp

theorem locallyUniform_of_joint {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hf : Continuous f)
    (h : ∀ x, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformly F f atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa using ((hf.tendsto x).comp tendsto_snd).dist (h x)

-- The level value disappears under normalization, leaving a simple zero.
noncomputable def scaledTheta (D : Polynomial ℂ) (c z a : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  let q := thetaPoint z a n x
  let u := a * Complex.exp x
  let p := pathNumber z n
  D.eval q * q * ((1 + (q - 1) * u / (p : ℂ)) ^ p +
    (q - 1) * (1 + (-u) / (p : ℂ)) ^ p) -
      c * (q * ((q - 1)⁻¹) ^ (n + 1)) ^ p

noncomputable def thetaLimit (D : Polynomial ℂ) (z a x : ℂ) : ℂ :=
  D.eval z * z * (Complex.exp ((z - 1) * (a * Complex.exp x)) +
    (z - 1) * Complex.exp (-(a * Complex.exp x)))

theorem scaledTheta_differentiable {D : Polynomial ℂ} {c z a : ℂ} (hz : 1 < ‖1 - z‖)
    (n : ℕ) : Differentiable ℂ (scaledTheta D c z a n) := by
  have hq : Differentiable ℂ (thetaPoint z a n) := by unfold thetaPoint; fun_prop
  have hi : Differentiable ℂ (fun x => (thetaPoint z a n x - 1)⁻¹) :=
    (hq.sub_const 1).inv fun x => sub_ne_zero.mpr (thetaPoint_ne_one hz n x)
  let p := pathNumber z n
  have hu : Differentiable ℂ (fun x => a * Complex.exp x) :=
    Complex.differentiable_exp.const_mul a
  have hq1 := hq.sub_const 1
  have hA := (((hq1.mul hu).div_const (p : ℂ)).const_add 1).pow p
  have hB := ((hu.neg.div_const (p : ℂ)).const_add 1).pow p
  have hTail := ((hq.mul (hi.pow (n + 1))).pow p).const_mul c
  exact (((D.differentiable.comp hq).mul hq).mul (hA.add (hq1.mul hB))).sub hTail

theorem scaledTheta_tendsto {D : Polynomial ℂ} {c z a : ℂ} (hz : 1 < ‖1 - z‖)
    (ha : a ≠ 0) (x : ℂ) :
    Tendsto (fun p : ℕ × ℂ => scaledTheta D c z a p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (thetaLimit D z a x)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hz1 : z - 1 ≠ 0 := by
    intro h
    have hz' : z = 1 := sub_eq_zero.mp h
    norm_num [hz'] at hz
  have hq := thetaPoint_tendsto hz ha x
  have hq1 := hq.sub_const 1
  have hN := (pathNumber_tendsto hz).comp (tendsto_fst (g := 𝓝 x))
  have ht := (tendsto_add_atTop_nat 1).comp (tendsto_fst (g := 𝓝 x))
  have hu : Tendsto (fun y : ℕ × ℂ => a * Complex.exp y.2) l (𝓝 (a * Complex.exp x)) :=
    ((Complex.continuous_exp.tendsto x).comp tendsto_snd).const_mul a
  have h₁ := euler_limit hN (hq1.mul hu)
  have h₂ := euler_limit hN hu.neg
  have hi : ‖(z - 1)⁻¹‖ < 1 := by
    rw [norm_inv, norm_sub_rev z (1 : ℂ)]
    exact inv_lt_one_of_one_lt₀ hz
  have hpows := variable_pow_zero ht (hq1.inv₀ hz1) hi
  have hbase : Tendsto (fun p : ℕ × ℂ =>
      thetaPoint z a p.1 p.2 * ((thetaPoint z a p.1 p.2 - 1)⁻¹) ^ (p.1 + 1)) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hq.mul hpows
  have htail := variable_pow_zero hN hbase (by simp : ‖(0 : ℂ)‖ < 1)
  have hD : Tendsto (fun p : ℕ × ℂ => D.eval (thetaPoint z a p.1 p.2)) l (𝓝 (D.eval z)) :=
    (D.continuous.tendsto _).comp hq
  simpa [thetaLimit, scaledTheta, Function.comp_def] using
    ((hD.mul hq).mul (h₁.add (hq1.mul h₂))).sub (htail.const_mul c)

theorem thetaLimit_factor (D : Polynomial ℂ) (z a x : ℂ) :
    thetaLimit D z a x = (D.eval z * z * Complex.exp (-(a * Complex.exp x))) *
      (Complex.exp ((z * a) * Complex.exp x) - (1 - z)) := by
  unfold thetaLimit
  rw [mul_assoc (D.eval z * z), mul_sub, ← Complex.exp_add]
  rw [show -(a * Complex.exp x) + z * a * Complex.exp x =
      (z - 1) * (a * Complex.exp x) by ring]
  ring

theorem thetaLimit_root {D : Polynomial ℂ} {z a : ℂ} (hz : 1 < ‖1 - z‖)
    (hz0 : z ≠ 0) (ha : a ≠ 0) (hD : D.eval z ≠ 0)
    (halog : z * a = Complex.log (1 - z)) :
    thetaLimit D z a 0 = 0 ∧ ∃ r > 0, ∀ x ∈ sphere (0 : ℂ) r, thetaLimit D z a x ≠ 0 := by
  let g := fun x : ℂ => Complex.exp ((z * a) * Complex.exp x) - (1 - z)
  have h₁ : 1 - z ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)).trans hz)
  have hg0 : g 0 = 0 := by
    simp [g, halog, Complex.exp_log h₁]
  have hg' : HasDerivAt g ((Complex.exp (z * a)) * (z * a)) 0 := by
    simpa [g, mul_comm] using (((Complex.hasDerivAt_exp 0).const_mul (z * a)).cexp.sub_const (1 - z))
  obtain ⟨r, hr, hg⟩ := simple_zero_radius hg'
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hz0 ha))
  refine ⟨?_, r, hr, fun x hx => ?_⟩
  · rw [thetaLimit_factor]
    exact mul_eq_zero_of_right _ hg0
  · rw [thetaLimit_factor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD hz0) (Complex.exp_ne_zero _)) (hg x hx)

-- Convert zeros of the normalized functions to chromatic level points.
theorem scaledTheta_zero {D : Polynomial ℂ} {c z a : ℂ} (hz : 1 < ‖1 - z‖) (ha : a ≠ 0)
    {n : ℕ} {x : ℂ} (hq0 : thetaPoint z a n x ≠ 0)
    (h : scaledTheta D c z a n x = 0) :
    D.eval (thetaPoint z a n x) *
      (thetaPolynomial n (pathNumber z n)).eval (thetaPoint z a n x) = c := by
  let q := thetaPoint z a n x
  let p := pathNumber z n
  let A := (q - 1) ^ (n + 1) / q
  let B := q * ((q - 1)⁻¹) ^ (n + 1)
  let u := a * Complex.exp x
  let S := (1 + (q - 1) * u / (p : ℂ)) ^ p + (q - 1) * (1 + (-u) / (p : ℂ)) ^ p
  have hq1 : q ≠ 1 := thetaPoint_ne_one hz n x
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hAB : B * A = 1 := by
    dsimp [B, A]
    have hq0' : q ≠ 0 := hq0
    rw [inv_pow, div_eq_mul_inv]
    calc
      _ = ((q - 1) ^ (n + 1) * ((q - 1) ^ (n + 1))⁻¹) * (q * q⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hqsub), mul_inv_cancel₀ hq0', one_mul]
  have hvalue : D.eval q * q * S = c * B ^ p := sub_eq_zero.mp h
  have heval : (thetaPolynomial n p).eval q = q * A ^ p * S := by
    rw [theta_eval_normalized n p hq0 hq1, thetaPoint_phase hz ha]
    simp only [S, A, u, p, q, mul_div_assoc, neg_div, ← sub_eq_add_neg]
  change D.eval q * (thetaPolynomial n p).eval q = c
  calc
    _ = (D.eval q * q * S) * A ^ p := by rw [heval]; ring
    _ = (c * B ^ p) * A ^ p := by rw [hvalue]
    _ = c := by rw [mul_assoc, ← mul_pow, hAB, one_pow, mul_one]

theorem theta_level {D : Polynomial ℂ} {z : ℂ} (hz : 1 < ‖1 - z‖) (hD : D.eval z ≠ 0)
    (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n p : ℕ, ∃ q : ℂ, ‖q - z‖ < ε ∧ D.eval q * (thetaPolynomial n p).eval q = c := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hz1 : 1 - z ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (1 : ℝ)).trans hz)
  let a := Complex.log (1 - z) / z
  have halog : z * a = Complex.log (1 - z) := mul_div_cancel₀ _ hz0
  have ha : a ≠ 0 := by
    intro h
    have hlog : Complex.log (1 - z) = 0 := by rw [← halog, h, mul_zero]
    have he := Complex.exp_log hz1
    rw [hlog, Complex.exp_zero] at he
    exact hz0 (by linear_combination he)
  obtain ⟨hlim0, r, hr, hlim⟩ := thetaLimit_root hz hz0 ha hD halog
  have hf : Continuous (thetaLimit D z a) := by unfold thetaLimit; fun_prop
  have hF := locallyUniform_of_joint hf (scaledTheta_tendsto (D := D) (c := c) hz ha)
  have hFu := tendstoLocallyUniformly_iff_forall_isCompact.mp hF _ (isCompact_closedBall (0 : ℂ) r)
  have hhol : ∀ᶠ n in atTop, DiffContOnCl ℂ (scaledTheta D c z a n) (ball 0 r) :=
    Eventually.of_forall fun n => (scaledTheta_differentiable hz n).differentiableOn.diffContOnCl
  have hroots := stable_zero hr hFu hf hlim0 hlim hhol
  have hQ := locallyUniform_of_joint (f := fun _ => z) continuous_const (thetaPoint_tendsto hz ha)
  have hQu := tendstoLocallyUniformly_iff_forall_isCompact.mp hQ _ (isCompact_closedBall (0 : ℂ) r)
  have hd : 0 < min ε ‖z‖ := lt_min hε (norm_pos_iff.mpr hz0)
  have hdist := Metric.tendstoUniformlyOn_iff.mp hQu _ hd
  obtain ⟨n, hroot, hn⟩ := (hroots.and hdist).exists
  obtain ⟨x, hx, hx0⟩ := hroot
  have hdq : ‖thetaPoint z a n x - z‖ < min ε ‖z‖ := by
    rw [← dist_eq_norm, _root_.dist_comm]
    exact hn x (ball_subset_closedBall hx)
  have hq0 : thetaPoint z a n x ≠ 0 := by
    intro h
    have hh := hdq.trans_le (min_le_right _ _)
    simp [h] at hh
  exact ⟨n, pathNumber z n, thetaPoint z a n x,
    hdq.trans_le (min_le_left _ _), scaledTheta_zero hz ha hq0 hx0⟩



theorem level_dense : ∀ c z : ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℂ),
      CountsColors G p ∧ ∃ w : ℂ, ‖w - z‖ < ε ∧ p.eval w = c := by
  intro c z ε hε
  obtain ⟨v, hv, hvi⟩ : ∃ v : ℂ, ‖v - z‖ < ε / 2 ∧ v.im ≠ 0 := by
    by_cases hz : z.im = 0
    · let δ : ℝ := ε / 4
      refine ⟨z + (δ : ℂ) * Complex.I, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp [δ]; positivity)]
        dsimp [δ]
        linarith
      · simpa [Complex.add_im, Complex.mul_im, hz] using (show δ ≠ 0 by dsimp [δ]; positivity)
    · exact ⟨z, by simpa using (show 0 < ε / 2 by positivity), hz⟩
  obtain ⟨k, hk⟩ := exists_nat_gt v.re
  let y := v - (k : ℂ)
  have hy : 1 < ‖1 - y‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp [y, Complex.sub_re]
    linarith
  let D := (coneFactor k).comp (X + C (k : ℂ))
  have hD : D.eval y ≠ 0 := by
    simpa [D, y, Polynomial.eval_comp] using coneFactor_ne k hvi
  obtain ⟨n, m, q, hq, hc⟩ := theta_level hy hD c (half_pos hε)
  let P := conePolynomial k (thetaPolynomial n m)
  obtain ⟨l, G, hG⟩ := relabel_count (cones k (theta n m)) P
    (cones_counts k _ _ (theta_counts n m))
  refine ⟨l, G, P, hG, q + (k : ℂ), ?_, ?_⟩
  · have hw : q + (k : ℂ) - z = (q - y) + (v - z) := by dsimp [y]; ring
    rw [hw]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · simpa [P, conePolynomial_eval, D, Polynomial.eval_comp] using hc
end OMA.Mo103491.ChromaticDensity

open scoped BigOperators
open Finset

namespace OMA.Mo103491

variable {α β V : Type*}

private def spanning [DecidableEq α] (e : α → V × V) (A : Finset α) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ k ∈ A, e k = (a, b)

private noncomputable def components [DecidableEq α] (e : α → V × V) (A : Finset α) : ℕ :=
  Nat.card (spanning e A).ConnectedComponent

private noncomputable def partition [Fintype α] [DecidableEq α]
    (e : α → V × V) (q v : ℂ) : ℂ :=
  ∑ A : Finset α, q ^ components e A * v ^ A.card

private theorem spanning_monotone [DecidableEq α] (e : α → V × V) :
    Monotone (spanning e) := by
  intro A B h a b hab
  rcases hab with ⟨hne, ⟨k, hk, he⟩ | ⟨k, hk, he⟩⟩
  · exact ⟨hne, Or.inl ⟨k, h hk, he⟩⟩
  · exact ⟨hne, Or.inr ⟨k, h hk, he⟩⟩

private theorem components_le [Finite V] [DecidableEq α] (e : α → V × V)
    (A : Finset α) : components e A ≤ Nat.card V := by
  apply Nat.card_le_card_of_surjective (spanning e A).connectedComponentMk
  exact Quot.mk_surjective

private theorem components_empty [DecidableEq α] (e : α → V × V) :
    components e ∅ = Nat.card V := by
  have he : spanning e ∅ = ⊥ := by ext a b; simp [spanning]
  unfold components
  rw [he]
  refine Nat.card_congr (Equiv.ofBijective ((⊥ : SimpleGraph V).connectedComponentMk) ⟨?_, ?_⟩).symm
  · intro a b hab
    exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact hab)
  · exact Quot.mk_surjective

private theorem components_insert [Finite V] [DecidableEq α]
    (e : α → V × V) (A : Finset α) (j : α) :
    components e A ≤ components e (insert j A) + 1 := by
  classical
  let G := spanning e A
  let H := spanning e (insert j A)
  let a := G.connectedComponentMk (e j).1
  let b := G.connectedComponentMk (e j).2
  let label := fun v : V => if G.connectedComponentMk v = b then a else G.connectedComponentMk v
  have ha : label (e j).1 = a := by
    change (if a = b then a else a) = a
    simp
  have hb : label (e j).2 = a := if_pos rfl
  have hadj {u v : V} (h : H.Adj u v) : label u = label v := by
    rcases h with ⟨hne, ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [he] using ha.trans hb.symm
      · have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound (G := G) (SimpleGraph.Adj.reachable
          ⟨hne, Or.inl ⟨i, hi, he⟩⟩)
        simp only [label, heq]
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [he] using hb.trans ha.symm
      · have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound (G := G) (SimpleGraph.Adj.reachable
          ⟨hne, Or.inr ⟨i, hi, he⟩⟩)
        simp only [label, heq]
  have hwalk {u v : V} (p : H.Walk u v) : label u = label v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  let lift : H.ConnectedComponent → G.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift label (fun _ _ p _ => hwalk p)
  let f : Option H.ConnectedComponent → G.ConnectedComponent :=
    fun c => c.elim b lift
  have hf : Function.Surjective f := by
    intro c
    by_cases hc : c = b
    · exact ⟨none, hc.symm⟩
    · obtain ⟨v, rfl⟩ := (show Function.Surjective G.connectedComponentMk from
        Quot.mk_surjective) c
      refine ⟨some (H.connectedComponentMk v), ?_⟩
      change label v = G.connectedComponentMk v
      exact if_neg hc
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  simpa [components, G, H, Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hf

private theorem rank_le_card [Finite V] [DecidableEq α] (e : α → V × V) (A : Finset α) :
    Nat.card V - components e A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [components_empty]
  | @insert j A hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    have := components_insert e A j
    omega

private theorem partition_eq_tutte {n m : ℕ} (e : Fin m → Fin n × Fin n)
    (x y : ℂ) :
    partition e ((x - 1) * (y - 1)) (y - 1) =
      (x - 1) ^ components e Finset.univ * (y - 1) ^ n * OMA.S_mo_103491.tutte e x y := by
  unfold partition OMA.S_mo_103491.tutte
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  have h₁ : components e A ≤ n := by simpa using components_le e A
  have h₂ : components e Finset.univ ≤ components e A :=
    SimpleGraph.ConnectedComponent.card_le_card_of_le (spanning_monotone e (Finset.subset_univ A))
  have h₃ : n - components e A ≤ A.card := by simpa using rank_le_card e A
  have hx : components e A =
      components e Finset.univ + (n - components e Finset.univ - (n - components e A)) := by omega
  have hy : components e A + A.card = n + (A.card - (n - components e A)) := by omega
  change _ = _ * _ * ((x - 1) ^ (n - components e Finset.univ - (n - components e A)) *
    (y - 1) ^ (A.card - (n - components e A)))
  rw [mul_pow, mul_assoc, ← pow_add, hy]
  conv_lhs => arg 1; rw [hx, pow_add]
  rw [pow_add]
  ring

private theorem spanning_image [DecidableEq α] [DecidableEq β] (e : α → V × V)
    (f : β → α) (B : Finset β) :
    spanning (e ∘ f) B = spanning e (B.image f) := by
  ext a b
  simp only [spanning, SimpleGraph.fromRel_adj, Finset.mem_image, Function.comp_apply]
  aesop

private theorem partition_reindex [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → V × V) (f : β ≃ α) (q v : ℂ) :
    partition (e ∘ f) q v = partition e q v := by
  unfold partition
  apply Fintype.sum_equiv (f.finsetCongr)
  intro B
  have hg := spanning_image e f B
  change q ^ components (e ∘ f) B * v ^ B.card =
    q ^ components e (B.map f.toEmbedding) * v ^ (B.map f.toEmbedding).card
  rw [Finset.card_map, Finset.map_eq_image]
  exact congrArg (fun G : SimpleGraph V => q ^ Nat.card G.ConnectedComponent * v ^ B.card) hg

private theorem sum_subset_weight [Fintype α] [DecidableEq α] (v : ℂ) :
    ∑ A : Finset α, v ^ A.card = (1 + v) ^ Fintype.card α := by
  simpa [Finset.prod_const, Finset.powerset_univ] using
    (Finset.prod_one_add (f := fun _ : α => v) (Finset.univ : Finset α)).symm

private def flatten [Fintype α] [DecidableEq α] [DecidableEq β]
    (F : α → Finset β) : Finset (α × β) :=
  Finset.univ.biUnion fun i => (F i).map ⟨Prod.mk i, Prod.mk_right_injective i⟩

private theorem mem_flatten [Fintype α] [DecidableEq α] [DecidableEq β]
    {F : α → Finset β} {i : α} {j : β} : (i, j) ∈ flatten F ↔ j ∈ F i := by
  simp [flatten, Prod.mk.injEq]

private def flattenEquiv [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    (α → Finset β) ≃ Finset (α × β) where
  toFun := flatten
  invFun A i := Finset.univ.filter fun j => (i, j) ∈ A
  left_inv F := by ext i j; simp [mem_flatten]
  right_inv A := by ext ⟨i, j⟩; simp [mem_flatten]

private def support [Fintype α] [DecidableEq β] (F : α → Finset β) : Finset α :=
  Finset.univ.filter fun i => (F i).Nonempty

private theorem image_flatten [Fintype α] [DecidableEq α] [DecidableEq β]
    (F : α → Finset β) : (flatten F).image Prod.fst = support F := by
  ext i
  change (i ∈ (flatten F).image Prod.fst) ↔ i ∈ (Finset.univ.filter fun k => (F k).Nonempty)
  rw [Finset.mem_image, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.Nonempty]
  constructor
  · rintro ⟨⟨_, j⟩, hj, rfl⟩
    exact ⟨j, mem_flatten.mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨(i, j), mem_flatten.mpr hj, rfl⟩

private theorem card_flatten [Fintype α] [DecidableEq α] [DecidableEq β]
    (F : α → Finset β) : (flatten F).card = ∑ i, (F i).card := by
  unfold flatten
  rw [Finset.card_biUnion]
  · simp
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at ha hb
    exact hij (ha.choose_spec.2.1.trans hb.choose_spec.2.1.symm)

private theorem sum_nonempty_weight [Fintype β] [DecidableEq β] (v : ℂ) :
    ∑ S ∈ (Finset.univ : Finset (Finset β)).erase ∅, v ^ S.card =
      (1 + v) ^ Fintype.card β - 1 := by
  have he := Finset.sum_erase_add (Finset.univ : Finset (Finset β))
    (fun S : Finset β => v ^ S.card) (Finset.mem_univ ∅)
  simp only [Finset.card_empty, pow_zero] at he
  rw [sum_subset_weight] at he
  exact eq_sub_of_add_eq he

private theorem partition_parallel [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → V × V) (q v : ℂ) :
    partition (e ∘ (Prod.fst : α × β → α)) q v =
      partition e q ((1 + v) ^ Fintype.card β - 1) := by
  let choices (B : Finset α) (i : α) : Finset (Finset β) :=
    if i ∈ B then Finset.univ.erase ∅ else {∅}
  have hchoices (B : Finset α) :
      Finset.univ.filter (fun F : α → Finset β => support F = B) =
        Fintype.piFinset (choices B) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro i
    by_cases h : i ∈ B
    · simp [choices, h, support, Finset.nonempty_iff_ne_empty]
    · simp [choices, h, support, Finset.nonempty_iff_ne_empty]
  unfold partition
  calc
    _ = ∑ F : α → Finset β, q ^ components e (support F) * ∏ i, v ^ (F i).card := by
      symm
      apply Fintype.sum_equiv (flattenEquiv : (α → Finset β) ≃ Finset (α × β))
      intro F
      change _ = q ^ components (e ∘ Prod.fst) (flatten F) * v ^ (flatten F).card
      simp only [components, spanning_image, image_flatten, card_flatten, Finset.prod_pow_eq_pow_sum]
    _ = ∑ B : Finset α, ∑ F ∈ Finset.univ.filter (fun F : α → Finset β => support F = B),
          q ^ components e (support F) * ∏ i, v ^ (F i).card :=
      (Finset.sum_fiberwise Finset.univ support _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      calc
        _ = ∑ F ∈ Finset.univ.filter (fun F : α → Finset β => support F = B),
            q ^ components e B * ∏ i, v ^ (F i).card := by
          apply Finset.sum_congr rfl
          intro F hF
          rw [(Finset.mem_filter.mp hF).2]
        _ = q ^ components e B * ∏ i, ∑ S ∈ choices B i, v ^ S.card := by
          rw [hchoices B, ← Finset.mul_sum, Finset.prod_univ_sum (choices B) (fun _ S => v ^ S.card)]
        _ = _ := by
          congr 1
          calc
            _ = ∏ i : α, if i ∈ B then (1 + v) ^ Fintype.card β - 1 else 1 := by
              apply Finset.prod_congr rfl
              intro i _
              by_cases hi : i ∈ B
              · simp only [choices, if_pos hi, sum_nonempty_weight]
              · simp [choices, hi]
            _ = _ := by rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]

private theorem partition_parallel_fin {n m : ℕ} (e : Fin m → Fin n × Fin n) (k : ℕ)
    (q y : ℂ) :
    partition (e ∘ Prod.fst ∘ (finProdFinEquiv : Fin m × Fin k ≃ Fin (m * k)).symm)
      q (y - 1) = partition e q (y ^ k - 1) := by
  rw [← Function.comp_assoc, partition_reindex (e ∘ Prod.fst)]
  simpa using partition_parallel (β := Fin k) e q (y - 1)

open Filter Polynomial
open scoped Topology

private theorem components_lt_of_nonempty [Finite V] [DecidableEq α]
    (e : α → V × V) (hne : ∀ i, (e i).1 ≠ (e i).2) {A : Finset α}
    (hA : A.Nonempty) : components e A < Nat.card V := by
  classical
  let G := spanning e A
  let : Fintype V := Fintype.ofFinite V
  have hn : ¬ Function.Injective G.connectedComponentMk := by
    intro hi
    obtain ⟨i, hiA⟩ := hA
    have ha : G.Adj (e i).1 (e i).2 := ⟨hne i, Or.inl ⟨i, hiA, by simp⟩⟩
    exact hne i (hi (SimpleGraph.ConnectedComponent.sound ha.reachable))
  simpa [components, G, Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective G.connectedComponentMk Quot.mk_surjective hn

private noncomputable def partitionPoly [Fintype α] [DecidableEq α]
    (e : α → V × V) (v : ℂ) : ℂ[X] :=
  ∑ A : Finset α, C (v ^ A.card) * X ^ components e A

private theorem eval_partitionPoly [Fintype α] [DecidableEq α]
    (e : α → V × V) (q v : ℂ) : (partitionPoly e v).eval q = partition e q v := by
  simp [partitionPoly, partition, Polynomial.eval_finsetSum, mul_comm]

private theorem partitionPoly_monic [Fintype α] [DecidableEq α] [Finite V]
    (e : α → V × V) (hne : ∀ i, (e i).1 ≠ (e i).2) (v : ℂ) :
    (partitionPoly e v).Monic ∧ (partitionPoly e v).natDegree = Nat.card V := by
  have hdeg : (partitionPoly e v).natDegree ≤ Nat.card V := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    unfold partitionPoly
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro A _
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    have := components_le e A
    omega
  have hC : (partitionPoly e v).coeff (Nat.card V) = 1 := by
    unfold partitionPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (∅ : Finset α)]
    · simp [components_empty]
    · intro A _ hA
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have := components_lt_of_nonempty e hne (Finset.nonempty_iff_ne_empty.mpr hA)
      omega
    · simp
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hdeg hC,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by simp [hC])⟩

private theorem pow_card_le_norm_prod (M : Multiset ℂ) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ w ∈ M, r ≤ ‖z - w‖) : r ^ M.card ≤ ‖(M.map fun w => z - w).prod‖ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons w M ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_comm ‖z - w‖]
    exact mul_le_mul (ih (fun u hu => h u (Multiset.mem_cons_of_mem hu)))
      (h w (Multiset.mem_cons_self _ _)) hr (norm_nonneg _)

private theorem monic_root_near {p : ℂ[X]} (hp : p.Monic) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (he : ‖p.eval z‖ < r ^ p.natDegree) : ∃ w, p.eval w = 0 ∧ ‖z - w‖ < r := by
  classical
  by_contra! h
  have hs := IsAlgClosed.splits p
  have hdist : ∀ w ∈ p.roots, r ≤ ‖z - w‖ := fun w hw =>
    h w ((Polynomial.mem_roots hp.ne_zero).mp hw)
  have he' := pow_card_le_norm_prod p.roots z r hr.le hdist
  rw [← hs.eval_eq_prod_roots_of_monic hp, ← hs.natDegree_eq_card_roots] at he'
  exact he.not_ge he'

private theorem partition_continuous [Fintype α] [DecidableEq α] (e : α → V × V) (q : ℂ) :
    Continuous (partition e q) := by
  unfold partition
  fun_prop

private theorem interior_approx {n m : ℕ} (e : Fin m → Fin n × Fin n)
    (hne : ∀ i, (e i).1 ≠ (e i).2) {q y : ℂ} (hy : ‖y‖ < 1)
    (hq : partition e q (-1) = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (w : ℂ), partition e w (y ^ k - 1) = 0 ∧ ‖q - w‖ < r := by
  have ht : Tendsto (fun k : ℕ => partition e q (y ^ k - 1)) atTop (𝓝 0) := by
    have hy' : Tendsto (fun k : ℕ => y ^ k - 1) atTop (𝓝 (-1 : ℂ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy).sub_const (1 : ℂ)
    simpa [hq, Function.comp_def] using ((partition_continuous e q).continuousAt (x := (-1 : ℂ))).tendsto.comp hy'
  have hev : ∀ᶠ k in atTop, ‖partition e q (y ^ k - 1)‖ < r ^ n := by
    exact (tendsto_order.mp (by simpa using ht.norm)).2 _ (pow_pos hr n)
  obtain ⟨k, hk⟩ := hev.exists
  let p := partitionPoly e (y ^ k - 1)
  have hp := partitionPoly_monic e hne (y ^ k - 1)
  have hd : p.natDegree = n := by simpa [p] using hp.2
  obtain ⟨w, hw, hdist⟩ := monic_root_near hp.1 hr (by rwa [hd, eval_partitionPoly])
  exact ⟨k, w, by simpa [p, eval_partitionPoly] using hw, hdist⟩

private theorem components_insert_of_separated [Finite V] [DecidableEq α]
    (e : α → V × V) (A : Finset α) (j : α)
    (h : ¬ (spanning e A).Reachable (e j).1 (e j).2) :
    components e A = components e (insert j A) + 1 := by
  classical
  apply le_antisymm (components_insert e A j)
  let G := spanning e A
  let H := spanning e (insert j A)
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hGH : G ≤ H := spanning_monotone e (Finset.subset_insert _ _)
  let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hGH)
  have he : (e j).1 ≠ (e j).2 := by
    intro he
    exact h (he ▸ SimpleGraph.Reachable.rfl)
  have heH : H.Adj (e j).1 (e j).2 := ⟨he, Or.inl ⟨j, by simp, by simp⟩⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    apply h
    apply SimpleGraph.ConnectedComponent.exact
    apply hi
    exact SimpleGraph.ConnectedComponent.sound heH.reachable
  have hlt := Fintype.card_lt_of_surjective_not_injective f
    (SimpleGraph.ConnectedComponent.surjective_map_ofLE hGH) hn
  simpa [components, G, H, Nat.card_eq_fintype_card] using hlt

private def cycleEdges (p : ℕ) [NeZero p] (i : Fin p) : Fin p × Fin p := (i, i + 1)

private theorem cycleEdges_separated {n : ℕ} (A : Finset (Fin (n + 3))) (j t : Fin (n + 3))
    (hj : j ∉ A) (ht : t ∉ A) (htj : t ≠ j) :
    ¬ (spanning (cycleEdges (n + 3)) A).Reachable j (j + 1) := by
  let shift (v : Fin (n + 3)) := (v - (t + 1)).val
  have hshift (i : Fin (n + 3)) (hi : i ≠ t) : shift (i + 1) = shift i + 1 := by
    change ((i + 1) - (t + 1)).val = (i - (t + 1)).val + 1
    have he : (i + 1) - (t + 1) = (i - (t + 1)) + 1 := by abel
    rw [he, Fin.val_add_eq_of_add_lt]
    · simp
    · have hlt := (i - (t + 1)).isLt
      have hne : (i - (t + 1)).val ≠ n + 2 := by
        intro hbad
        have hlast : i - (t + 1) = (t - (t + 1)) := by
          apply Fin.ext
          rw [hbad, show t - (t + 1) = -(1 : Fin (n + 3)) by abel]
          simp [Fin.val_neg]
        exact hi (sub_left_injective hlast)
      have hone : (1 : Fin (n + 3)).val = 1 := by simp
      omega
  have hinj : Function.Injective shift := fun _ _ h => sub_left_injective (Fin.ext h)
  let label (v : Fin (n + 3)) := shift v ≤ shift j
  have hstep {a b : Fin (n + 3)} (hab : (spanning (cycleEdges (n + 3)) A).Adj a b) :
      label a ↔ label b := by
    have hpos (i : Fin (n + 3)) (hi : i ∈ A) : label i ↔ label (i + 1) := by
      have hs := hshift i (fun he => ht (he ▸ hi))
      have hd : shift i ≠ shift j := fun he => hj ((hinj he) ▸ hi)
      change shift i ≤ shift j ↔ shift (i + 1) ≤ shift j
      omega
    rcases hab with ⟨_, ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩
    · have H := hpos i hi
      change label (cycleEdges (n + 3) i).1 ↔ label (cycleEdges (n + 3) i).2 at H
      rwa [he] at H
    · have H := (hpos i hi).symm
      change label (cycleEdges (n + 3) i).2 ↔ label (cycleEdges (n + 3) i).1 at H
      rwa [he] at H
  have hw {a b : Fin (n + 3)} (w : (spanning (cycleEdges (n + 3)) A).Walk a b) :
      label a ↔ label b := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  rintro ⟨w⟩
  have he := (hw w).mp (show label j from le_rfl)
  change shift (j + 1) ≤ shift j at he
  rw [hshift j htj.symm] at he
  omega

private theorem cycleComponents_proper {n : ℕ} (A : Finset (Fin (n + 3)))
    (hA : A ≠ Finset.univ) : components (cycleEdges (n + 3)) A = n + 3 - A.card := by
  induction A using Finset.induction_on with
  | empty => simp [components_empty]
  | @insert j A hj ih =>
    obtain ⟨t, ht⟩ : ∃ t : Fin (n + 3), t ∉ insert j A := by
      by_contra! h
      exact hA (Finset.eq_univ_of_forall h)
    have ht' : t ∉ A := fun h => ht (Finset.mem_insert_of_mem h)
    have htj : t ≠ j := fun he => ht (he ▸ Finset.mem_insert_self _ _)
    have hSep := cycleEdges_separated A j t hj ht' htj
    have hIns := components_insert_of_separated (cycleEdges (n + 3)) A j hSep
    have hc := Finset.card_le_univ (s := insert j A)
    rw [Finset.card_insert_of_notMem hj] at hc ⊢
    rw [ih (fun he => ht' (he ▸ Finset.mem_univ _))] at hIns
    simp only [Fintype.card_fin] at hc
    omega

private theorem spanning_cycle_full (n : ℕ) :
    spanning (cycleEdges (n + 3)) Finset.univ = SimpleGraph.cycleGraph (n + 3) := by
  ext a b
  rw [SimpleGraph.cycleGraph_adj]
  change (a ≠ b ∧ ((∃ i ∈ Finset.univ, (i, i + 1) = (a, b)) ∨
    (∃ i ∈ Finset.univ, (i, i + 1) = (b, a)))) ↔ _
  have h1 : (1 : Fin (n + 3)) ≠ 0 := by simp
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, exists_eq_left, sub_eq_iff_eq_add']
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact ⟨fun he => h1 (by simpa [he] using h.symm), Or.inr h.symm⟩
    · exact ⟨fun he => h1 (by simpa [he] using h.symm), Or.inl h.symm⟩

private theorem cycleComponents_full (n : ℕ) :
    components (cycleEdges (n + 3)) Finset.univ = 1 := by
  unfold components
  rw [spanning_cycle_full]
  have h := @SimpleGraph.cycleGraph_connected (n + 2)
  let : Unique (SimpleGraph.cycleGraph (n + 3)).ConnectedComponent :=
    ⟨⟨(SimpleGraph.cycleGraph (n + 3)).connectedComponentMk 0⟩,
      fun c => @Subsingleton.elim _ h.preconnected.subsingleton_connectedComponent c _⟩
  exact Nat.card_unique

private theorem cycle_partition (n : ℕ) (q v : ℂ) :
    partition (cycleEdges (n + 3)) q v = (q + v) ^ (n + 3) + (q - 1) * v ^ (n + 3) := by
  classical
  let N := n + 3
  have hprod :
      ∑ A : Finset (Fin N), v ^ A.card * q ^ (N - A.card) = (q + v) ^ N := by
    simpa [Finset.prod_const, Finset.powerset_univ, Finset.card_sdiff_of_subset,
      Finset.subset_univ, add_comm] using
      (Finset.prod_add (fun _ : Fin N => v) (fun _ : Fin N => q) Finset.univ).symm
  have he : ∑ A : Finset (Fin N), (q ^ components (cycleEdges N) A * v ^ A.card -
      v ^ A.card * q ^ (N - A.card)) = (q - 1) * v ^ N := by
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin N))]
    · simp [cycleComponents_full, N]; ring
    · intro A _ hA
      rw [cycleComponents_proper A hA]
      ring
    · simp
  rw [Finset.sum_sub_distrib, hprod] at he
  exact eq_add_of_sub_eq' he

private theorem tendsto_inv_nat_complex :
    Tendsto (fun p : ℕ => (p : ℂ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ => (p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero,
    Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h

private theorem exp_div_limit {L : ℂ} (hL : L ≠ 0) :
    Tendsto (fun p : ℕ => (p : ℂ) * (Complex.exp (L / p) - 1)) atTop (𝓝 L) := by
  have h : Tendsto (fun p : ℕ => L / (p : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [div_eq_mul_inv] using tendsto_inv_nat_complex.const_mul L
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
      exact div_ne_zero hL (Nat.cast_ne_zero.mpr hp.ne')
  have ht := ((Complex.hasDerivAt_exp (0 : ℂ)).tendsto_slope_zero).comp h
  have hh : Tendsto (fun p : ℕ => L * ((L / (p : ℂ))⁻¹ *
      (Complex.exp (L / p) - 1))) atTop (𝓝 L) := by
    simpa [smul_eq_mul, Function.comp_def] using ht.const_mul L
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with p hp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp

private theorem log_div_limit {f : ℕ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun k => ‖f k‖) atTop (𝓝 a)) :
    Tendsto (fun k => Complex.log (f k) / (k : ℂ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun k => Real.log ‖f k‖) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp hf
  let bound := |Real.log a| + 1 + Real.pi
  have hbound : ∀ᶠ k in atTop, ‖Complex.log (f k)‖ ≤ bound := by
    have habs : ∀ᶠ k in atTop, |Real.log ‖f k‖| < |Real.log a| + 1 :=
      (hr.abs).eventually_lt_const (by linarith)
    filter_upwards [habs] with k hk
    have hi : |(f k).arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    unfold Complex.log
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    dsimp [bound]
    linarith
  apply squeeze_zero_norm' (a := fun k : ℕ => bound * ‖(k : ℂ)⁻¹‖)
  · filter_upwards [hbound] with k hk
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  · simpa using tendsto_inv_nat_complex.norm.const_mul bound

private theorem cycle_zero {q L : ℂ} (hq : q ≠ 0) (hL : Complex.exp L = 1 - q)
    (n : ℕ) :
    let p := n + 3
    let w := q / (Complex.exp (L / (p : ℂ)) - 1)
    partition (cycleEdges p) q w = 0 := by
  dsimp
  let r := Complex.exp (L / ((n + 3 : ℕ) : ℂ))
  have hr : r ^ (n + 3) = 1 - q := by
    unfold r
    rw [← Complex.exp_nat_mul, ← hL]
    congr 1
    have hn : ((n + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by omega)
    field_simp
  have hr1 : r - 1 ≠ 0 := by
    intro he
    have hr' : r = 1 := sub_eq_zero.mp he
    simp [hr'] at hr
    exact hq (by linear_combination hr)
  change partition (cycleEdges (n + 3)) q (q / (r - 1)) = 0
  rw [cycle_partition, show q + q / (r - 1) = r * (q / (r - 1)) by field_simp; ring,
    mul_pow, hr]
  ring

private theorem exterior_approx {q y : ℂ} (hq : q ≠ 0) (hq1 : q ≠ 1) (hy : 1 < ‖y‖) :
    ∃ (Y : ℕ → ℂ), Tendsto Y atTop (𝓝 y) ∧
      ∀ᶠ k in atTop, ∃ n : ℕ, partition (cycleEdges (n + 3)) q (Y k ^ k - 1) = 0 := by
  let L := Complex.log (1 - q)
  have heL : Complex.exp L = 1 - q := Complex.exp_log (sub_ne_zero.mpr hq1.symm)
  have hL : L ≠ 0 := by
    intro h
    rw [h, Complex.exp_zero] at heL
    exact hq (by linear_combination heL)
  let p (k : ℕ) := ⌊‖y‖ ^ k⌋₊
  let W (p : ℕ) := 1 + q / (Complex.exp (L / (p : ℂ)) - 1)
  let R (k : ℕ) := W (p k) / y ^ k
  let Y (k : ℕ) := y * Complex.exp (Complex.log (R k) / (k : ℂ))
  have hp' : Tendsto (fun k : ℕ => ‖y‖ ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hy
  have hp : Tendsto p atTop atTop := tendsto_nat_floor_atTop.comp hp'
  have hW : Tendsto (fun p : ℕ => W p / (p : ℂ)) atTop (𝓝 (q / L)) := by
    have hlim := tendsto_inv_nat_complex.add
      (tendsto_const_nhds.div (exp_div_limit hL) hL : Tendsto
        (fun p : ℕ => q / ((p : ℂ) * (Complex.exp (L / p) - 1))) atTop (𝓝 (q / L)))
    simpa [W, add_div, div_div, mul_comm, one_div] using hlim
  have hr : Tendsto (fun k => ‖R k‖) atTop (𝓝 ‖q / L‖) := by
    have hfloor : Tendsto (fun k : ℕ => (p k : ℝ) / ‖y‖ ^ k) atTop (𝓝 1) :=
      (tendsto_nat_floor_div_atTop (R := ℝ)).comp hp'
    have ht := (hW.norm.comp hp).mul hfloor
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hp.eventually_ge_atTop 3] with k hk
    have hpk : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, R, norm_div, norm_pow, Complex.norm_natCast]
    field_simp
  have hlim := log_div_limit (norm_pos_iff.mpr (div_ne_zero hq hL)) hr
  have hY : Tendsto Y atTop (𝓝 y) := by
    simpa [Y, Function.comp_def] using
      (Complex.continuous_exp.continuousAt.tendsto.comp hlim).const_mul y
  refine ⟨Y, hY, ?_⟩
  have hY0 : ∀ᶠ k in atTop, R k ≠ 0 :=
    (hr.eventually_const_lt (norm_pos_iff.mpr (div_ne_zero hq hL))).mono fun k hk =>
      norm_ne_zero_iff.mp hk.ne'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hp.eventually_ge_atTop 3, hY0] with k hk hp3 hR
  have hy0 : y ≠ 0 := by
    intro he
    norm_num [he] at hy
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpow : Y k ^ k = W (p k) := by
    dsimp only [Y]
    rw [mul_pow, ← Complex.exp_nat_mul, show (k : ℂ) * (Complex.log (R k) / (k : ℂ)) =
      Complex.log (R k) by field_simp, Complex.exp_log hR]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hy0)
  obtain ⟨n, hn⟩ : ∃ n, p k = n + 3 := ⟨p k - 3, by omega⟩
  refine ⟨n, ?_⟩
  rw [hpow, hn]
  simpa [W] using cycle_zero hq heL n

private def partitionZeros : Set (ℂ × ℂ) :=
  {z | z.1 ≠ 0 ∧ z.2 ≠ 1 ∧
    ∃ (n m : ℕ) (e : Fin m → Fin n × Fin n), partition e z.1 (z.2 - 1) = 0}

private def tutteZeros : Set (ℂ × ℂ) :=
  {z | ∃ (n m : ℕ) (e : Fin m → Fin n × Fin n), OMA.S_mo_103491.tutte e z.1 z.2 = 0}

private noncomputable def chart (z : ℂ × ℂ) : ℂ × ℂ :=
  (1 + z.1 / (z.2 - 1), z.2)

private theorem chart_maps : Set.MapsTo chart partitionZeros tutteZeros := by
  rintro ⟨q, y⟩ ⟨hq, hy, n, m, e, he⟩
  let x := 1 + q / (y - 1)
  have hy0 : y - 1 ≠ 0 := sub_ne_zero.mpr hy
  have hx0 : x - 1 ≠ 0 := by
    simpa [x] using div_ne_zero hq hy0
  have hx : (x - 1) * (y - 1) = q := by
    simp [x, hy0]
  have hw := partition_eq_tutte e x y
  rw [hx, he] at hw
  change ∃ n m e, OMA.S_mo_103491.tutte e x y = 0
  exact ⟨n, m, e, (mul_eq_zero.mp hw.symm).resolve_left
    (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hy0))⟩

private def monochromatic [DecidableEq α] (e : α → V × V) (A : Finset α)
    (f : V → β) : Prop :=
  ∀ i ∈ A, f (e i).1 = f (e i).2

private def properColoring [Fintype α] (e : α → V × V) (f : V → β) : Prop :=
  ∀ i, f (e i).1 ≠ f (e i).2

private def monochromaticEquiv [DecidableEq α] (e : α → V × V) (A : Finset α) :
    {f : V → β // monochromatic e A f} ≃ ((spanning e A).ConnectedComponent → β) where
  toFun f := SimpleGraph.ConnectedComponent.lift f.1 (by
    intro u v w path
    clear path
    have hstep {a b : V} (h : (spanning e A).Adj a b) : f.1 a = f.1 b := by
      rcases h with ⟨_, ⟨i, hi, he⟩ | ⟨i, hi, he⟩⟩
      · simpa [he] using f.2 i hi
      · simpa [he] using (f.2 i hi).symm
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih)
  invFun F := ⟨F ∘ (spanning e A).connectedComponentMk, by
    intro i hi
    by_cases hn : (e i).1 = (e i).2
    · simp [hn]
    · have h : (spanning e A).Adj (e i).1 (e i).2 := ⟨hn, Or.inl ⟨i, hi, by simp⟩⟩
      exact congrArg F (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    rfl
  right_inv F := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => rfl

private theorem monochromatic_card [Finite V] [DecidableEq α] (e : α → V × V)
    (A : Finset α) (t : ℕ) :
    Nat.card {f : V → Fin t // monochromatic e A f} = t ^ components e A := by
  rw [Nat.card_congr (monochromaticEquiv e A), Nat.card_fun]
  simp [components]

private theorem sum_indicator_card {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℂ) else 0) = (Nat.card (Subtype p) : ℂ) := by
  classical
  rw [Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype p]

private theorem chromatic_counts [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (e : α → V × V) (t : ℕ) :
    partition e (t : ℂ) (-1) = (Nat.card {f : V → Fin t // properColoring e f} : ℂ) := by
  classical
  let δ (f : V → Fin t) (i : α) : ℂ := if f (e i).1 = f (e i).2 then 1 else 0
  have hp (f : V → Fin t) :
      (if properColoring e f then (1 : ℂ) else 0) = ∏ i : α, (1 + (-δ f i)) := by
    have he (i : α) : (1 + (-δ f i)) = if f (e i).1 ≠ f (e i).2 then (1 : ℂ) else 0 := by
      by_cases h : f (e i).1 = f (e i).2 <;> simp [δ, h]
    simp_rw [he]
    rw [Fintype.prod_boole]
    by_cases h : ∀ i, f (e i).1 ≠ f (e i).2 <;> simp [properColoring, h]
  have hm (f : V → Fin t) (A : Finset α) :
      (∏ i ∈ A, -δ f i) = (-1 : ℂ) ^ A.card *
        (if monochromatic e A f then 1 else 0) := by
    by_cases h : monochromatic e A f
    · rw [if_pos h, mul_one, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [δ, h i hi]
    · rw [if_neg h, mul_zero]
      change ¬ ∀ i ∈ A, f (e i).1 = f (e i).2 at h
      push_neg at h
      obtain ⟨i, hi, hne⟩ := h
      exact Finset.prod_eq_zero hi (by simp [δ, hne])
  unfold partition
  symm
  calc
    _ = ∑ f : V → Fin t, if properColoring e f then (1 : ℂ) else 0 :=
      (sum_indicator_card _).symm
    _ = ∑ f : V → Fin t, ∑ A : Finset α, ∏ i ∈ A, -δ f i := by
      apply Finset.sum_congr rfl
      intro f _
      rw [hp f, Finset.prod_one_add, Finset.powerset_univ]
    _ = ∑ A : Finset α, ∑ f : V → Fin t, ∏ i ∈ A, -δ f i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      simp_rw [hm, ← Finset.mul_sum, sum_indicator_card, monochromatic_card,
        Nat.cast_pow, mul_comm]

private def chromaticZeros : Set ℂ :=
  {q | ∃ (n m : ℕ) (e : Fin m → Fin n × Fin n),
    (∀ i, (e i).1 ≠ (e i).2) ∧ partition e q (-1) = 0}

private abbrev enumEdges {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // G.Adj p.1 p.2}

private def coloringEquiv {n t : ℕ} (G : SimpleGraph (Fin n))
    {m : ℕ} (f : Fin m ≃ enumEdges G) :
    {c : Fin n → Fin t // properColoring (Subtype.val ∘ f) c} ≃ G.Coloring (Fin t) where
  toFun c := SimpleGraph.Coloring.mk c.val (by
    intro v w h
    obtain ⟨i, hi⟩ := f.surjective ⟨(v, w), h⟩
    have hc := c.property i
    change c.val (f i).val.1 ≠ c.val (f i).val.2 at hc
    rwa [hi] at hc)
  invFun c := ⟨c, fun i => c.valid (f i).property⟩
  left_inv c := by cases c; rfl
  right_inv c := by ext v; rfl

private theorem realize_chromatic {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℂ[X])
    (hp : ∀ t : ℕ, p.eval (t : ℂ) = (Nat.card (G.Coloring (Fin t)) : ℂ)) :
    ∃ (m : ℕ) (e : Fin m → Fin n × Fin n), (∀ i, (e i).1 ≠ (e i).2) ∧
      ∀ q : ℂ, partition e q (-1) = p.eval q := by
  classical
  let : Fintype (enumEdges G) := Fintype.ofFinite _
  let f := (Fintype.equivFin (enumEdges G)).symm
  let e := Subtype.val ∘ f
  refine ⟨_, e, fun i => G.ne_of_adj (f i).property, ?_⟩
  have he : partitionPoly e (-1) = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨t, rfl⟩
    change (partitionPoly e (-1)).eval (t : ℂ) = p.eval (t : ℂ)
    rw [eval_partitionPoly, chromatic_counts, hp t, Nat.card_congr (coloringEquiv G f)]
  intro q
  rw [← eval_partitionPoly, he]

private theorem chromatic_dense : Dense chromaticZeros := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, G, P, hP, w, hw, hw0⟩ :=
    OMA.Mo103491.ChromaticDensity.level_dense 0 z ε hε
  obtain ⟨m, e, he, heval⟩ := realize_chromatic G P hP
  exact ⟨w, ⟨n, m, e, he, (heval w).trans hw0⟩, by
    rwa [dist_comm, dist_eq_norm]⟩

private theorem interior_mem_closure (hc : Dense chromaticZeros) {q y : ℂ}
    (hq : q ≠ 0) (hy : ‖y‖ < 1) : (q, y) ∈ closure partitionZeros := by
  have hy1 : y ≠ 1 := by intro h; simp [h] at hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := min ε ‖q‖
  have hr : 0 < r := lt_min hε (norm_pos_iff.mpr hq)
  obtain ⟨a, ⟨n, m, e, he, hzero⟩, ha⟩ :=
    Metric.mem_closure_iff.mp (hc q) (r / 2) (by positivity)
  obtain ⟨k, b, hb, hab⟩ := interior_approx e he hy hzero (r := r / 2) (by positivity)
  have hqb : dist q b < r := by
    have hab' : dist a b < r / 2 := by simpa [dist_eq_norm] using hab
    linarith [dist_triangle q a b]
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, dist_zero_right] at hqb
    exact hqb.not_ge (min_le_right _ _)
  let e' := e ∘ Prod.fst ∘ (finProdFinEquiv : Fin m × Fin k ≃ Fin (m * k)).symm
  have hb' : partition e' b (y - 1) = 0 := (partition_parallel_fin e k b y).trans hb
  refine ⟨(b, y), ⟨hb0, hy1, n, m * k, e', hb'⟩, ?_⟩
  simpa [Prod.dist_eq] using hqb.trans_le (min_le_left ε ‖q‖)

private theorem exterior_mem_closure {q y : ℂ} (hq : q ≠ 0) (hq1 : q ≠ 1)
    (hy : 1 < ‖y‖) : (q, y) ∈ closure partitionZeros := by
  obtain ⟨Y, hY, hzero⟩ := exterior_approx hq hq1 hy
  apply mem_closure_of_tendsto
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => q) atTop (𝓝 q)).prodMk_nhds hY)
  filter_upwards [hzero, hY.norm.eventually_const_lt hy] with k hk hyk
  obtain ⟨n, hn⟩ := hk
  let N := n + 3
  let e := cycleEdges N ∘ Prod.fst ∘ (finProdFinEquiv : Fin N × Fin k ≃ Fin (N * k)).symm
  have hy1 : Y k ≠ 1 := by intro h; simp [h] at hyk
  refine ⟨hq, hy1, N, N * k, e, ?_⟩
  exact (partition_parallel_fin (cycleEdges N) k q (Y k)).trans hn

private theorem generic_dense :
    Dense {z : ℂ × ℂ | ‖z.2‖ ≠ 1 ∧
      (z.1 - 1) * (z.2 - 1) ≠ 0 ∧ (z.1 - 1) * (z.2 - 1) ≠ 1} := by
  intro ⟨x, y⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have dy : Dense {y' : ℂ | ‖y'‖ ≠ 1} := by
    have hd : Dense ((Metric.sphere (0 : ℂ) 1)ᶜ) :=
      interior_eq_empty_iff_dense_compl.mp (interior_sphere' _ _)
    simpa [Metric.sphere, dist_zero_right, Set.compl_ofPred] using hd
  obtain ⟨y', hy', hyε⟩ := Metric.mem_closure_iff.mp (dy y) ε hε
  have hy1 : y' ≠ 1 := by intro he; exact hy' (by simp [he])
  let a := 1 + (y' - 1)⁻¹
  have dx : Dense (({1}ᶜ : Set ℂ) ∩ {a}ᶜ) :=
    (dense_compl_singleton 1).inter_of_isOpen_right (dense_compl_singleton a) isOpen_compl_singleton
  obtain ⟨x', hx', hxε⟩ := Metric.mem_closure_iff.mp (dx x) ε hε
  have hx1 : x' ≠ 1 := hx'.1
  have hxa : x' ≠ a := hx'.2
  refine ⟨(x', y'), ⟨hy', mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hy1), ?_⟩, ?_⟩
  · intro he
    apply hxa
    have he' : x' - 1 = (y' - 1)⁻¹ := by
      exact (eq_div_iff (sub_ne_zero.mpr hy1)).mpr he |>.trans (one_div _)
    dsimp [a]
    linear_combination he'
  · exact max_lt hxε hyε

private theorem density_of_chromatic (hc : Dense chromaticZeros) : Dense tutteZeros := by
  apply Dense.of_closure
  apply generic_dense.mono
  rintro ⟨x, y⟩ ⟨hy, hq0, hq1⟩
  let q := (x - 1) * (y - 1)
  have hy1 : y - 1 ≠ 0 := by
    intro h
    exact hy (by simp [sub_eq_zero.mp h])
  have hm : (q, y) ∈ closure partitionZeros :=
    (lt_or_gt_of_ne hy).elim (interior_mem_closure hc hq0) (exterior_mem_closure hq0 hq1)
  have hcont : ContinuousAt chart (q, y) := by
    unfold chart
    fun_prop (disch := exact hy1)
  have hi := mem_closure_image hcont hm
  have he : chart (q, y) = (x, y) := by
    simp [chart, q, hy1]
  rw [he] at hi
  exact closure_mono chart_maps.image_subset hi

end OMA.Mo103491

theorem OMA.solution : type_of% @OMA.S_mo_103491.main := by
  exact OMA.Mo103491.density_of_chromatic OMA.Mo103491.chromatic_dense
