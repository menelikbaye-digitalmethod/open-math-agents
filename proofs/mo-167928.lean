import OMAStatements.S_mo_167928

-- Problem: Are the roots of chromatic polynomials plus a fixed constant dense in $\mathbb{C}$?
-- Upstream: formal-conjectures statements/mo-167928.lean:0 (declaration OMA.S_mo_167928.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Complex Filter Set Metric Asymptotics Polynomial SimpleGraph
open scoped BigOperators Topology

namespace OMA.MO167928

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
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), OMA.S_mo_167928.IsChromaticPoly H p := by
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

end OMA.MO167928

open OMA.MO167928

theorem OMA.solution : type_of% @OMA.S_mo_167928.main := by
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
