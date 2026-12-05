import Mathlib

/-!
# Point stabilizers of the Floyd boundary of a group

Source: https://mathoverflow.net/questions/470265

Let `G` be a finitely generated group with finite symmetric generating set `S`, and let
`f : ℕ → ℝ` be a Floyd scaling function. The Floyd metric `d_f` on `G` is the path metric on the
Cayley graph `(G, S)` where an edge between `x` and `x * s` has length
`f (min (wordLen S x) (wordLen S (x * s)))`. The Floyd boundary `∂_f(G)` is the complement
of `G` in the Cauchy completion of `(G, d_f)`, equipped with the continuous extension of the
left multiplication action of `G`.

The question asks whether all point stabilizers under `G ↷ ∂_f(G)` are amenable.
-/

namespace OMA.S_mo_470265

/-- A Floyd function `f : ℕ → ℝ` is positive, summable, nonincreasing, and satisfies
`r * f n ≤ f (n + 1)` for some `r > 0`. -/
def IsFloydFunction (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 < f n) ∧
  Summable f ∧
  ∃ r : ℝ, 0 < r ∧ ∀ n, r * f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n

/-- Word length of `g : G` with respect to a generating set `S : Finset G`. -/
noncomputable def wordLen {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}

/-- Floyd length of a path in the Cayley graph starting at `x` with step list `l`. -/
noncomputable def floydPathLen {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ) :
    G → List G → ℝ
  | _, [] => 0
  | x, s :: l => f (min (wordLen S x) (wordLen S (x * s))) + floydPathLen S f (x * s) l

/-- Floyd distance between `x` and `y` in `G` with respect to `S` and `f`. -/
noncomputable def floydDist {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ) (x y : G) : ℝ :=
  sInf {r : ℝ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = r}

/-- Wrapper type equipping `G` with the Floyd metric `d_f`. -/
structure FloydPoint {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤)
    (hf : IsFloydFunction f) where
  toG : G

noncomputable instance {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤)
    (hf : IsFloydFunction f) : MetricSpace (FloydPoint S f hS_sym hS_gen hf) :=
  have hexists : ∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := fun g => by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS_gen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨l₁, hl₁, rfl⟩ := hx
      obtain ⟨l₂, hl₂, rfl⟩ := hy
      exact ⟨l₁ ++ l₂, fun s hs => (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s), List.prod_append⟩
    | inv _ _ hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact ⟨(l.map (·⁻¹)).reverse, fun s hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
        exact hS_sym t (hl t ht),
        by simp [List.prod_inv_reverse]⟩
  have hanti : Antitone f := antitone_nat_of_succ_le fun n => (hf.2.2.choose_spec.2 n).2
  have hplen_nonneg : ∀ (x : G) (l : List G), 0 ≤ floydPathLen S f x l := by
    intro x l
    induction l generalizing x with
    | nil => simp [floydPathLen]
    | cons s l ih => exact add_nonneg (le_of_lt (hf.1 _)) (ih (x * s))
  have hplen_append : ∀ (x : G) (l₁ l₂ : List G),
      floydPathLen S f x (l₁ ++ l₂) =
        floydPathLen S f x l₁ + floydPathLen S f (x * l₁.prod) l₂ := by
    intro x l₁ l₂
    induction l₁ generalizing x with
    | nil => simp [floydPathLen]
    | cons s l₁ ih =>
      simp only [List.cons_append, floydPathLen, List.prod_cons]
      rw [ih (x * s), add_assoc, mul_assoc]
  have hplen_rev : ∀ (x : G) (l : List G),
      floydPathLen S f (x * l.prod) ((l.map (·⁻¹)).reverse) = floydPathLen S f x l := by
    intro x l
    induction l generalizing x with
    | nil => simp [floydPathLen]
    | cons s l ih =>
      simp only [List.map_cons, List.reverse_cons, List.prod_cons, floydPathLen]
      rw [hplen_append]
      have hprod : (x * (s * l.prod)) * (l.map (·⁻¹)).reverse.prod = x * s := by
        rw [← List.prod_inv_reverse]
        group
      rw [hprod]
      have hih := ih (x * s)
      rw [mul_assoc] at hih
      rw [hih]
      simp only [floydPathLen, zero_add, mul_inv_cancel_right, min_comm, add_comm]
  have hbdd : ∀ x y : G,
      BddBelow {r : ℝ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = r} :=
    fun x y => ⟨0, fun _ ⟨l, _, _, hr⟩ => hr ▸ hplen_nonneg x l⟩
  have hnonempty : ∀ x y : G,
      {r : ℝ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = r}.Nonempty :=
    fun x y => by
      obtain ⟨l, hl, hprod⟩ := hexists (x⁻¹ * y)
      exact ⟨floydPathLen S f x l, l, hl, by rw [hprod, mul_inv_cancel_left], rfl⟩
  have hnonneg : ∀ x y : G, 0 ≤ floydDist S f x y := fun x y =>
    Real.sInf_nonneg fun _ ⟨l, _, _, hr⟩ => hr ▸ hplen_nonneg x l
  { dist := fun x y => floydDist S f x.toG y.toG
    dist_self := fun x => by
      apply le_antisymm _ (hnonneg x.toG x.toG)
      apply csInf_le (hbdd x.toG x.toG)
      exact ⟨[], by simp, by simp, rfl⟩
    dist_comm := fun x y => by
      have hle : ∀ u v : G, floydDist S f u v ≤ floydDist S f v u := fun u v => by
        apply le_csInf (hnonempty v u)
        rintro r ⟨l, hl, hv, rfl⟩
        apply csInf_le (hbdd u v)
        refine ⟨(l.map (·⁻¹)).reverse, fun s hs => ?_, ?_, ?_⟩
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
          exact hS_sym t (hl t ht)
        · rw [← List.prod_inv_reverse, ← hv]
          group
        · rw [← hv]
          exact hplen_rev v l
      exact le_antisymm (hle x.toG y.toG) (hle y.toG x.toG)
    dist_triangle := fun x y z => by
      have hle : ∀ r₁ ∈ {r : ℝ | ∃ l : List G,
            (∀ s ∈ l, s ∈ S) ∧ x.toG * l.prod = y.toG ∧ floydPathLen S f x.toG l = r},
          ∀ r₂ ∈ {r : ℝ | ∃ l : List G,
            (∀ s ∈ l, s ∈ S) ∧ y.toG * l.prod = z.toG ∧ floydPathLen S f y.toG l = r},
          floydDist S f x.toG z.toG ≤ r₁ + r₂ := by
        rintro r₁ ⟨l₁, hl₁, hp₁, rfl⟩ r₂ ⟨l₂, hl₂, hp₂, rfl⟩
        apply csInf_le (hbdd x.toG z.toG)
        refine ⟨l₁ ++ l₂, fun s hs => (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s), ?_, ?_⟩
        · rw [List.prod_append, ← mul_assoc, hp₁, hp₂]
        · rw [hplen_append, hp₁]
      have h1 : ∀ r₁ ∈ {r : ℝ | ∃ l : List G,
            (∀ s ∈ l, s ∈ S) ∧ x.toG * l.prod = y.toG ∧ floydPathLen S f x.toG l = r},
          floydDist S f x.toG z.toG - r₁ ≤ floydDist S f y.toG z.toG := by
        intro r₁ hr₁
        apply le_csInf (hnonempty y.toG z.toG)
        intro r₂ hr₂
        linarith [hle r₁ hr₁ r₂ hr₂]
      have h2 : floydDist S f x.toG z.toG - floydDist S f y.toG z.toG ≤
          floydDist S f x.toG y.toG := by
        apply le_csInf (hnonempty x.toG y.toG)
        intro r₁ hr₁
        linarith [h1 r₁ hr₁]
      linarith
    eq_of_dist_eq_zero := fun {x y} h => by
      cases x with | mk gx =>
      cases y with | mk gy =>
      congr 1
      by_contra hne
      have hpos : f (wordLen S gx) ≤ floydDist S f gx gy := by
        apply le_csInf (hnonempty gx gy)
        rintro r ⟨l, _, hprod, rfl⟩
        cases l with
        | nil =>
          simp only [List.prod_nil, mul_one] at hprod
          exact False.elim (hne hprod)
        | cons s l' =>
          simp only [floydPathLen]
          have h1 : f (wordLen S gx) ≤ f (min (wordLen S gx) (wordLen S (gx * s))) :=
            hanti (min_le_left _ _)
          have h2 : 0 ≤ floydPathLen S f (gx * s) l' := hplen_nonneg _ _
          linarith
      change floydDist S f gx gy = 0 at h
      linarith [hf.1 (wordLen S gx)]
    edist_dist := fun _ _ => rfl }

/-- The Floyd completion of `(G, S, f)`. -/
abbrev FloydCompletion {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤)
    (hf : IsFloydFunction f) :=
  UniformSpace.Completion (FloydPoint S f hS_sym hS_gen hf)

/-- The Floyd boundary `∂_f(G)` is the complement of `G` in its Floyd completion. -/
def FloydBoundary {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤)
    (hf : IsFloydFunction f) : Type _ :=
  {ξ : FloydCompletion S f hS_sym hS_gen hf //
    ξ ∉ Set.range (UniformSpace.Completion.coe' :
      FloydPoint S f hS_sym hS_gen hf → FloydCompletion S f hS_sym hS_gen hf)}

noncomputable instance {G : Type*} [Group G] (S : Finset G) (f : ℕ → ℝ)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤)
    (hf : IsFloydFunction f) :
    MulAction G (FloydBoundary S f hS_sym hS_gen hf) :=
  have hexists : ∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := fun g => by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS_gen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨l₁, hl₁, rfl⟩ := hx
      obtain ⟨l₂, hl₂, rfl⟩ := hy
      exact ⟨l₁ ++ l₂, fun s hs => (List.mem_append.mp hs).elim (hl₁ s) (hl₂ s), List.prod_append⟩
    | inv _ _ hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact ⟨(l.map (·⁻¹)).reverse, fun s hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
        exact hS_sym t (hl t ht),
        by simp [List.prod_inv_reverse]⟩
  have hwlen_mul : ∀ x y : G, wordLen S (x * y) ≤ wordLen S x + wordLen S y := fun x y => by
    have hne : ∀ g : G,
        {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}.Nonempty :=
      fun g => let ⟨l, hl, hp⟩ := hexists g; ⟨l.length, l, hl, rfl, hp⟩
    obtain ⟨lx, hlx, hlenx, hpx⟩ := Nat.sInf_mem (hne x)
    obtain ⟨ly, hly, hleny, hpy⟩ := Nat.sInf_mem (hne y)
    apply Nat.sInf_le
    refine ⟨lx ++ ly, fun s hs => (List.mem_append.mp hs).elim (hlx s) (hly s), ?_, ?_⟩
    · simp only [List.length_append, hlenx, hleny]; rfl
    · simp [hpx, hpy]
  have hwlen_inv : ∀ x : G, wordLen S x⁻¹ = wordLen S x := fun x => by
    have hle : ∀ g : G, wordLen S g⁻¹ ≤ wordLen S g := fun g => by
      have hne : {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}.Nonempty :=
        let ⟨l, hl, hp⟩ := hexists g; ⟨l.length, l, hl, rfl, hp⟩
      obtain ⟨l, hl, hlen, hp⟩ := Nat.sInf_mem hne
      apply Nat.sInf_le
      refine ⟨(l.map (·⁻¹)).reverse, fun s hs => ?_, ?_, ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
        exact hS_sym t (hl t ht)
      · simp only [List.length_reverse, List.length_map, hlen]; rfl
      · rw [← List.prod_inv_reverse, hp]
    exact le_antisymm (hle x) (by simpa using hle x⁻¹)
  have hanti : Antitone f := antitone_nat_of_succ_le fun n => (hf.2.2.choose_spec.2 n).2
  have hpow : ∃ r : ℝ, 0 < r ∧ ∀ k n : ℕ, r ^ k * f n ≤ f (n + k) := by
    obtain ⟨r, hr, hstep⟩ := hf.2.2
    refine ⟨r, hr, fun k => ?_⟩
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      calc r ^ (k + 1) * f n = r * (r ^ k * f n) := by ring
        _ ≤ r * f (n + k) := mul_le_mul_of_nonneg_left (ih n) (le_of_lt hr)
        _ ≤ f (n + k + 1) := (hstep (n + k)).1
        _ = f (n + (k + 1)) := by ring_nf
  have huc : ∀ g : G, UniformContinuous (fun p : FloydPoint S f hS_sym hS_gen hf =>
      (⟨g * p.toG⟩ : FloydPoint S f hS_sym hS_gen hf)) := fun g => by
    obtain ⟨r, hr, hpow_le⟩ := hpow
    let C : ℝ := (r ^ wordLen S g)⁻¹
    have hC : 0 < C := inv_pos.mpr (pow_pos hr _)
    have hplen_nonneg : ∀ (x : G) (l : List G), 0 ≤ floydPathLen S f x l := fun x l => by
      induction l generalizing x with
      | nil => simp [floydPathLen]
      | cons s l ih => exact add_nonneg (le_of_lt (hf.1 _)) (ih (x * s))
    have hbdd : ∀ x y : G, BddBelow
        {r : ℝ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = r} :=
      fun x y => ⟨0, fun _ ⟨l, _, _, hr'⟩ => hr' ▸ hplen_nonneg x l⟩
    have hnonempty : ∀ x y : G,
        {r : ℝ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = r}.Nonempty :=
      fun x y => let ⟨l, hl, hp⟩ := hexists (x⁻¹ * y)
        ⟨floydPathLen S f x l, l, hl, by rw [hp, mul_inv_cancel_left], rfl⟩
    have h_lip : ∀ x y : G, floydDist S f (g * x) (g * y) ≤ C * floydDist S f x y := fun x y => by
      have hle : ∀ t ∈ {t : ℝ | ∃ l : List G,
          (∀ s ∈ l, s ∈ S) ∧ x * l.prod = y ∧ floydPathLen S f x l = t},
          floydDist S f (g * x) (g * y) ≤ C * t := by
        rintro t ⟨l, hl, hp, rfl⟩
        apply le_trans (csInf_le (hbdd (g * x) (g * y)) ⟨l, hl, by rw [mul_assoc, hp], rfl⟩)
        have hmin : ∀ u s, f (min (wordLen S (g * u)) (wordLen S (g * u * s))) ≤
            C * f (min (wordLen S u) (wordLen S (u * s))) := by
          intro u s
          have hu : wordLen S u ≤ wordLen S g + wordLen S (g * u) := by
            have := hwlen_mul g⁻¹ (g * u)
            simpa [hwlen_inv] using this
          have hus : wordLen S (u * s) ≤ wordLen S g + wordLen S (g * u * s) := by
            have := hwlen_mul g⁻¹ (g * u * s)
            simpa [hwlen_inv, mul_assoc] using this
          have hm : min (wordLen S u) (wordLen S (u * s)) ≤
              min (wordLen S (g * u)) (wordLen S (g * u * s)) + wordLen S g := by omega
          have h1 := hpow_le (wordLen S g) (min (wordLen S (g * u)) (wordLen S (g * u * s)))
          have h2 := hanti hm
          have hp0 : 0 < r ^ wordLen S g := pow_pos hr _
          change f _ ≤ (r ^ wordLen S g)⁻¹ * f _
          rw [← div_eq_inv_mul, le_div_iff₀' hp0]
          exact h1.trans h2
        clear hp
        induction l generalizing x with
        | nil => simp [floydPathLen]
        | cons s l' ih =>
          simp only [floydPathLen, mul_add]
          have h1 := hmin x s
          have h2 := ih (x * s) (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          simp only [mul_assoc] at h1 ⊢
          linarith
      rw [← div_le_iff₀' hC]
      apply le_csInf (hnonempty x y)
      intro t ht
      rw [div_le_iff₀' hC]
      exact hle t ht
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun {x y} hxy => ?_⟩
    calc dist (⟨g * x.toG⟩ : FloydPoint S f hS_sym hS_gen hf) ⟨g * y.toG⟩
        ≤ C * dist x y := h_lip x.toG y.toG
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hxy hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  { smul := fun g ξ => ⟨UniformSpace.Completion.map (fun p => ⟨g * p.toG⟩) ξ.1, by
      rintro ⟨y, hy⟩
      apply ξ.2
      refine ⟨⟨g⁻¹ * y.toG⟩, ?_⟩
      have hcomp := UniformSpace.Completion.map_comp (huc g⁻¹) (huc g)
      have hid : (fun p : FloydPoint S f hS_sym hS_gen hf =>
          (⟨g⁻¹ * (⟨g * p.toG⟩ : FloydPoint S f hS_sym hS_gen hf).toG⟩ :
            FloydPoint S f hS_sym hS_gen hf)) = id := by
        ext p; simp
      have hleft : UniformSpace.Completion.map (fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g⁻¹ * p.toG⟩)
          (UniformSpace.Completion.map (fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g * p.toG⟩) ξ.1) = ξ.1 := by
        rw [← Function.comp_apply (f := UniformSpace.Completion.map _), hcomp]
        have hid' : ((fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g⁻¹ * p.toG⟩) ∘
            (fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g * p.toG⟩)) = id := hid
        rw [hid', UniformSpace.Completion.map_id, id_eq]
      rw [← hy, UniformSpace.Completion.map_coe (huc g⁻¹)] at hleft
      exact hleft⟩
    one_smul := fun ξ => by
      apply Subtype.ext
      have hid : (fun p : FloydPoint S f hS_sym hS_gen hf =>
          (⟨1 * p.toG⟩ : FloydPoint S f hS_sym hS_gen hf)) = id := by
        ext p; simp
      change UniformSpace.Completion.map _ ξ.1 = ξ.1
      rw [hid, UniformSpace.Completion.map_id, id_eq]
    mul_smul := fun g₁ g₂ ξ => by
      apply Subtype.ext
      have hcomp := UniformSpace.Completion.map_comp (huc g₁) (huc g₂)
      have heq : (fun p : FloydPoint S f hS_sym hS_gen hf =>
            (⟨(g₁ * g₂) * p.toG⟩ : FloydPoint S f hS_sym hS_gen hf)) =
          (fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g₁ * p.toG⟩) ∘
            (fun p : FloydPoint S f hS_sym hS_gen hf => ⟨g₂ * p.toG⟩) := by
        ext p; simp [mul_assoc]
      change UniformSpace.Completion.map _ ξ.1 =
        UniformSpace.Completion.map _ (UniformSpace.Completion.map _ ξ.1)
      rw [heq, ← hcomp]
      rfl }

/-- A discrete group `H` is amenable if it admits a finitely additive left-invariant
probability measure on all subsets. -/
def IsAmenable (H : Type*) [Group H] : Prop :=
  ∃ μ : Set H → ℝ,
    (∀ A, 0 ≤ μ A) ∧
    μ Set.univ = 1 ∧
    (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    (∀ (h : H) (A : Set H), μ ((fun x => h * x) '' A) = μ A)

/-- Are all point stabilizers under the action of a finitely generated group `G`
on its Floyd boundary `∂_f(G)` amenable? -/
theorem main :
    ∀ (G : Type) [Group G] (S : Finset G) (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S)
      (hS_gen : Subgroup.closure (S : Set G) = ⊤) (f : ℕ → ℝ) (hf : IsFloydFunction f)
      (ξ : FloydBoundary S f hS_sym hS_gen hf),
      IsAmenable (MulAction.stabilizer G ξ) := by
  sorry

end OMA.S_mo_470265
