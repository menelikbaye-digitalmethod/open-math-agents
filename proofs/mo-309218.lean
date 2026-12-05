import OMAStatements.S_mo_309218

open OMA.S_mo_309218 Filter Topology

namespace OMA.P_mo_309218

/-! Integer vectors as points of the plane. -/

noncomputable def toE (p : ℤ × ℤ) : Plane := !₂[(p.1 : ℝ), (p.2 : ℝ)]

theorem toE_apply0 (p : ℤ × ℤ) : toE p 0 = (p.1 : ℝ) := by simp [toE]

theorem toE_apply1 (p : ℤ × ℤ) : toE p 1 = (p.2 : ℝ) := by simp [toE]

theorem toE_injective : Function.Injective toE := by
  intro p q h
  have h0 : toE p 0 = toE q 0 := by rw [h]
  have h1 : toE p 1 = toE q 1 := by rw [h]
  rw [toE_apply0, toE_apply0, Int.cast_inj] at h0
  rw [toE_apply1, toE_apply1, Int.cast_inj] at h1
  exact Prod.ext h0 h1

theorem toE_zero : toE 0 = 0 := by
  ext i
  fin_cases i <;> simp [toE]

theorem toE_eq_zero_iff (p : ℤ × ℤ) : toE p = 0 ↔ p = 0 := by
  rw [← toE_zero]
  exact toE_injective.eq_iff

theorem toE_smul (k : ℤ) (p : ℤ × ℤ) : toE (k • p) = (k : ℝ) • toE p := by
  ext i
  fin_cases i <;> simp [toE]

theorem intVec_eq_range : IntVec = Set.range toE := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hv 0
    obtain ⟨b, hb⟩ := hv 1
    refine ⟨(a, b), ?_⟩
    ext i
    fin_cases i
    · simpa [toE] using ha.symm
    · simpa [toE] using hb.symm
  · rintro ⟨p, rfl⟩ i
    fin_cases i
    · exact ⟨p.1, by simp [toE]⟩
    · exact ⟨p.2, by simp [toE]⟩

/-! Gauges: norm-like functions on the integer lattice. -/

structure Gauge where
  f : ℤ × ℤ → ℝ
  smul : ∀ (k : ℤ) (w : ℤ × ℤ), f (k • w) = |(k : ℝ)| * f w
  abs1 : ∀ w : ℤ × ℤ, |(w.1 : ℝ)| ≤ f w
  abs2 : ∀ w : ℤ × ℤ, |(w.2 : ℝ)| ≤ f w

theorem Gauge.nonneg (G : Gauge) (w : ℤ × ℤ) : 0 ≤ G.f w :=
  (abs_nonneg _).trans (G.abs1 w)

theorem Gauge.neg (G : Gauge) (w : ℤ × ℤ) : G.f (-w) = G.f w := by
  have h := G.smul (-1) w
  rw [neg_smul, one_smul] at h
  simpa using h

theorem Gauge.smul_nat (G : Gauge) (g : ℕ) (w : ℤ × ℤ) : G.f ((g : ℤ) • w) = (g : ℝ) * G.f w := by
  rw [G.smul]
  simp

theorem Gauge.one_le (G : Gauge) (w : ℤ × ℤ) (hw : w ≠ 0) : 1 ≤ G.f w := by
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := by
      intro h2
      exact hw (Prod.ext h1 h2)
    have : (1 : ℝ) ≤ |(w.2 : ℝ)| := by
      have := Int.one_le_abs h2
      exact_mod_cast this
    exact this.trans (G.abs2 w)
  · have : (1 : ℝ) ≤ |(w.1 : ℝ)| := by
      have := Int.one_le_abs h1
      exact_mod_cast this
    exact this.trans (G.abs1 w)

def Nz (G : Gauge) (t : ℝ) : Set (ℤ × ℤ) := {w | w ≠ 0 ∧ G.f w ≤ t}

def Pr (G : Gauge) (t : ℝ) : Set (ℤ × ℤ) := {w | Int.gcd w.1 w.2 = 1 ∧ G.f w ≤ t}

theorem abs_le_iff_floor (z : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    |(z : ℝ)| ≤ t ↔ z.natAbs ≤ ⌊t⌋₊ := by
  have e : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  constructor
  · intro h
    exact Nat.le_floor h
  · intro h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le ht)

theorem finite_le (G : Gauge) (t : ℝ) : {w : ℤ × ℤ | G.f w ≤ t}.Finite := by
  have hfin : ((Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) ×ˢ Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite := Finset.finite_toSet _
  by_cases ht : 0 ≤ t
  · refine hfin.subset ?_
    intro w hw
    have a1 := (abs_le_iff_floor w.1 t ht).mp ((G.abs1 w).trans hw)
    have a2 := (abs_le_iff_floor w.2 t ht).mp ((G.abs2 w).trans hw)
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  · refine Set.Finite.subset (Set.finite_empty) ?_
    intro w hw
    exfalso
    have := (G.nonneg w).trans hw
    exact ht this

theorem Nz_finite (G : Gauge) (t : ℝ) : (Nz G t).Finite :=
  (finite_le G t).subset (fun w hw => hw.2)

theorem Pr_finite (G : Gauge) (t : ℝ) : (Pr G t).Finite :=
  (finite_le G t).subset (fun w hw => hw.2)

theorem Nz_eq_empty (G : Gauge) {s : ℝ} (hs : s < 1) : Nz G s = ∅ := by
  ext w
  simp only [Nz, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hw h
  exact absurd (G.one_le w hw) (not_le.mpr (lt_of_le_of_lt h hs))

theorem nz_card_le (G : Gauge) {s : ℝ} (hs : 1 ≤ s) : ((Nz G s).ncard : ℝ) ≤ 9 * s ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  have hm : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have hsub : Nz G s ⊆ ((Finset.Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ) ×ˢ
      Finset.Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro w hw
    have a1 := (abs_le_iff_floor w.1 s hs0).mp ((G.abs1 w).trans hw.2)
    have a2 := (abs_le_iff_floor w.2 s hs0).mp ((G.abs2 w).trans hw.2)
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  have hcard : (Nz G s).ncard ≤ (2 * ⌊s⌋₊ + 1) ^ 2 := by
    calc (Nz G s).ncard
        ≤ ((Finset.Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ) ×ˢ Finset.Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ) :
            Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (2 * ⌊s⌋₊ + 1) ^ 2 := by
          rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc]
          have : ((⌊s⌋₊ : ℤ) + 1 - -(⌊s⌋₊ : ℤ)).toNat = 2 * ⌊s⌋₊ + 1 := by omega
          rw [this]
          ring
  have h2 : ((Nz G s).ncard : ℝ) ≤ ((2 * ⌊s⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hcard
  calc ((Nz G s).ncard : ℝ) ≤ ((2 * ⌊s⌋₊ + 1 : ℕ) : ℝ) ^ 2 := h2
    _ ≤ (3 * s) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        linarith
    _ = 9 * s ^ 2 := by ring

/-! Lines spanned by integer vectors and primitive vectors. -/

noncomputable def line (p : ℤ × ℤ) : Submodule ℝ Plane := Submodule.span ℝ {toE p}

theorem exists_prim (p : ℤ × ℤ) (hp : p ≠ 0) :
    ∃ (g : ℕ) (q : ℤ × ℤ), 0 < g ∧ Int.gcd q.1 q.2 = 1 ∧ p = (g : ℤ) • q := by
  have hg : 0 < Int.gcd p.1 p.2 := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
    intro h
    exact hp (Prod.ext h.1 h.2)
  refine ⟨Int.gcd p.1 p.2, (p.1 / (Int.gcd p.1 p.2 : ℤ), p.2 / (Int.gcd p.1 p.2 : ℤ)), hg, ?_, ?_⟩
  · exact Int.gcd_div_gcd_div_gcd hg
  · refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
    · simp only [Prod.smul_snd, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm

theorem line_smul (g : ℕ) (hg : 0 < g) (q : ℤ × ℤ) : line ((g : ℤ) • q) = line q := by
  unfold line
  rw [toE_smul]
  have hu : IsUnit (((g : ℤ) : ℝ)) := by
    apply isUnit_iff_ne_zero.mpr
    exact_mod_cast hg.ne'
  exact Submodule.span_singleton_smul_eq hu _

theorem line_neg (p : ℤ × ℤ) : line (-p) = line p := by
  have h : -p = ((-1 : ℤ)) • p := by simp
  rw [h]
  unfold line
  rw [toE_smul]
  exact Submodule.span_singleton_smul_eq (by simp) _

theorem prim_line_eq (p q : ℤ × ℤ) (hp : Int.gcd p.1 p.2 = 1) (hq : Int.gcd q.1 q.2 = 1)
    (h : Submodule.span ℝ {toE p} = Submodule.span ℝ {toE q}) : q = p ∨ q = -p := by
  have hmem : toE q ∈ Submodule.span ℝ {toE p} := by
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨C, hC⟩ := Submodule.mem_span_singleton.mp hmem
  have e0 : C * (p.1 : ℝ) = q.1 := by
    have := congrArg (fun v : Plane => v 0) hC
    simpa [toE_apply0] using this
  have e1 : C * (p.2 : ℝ) = q.2 := by
    have := congrArg (fun v : Plane => v 1) hC
    simpa [toE_apply1] using this
  have cross : q.1 * p.2 = q.2 * p.1 := by
    have : ((q.1 * p.2 : ℤ) : ℝ) = ((q.2 * p.1 : ℤ) : ℝ) := by
      push_cast
      rw [← e0, ← e1]
      ring
    exact_mod_cast this
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hp
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = x * q.1 + y * q.2 := ⟨_, rfl⟩
  have eq1 : q.1 = t * p.1 := by
    rw [ht]
    linear_combination (-q.1) * hxy + y * cross
  have eq2 : q.2 = t * p.2 := by
    rw [ht]
    linear_combination (-q.2) * hxy + (-x) * cross
  have hg : Int.gcd q.1 q.2 = t.natAbs := by
    rw [eq1, eq2, Int.gcd_mul_left, hp, mul_one]
  have h1 : t.natAbs = 1 := by rw [← hg, hq]
  rcases Int.natAbs_eq_iff.mp h1 with h2 | h2
  · left
    refine Prod.ext ?_ ?_
    · rw [eq1, h2]
      simp
    · rw [eq2, h2]
      simp
  · right
    refine Prod.ext ?_ ?_
    · rw [eq1, h2]
      simp
    · rw [eq2, h2]
      simp

def Ppos (G : Gauge) (t : ℝ) : Set (ℤ × ℤ) :=
  {w | w ∈ Pr G t ∧ (0 < w.1 ∨ (w.1 = 0 ∧ 0 < w.2))}

theorem two_mul_card_lines (G : Gauge) (t : ℝ) :
    2 * (line '' Nz G t).ncard = (Pr G t).ncard := by
  have hPfin : (Pr G t).Finite := Pr_finite G t
  have hPpfin : (Ppos G t).Finite := hPfin.subset (fun w hw => hw.1)
  have hneg : ∀ w, w ∈ Pr G t → -w ∈ Pr G t := by
    intro w hw
    refine ⟨?_, ?_⟩
    · have := hw.1
      simpa [Int.gcd_neg] using this
    · rw [G.neg]
      exact hw.2
  have hne : ∀ w ∈ Pr G t, w ≠ 0 := by
    intro w hw h0
    have := hw.1
    rw [h0] at this
    simp at this
  have himg : line '' Nz G t = line '' Ppos G t := by
    ext L
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨g, q, hg, hq, hpq⟩ := exists_prim p hp.1
      have hfq : G.f q ≤ t := by
        have h1 : G.f p = g * G.f q := by
          rw [hpq]
          exact G.smul_nat g q
        have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
        have h2 : G.f q ≤ G.f p := by
          rw [h1]
          nlinarith [G.nonneg q]
        exact h2.trans hp.2
      have hqmem : q ∈ Pr G t := ⟨hq, hfq⟩
      have hline : line p = line q := by
        rw [hpq]
        exact line_smul g hg q
      by_cases hs : (0 < q.1 ∨ (q.1 = 0 ∧ 0 < q.2))
      · exact ⟨q, ⟨hqmem, hs⟩, hline.symm⟩
      · refine ⟨-q, ⟨hneg q hqmem, ?_⟩, ?_⟩
        · have hq0 : q ≠ 0 := hne q hqmem
          have : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            exact hq0 (Prod.ext hcon.1 hcon.2)
          simp only [Prod.fst_neg, Prod.snd_neg]
          omega
        · rw [line_neg]
          exact hline.symm
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hne p hp.1, hp.1.2⟩, rfl⟩
  have hinj : Set.InjOn line (Ppos G t) := by
    intro p hp q hq h
    have h' : Submodule.span ℝ {toE p} = Submodule.span ℝ {toE q} := h
    rcases prim_line_eq p q hp.1.1 hq.1.1 h' with h1 | h1
    · exact h1.symm
    · exfalso
      have a := hp.2
      have b := hq.2
      rw [h1] at b
      simp only [Prod.fst_neg, Prod.snd_neg] at b
      omega
  have hunion : Pr G t = Ppos G t ∪ ((fun w => -w) '' Ppos G t) := by
    ext w
    constructor
    · intro hw
      by_cases hs : (0 < w.1 ∨ (w.1 = 0 ∧ 0 < w.2))
      · exact Or.inl ⟨hw, hs⟩
      · right
        refine ⟨-w, ⟨hneg w hw, ?_⟩, by simp⟩
        have hw0 : w ≠ 0 := hne w hw
        have : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hw0 (Prod.ext hcon.1 hcon.2)
        simp only [Prod.fst_neg, Prod.snd_neg]
        omega
    · rintro (hw | ⟨u, hu, rfl⟩)
      · exact hw.1
      · exact hneg u hu.1
  have hdisj : Disjoint (Ppos G t) ((fun w => -w) '' Ppos G t) := by
    rw [Set.disjoint_left]
    rintro w hw ⟨u, hu, rfl⟩
    have a := hw.2
    have b := hu.2
    simp only [Prod.fst_neg, Prod.snd_neg] at a
    omega
  have hcard : (Pr G t).ncard = 2 * (Ppos G t).ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hPpfin (hPpfin.image _),
      Set.ncard_image_of_injective _ neg_injective]
    ring
  rw [himg, Set.ncard_image_of_injOn hinj, hcard]

/-! Moebius inversion for the primitive count. -/

theorem sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

theorem exists_smul_of_dvd (d : ℕ) (w : ℤ × ℤ) (h : d ∣ Int.gcd w.1 w.2) :
    ∃ u : ℤ × ℤ, w = (d : ℤ) • u := by
  have hd : (d : ℤ) ∣ (Int.gcd w.1 w.2 : ℤ) := Int.natCast_dvd_natCast.mpr h
  have h1 : (d : ℤ) ∣ w.1 := hd.trans (Int.gcd_dvd_left ..)
  have h2 : (d : ℤ) ∣ w.2 := hd.trans (Int.gcd_dvd_right ..)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨(a, b), Prod.ext (by simpa using ha) (by simpa using hb)⟩

theorem le_of_dvd_gcd (G : Gauge) (e : ℕ) (w : ℤ × ℤ) (hw : w ≠ 0) (h : e ∣ Int.gcd w.1 w.2) :
    (e : ℝ) ≤ G.f w := by
  obtain ⟨u, hu⟩ := exists_smul_of_dvd e w h
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hw
    rw [hu]
    simp
  have h1 := G.one_le u hu0
  have h2 : G.f w = e * G.f u := by
    rw [hu]
    exact G.smul_nat e u
  rw [h2]
  have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith

theorem pr_card_eq (G : Gauge) (t : ℝ) :
    ((Pr G t).ncard : ℤ) =
      ∑ e ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius e : ℤ) * ((Nz G (t / e)).ncard : ℤ) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ w, w ∈ S ↔ w ≠ 0 ∧ G.f w ≤ t :=
    ⟨(Nz_finite G t).toFinset, fun w => by simp [Nz]⟩
  have h1 : (Pr G t).ncard = (S.filter (fun w => Int.gcd w.1 w.2 = 1)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, Set.mem_setOf_eq, hS, Pr]
    constructor
    · rintro ⟨hg, hf⟩
      refine ⟨⟨?_, hf⟩, hg⟩
      rintro rfl
      simp at hg
    · rintro ⟨⟨_, hf⟩, hg⟩
      exact ⟨hg, hf⟩
  have h2 : ((S.filter (fun w => Int.gcd w.1 w.2 = 1)).card : ℤ) =
      ∑ w ∈ S, ∑ e ∈ (Int.gcd w.1 w.2).divisors, (ArithmeticFunction.moebius e : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sum_moebius_divisors]
  have h3 : ∑ w ∈ S, ∑ e ∈ (Int.gcd w.1 w.2).divisors, (ArithmeticFunction.moebius e : ℤ)
      = ∑ e ∈ Finset.Icc 1 ⌊t⌋₊, ∑ w ∈ S.filter (fun w => e ∣ Int.gcd w.1 w.2),
          (ArithmeticFunction.moebius e : ℤ) := by
    apply Finset.sum_comm'
    intro w e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨hw, hdvd, hne⟩
      have hw' := (hS w).mp hw
      have hepos : 0 < e := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne)
      have hle : (e : ℝ) ≤ G.f w := le_of_dvd_gcd G e w hw'.1 hdvd
      have : e ≤ ⌊t⌋₊ := Nat.le_floor (hle.trans hw'.2)
      exact ⟨⟨hw, hdvd⟩, hepos, this⟩
    · rintro ⟨⟨hw, hdvd⟩, h1, h2⟩
      refine ⟨hw, hdvd, ?_⟩
      have hw' := (hS w).mp hw
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      exact hw'.1 (Prod.ext h0.1 h0.2)
  have h4 : ∀ e ∈ Finset.Icc 1 ⌊t⌋₊,
      (S.filter (fun w => e ∣ Int.gcd w.1 w.2)).card = (Nz G (t / e)).ncard := by
    intro e he
    have he1 : 0 < e := (Finset.mem_Icc.mp he).1
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have heZ : (e : ℤ) ≠ 0 := by exact_mod_cast he1.ne'
    have hset : ((S.filter (fun w => e ∣ Int.gcd w.1 w.2) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
        (fun u => (e : ℤ) • u) '' Nz G (t / e) := by
      ext w
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_image, hS]
      constructor
      · rintro ⟨⟨hw0, hwt⟩, hdvd⟩
        obtain ⟨u, hu⟩ := exists_smul_of_dvd e w hdvd
        refine ⟨u, ⟨?_, ?_⟩, hu.symm⟩
        · rintro rfl
          apply hw0
          rw [hu]
          simp
        · have h5 : G.f w = e * G.f u := by
            rw [hu]
            exact G.smul_nat e u
          rw [le_div_iff₀ heR]
          nlinarith
      · rintro ⟨u, ⟨hu0, hut⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact smul_ne_zero heZ hu0
        · rw [G.smul_nat]
          rw [le_div_iff₀ heR] at hut
          nlinarith
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [Int.gcd_mul_left]
          simp
    rw [← Set.ncard_coe_finset, hset,
      Set.ncard_image_of_injective _ (smul_right_injective _ heZ)]
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_const, h4 e he, nsmul_eq_mul, mul_comm]

/-! The Moebius series. -/

theorem moebius_tsum :
    ∑' e : ℕ, ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have h1 := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  have h2 : LSeries 1 (2 : ℂ) = riemannZeta 2 := LSeries_one_eq_riemannZeta (by norm_num)
  rw [h2, riemannZeta_two] at h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      6 / (Real.pi : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hpi)]
    linear_combination 6 * h1
  have h4 : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 =
      ((∑' e : ℕ, ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_two]
      push_cast
      ring
  have h5 : ((∑' e : ℕ, ((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2 : ℝ) : ℂ) =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [← h4, h3]
    push_cast
    ring
  exact_mod_cast h5

theorem moebius_abs_le (e : ℕ) : |((ArithmeticFunction.moebius e : ℤ) : ℝ)| ≤ 1 := by
  have := ArithmeticFunction.abs_moebius_le_one (n := e)
  exact_mod_cast this

/-! The asymptotics of primitive points from the asymptotics of all points. -/

noncomputable def Fterm (G : Gauge) (t : ℝ) (e : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius e : ℤ) : ℝ) * ((Nz G (t / e)).ncard : ℝ) / t ^ 2

theorem pr_asymp (G : Gauge) (κ : ℝ)
    (hN : Tendsto (fun t : ℝ => ((Nz G t).ncard : ℝ) / t ^ 2) atTop (𝓝 κ)) :
    Tendsto (fun t : ℝ => ((Pr G t).ncard : ℝ) / t ^ 2) atTop
      (𝓝 (κ * (6 / Real.pi ^ 2))) := by
  have hsum : Summable (fun e : ℕ => 9 / (e : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h' := h.mul_left 9
    refine h'.congr fun e => ?_
    ring
  have hab : ∀ e : ℕ, Tendsto (fun t => Fterm G t e) atTop
      (𝓝 (κ * (((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2))) := by
    intro e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa [Fterm] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    · have heR : (0 : ℝ) < e := by exact_mod_cast he
      have h1 : Tendsto (fun t : ℝ => t / e) atTop atTop := tendsto_id.atTop_div_const heR
      have h2 := (hN.comp h1).const_mul (((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2)
      have h3 : (((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2) * κ =
          κ * (((ArithmeticFunction.moebius e : ℤ) : ℝ) / (e : ℝ) ^ 2) := mul_comm _ _
      rw [h3] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp, Fterm]
      field_simp
  have hbound : ∀ᶠ t in atTop, ∀ e : ℕ, ‖Fterm G t e‖ ≤ 9 / (e : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht e
    have ht0 : 0 < t := by linarith
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [Fterm]
    · have heR : (0 : ℝ) < e := by exact_mod_cast he
      have hμ := moebius_abs_le e
      have hn : (0 : ℝ) ≤ ((Nz G (t / e)).ncard : ℝ) := Nat.cast_nonneg _
      by_cases hs : 1 ≤ t / e
      · have hb := nz_card_le G hs
        have h1 : |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ((Nz G (t / e)).ncard : ℝ)
            ≤ 9 * (t / e) ^ 2 := by
          calc |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ((Nz G (t / e)).ncard : ℝ)
              ≤ 1 * ((Nz G (t / e)).ncard : ℝ) := mul_le_mul_of_nonneg_right hμ hn
            _ ≤ 9 * (t / e) ^ 2 := by linarith
        unfold Fterm
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hn,
          abs_of_pos (pow_pos ht0 2), div_le_div_iff₀ (pow_pos ht0 2) (pow_pos heR 2)]
        calc |((ArithmeticFunction.moebius e : ℤ) : ℝ)| * ((Nz G (t / e)).ncard : ℝ) * (e : ℝ) ^ 2
            ≤ 9 * (t / e) ^ 2 * (e : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = 9 * t ^ 2 := by field_simp
      · have hz : Fterm G t e = 0 := by
          simp [Fterm, Nz_eq_empty G (not_le.mp hs)]
        rw [hz, norm_zero]
        positivity
  have htsum : ∀ᶠ t in atTop, ∑' e, Fterm G t e = ((Pr G t).ncard : ℝ) / t ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hz : ∀ e ∉ Finset.Icc 1 ⌊t⌋₊, Fterm G t e = 0 := by
      intro e he
      rcases Nat.eq_zero_or_pos e with rfl | hepos
      · simp [Fterm]
      · have hlt : ⌊t⌋₊ < e := by
          by_contra hcon
          exact he (Finset.mem_Icc.mpr ⟨hepos, not_lt.mp hcon⟩)
        have h1 : t < e := by
          calc t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
            _ ≤ e := by exact_mod_cast hlt
        have heR : (0 : ℝ) < e := by exact_mod_cast hepos
        have h2 : t / e < 1 := by
          rw [div_lt_one heR]
          exact h1
        simp [Fterm, Nz_eq_empty G h2]
    rw [tsum_eq_sum hz]
    have h := congrArg (fun z : ℤ => (z : ℝ)) (pr_card_eq G t)
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
    rw [h, Finset.sum_div]
    rfl
  have hlim := tendsto_tsum_of_dominated_convergence hsum hab hbound
  rw [tsum_mul_left, moebius_tsum] at hlim
  exact hlim.congr' htsum

/-! Counting lattice points in the disc and in the square. -/

noncomputable def Gdisc : Gauge where
  f w := ‖toE w‖
  smul k w := by
    show ‖toE (k • w)‖ = |(k : ℝ)| * ‖toE w‖
    rw [toE_smul, norm_smul, Real.norm_eq_abs]
  abs1 w := by
    show |(w.1 : ℝ)| ≤ ‖toE w‖
    have h := PiLp.norm_apply_le (toE w) 0
    rw [toE_apply0, Real.norm_eq_abs] at h
    exact h
  abs2 w := by
    show |(w.2 : ℝ)| ≤ ‖toE w‖
    have h := PiLp.norm_apply_le (toE w) 1
    rw [toE_apply1, Real.norm_eq_abs] at h
    exact h

noncomputable def Gsq : Gauge where
  f w := max |(w.1 : ℝ)| |(w.2 : ℝ)|
  smul k w := by
    show max |((k • w).1 : ℝ)| |((k • w).2 : ℝ)| = |(k : ℝ)| * max |(w.1 : ℝ)| |(w.2 : ℝ)|
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg (k : ℝ))]
  abs1 w := le_max_left _ _
  abs2 w := le_max_right _ _

theorem sq_card_eq (t : ℝ) (ht : 0 ≤ t) : (Nz Gsq t).ncard + 1 = (2 * ⌊t⌋₊ + 1) ^ 2 := by
  have hset : insert (0 : ℤ × ℤ) (Nz Gsq t) =
      ((Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) ×ˢ Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext w
    have h1 := abs_le_iff_floor w.1 t ht
    have h2 := abs_le_iff_floor w.2 t ht
    simp only [Set.mem_insert_iff, Nz, Set.mem_setOf_eq, Finset.coe_product, Finset.coe_Icc,
      Set.mem_prod, Set.mem_Icc, Gsq, max_le_iff]
    constructor
    · rintro (rfl | ⟨_, a, b⟩)
      · simp
      · have := h1.mp a
        have := h2.mp b
        omega
    · rintro ⟨⟨a1, a2⟩, b1, b2⟩
      by_cases hw : w = 0
      · exact Or.inl hw
      · right
        exact ⟨hw, h1.mpr (by omega), h2.mpr (by omega)⟩
  rw [← Set.ncard_insert_of_notMem (a := (0 : ℤ × ℤ)) (by simp [Nz]) (Nz_finite Gsq t), hset,
    Set.ncard_coe_finset, Finset.card_product, Int.card_Icc]
  have : ((⌊t⌋₊ : ℤ) + 1 - -(⌊t⌋₊ : ℤ)).toNat = 2 * ⌊t⌋₊ + 1 := by omega
  rw [this]
  ring

theorem sq_hN : Tendsto (fun t : ℝ => ((Nz Gsq t).ncard : ℝ) / t ^ 2) atTop (𝓝 4) := by
  have key : ∀ t : ℝ, 1 ≤ t → 4 - 4 / t ≤ ((Nz Gsq t).ncard : ℝ) / t ^ 2 ∧
      ((Nz Gsq t).ncard : ℝ) / t ^ 2 ≤ 4 + 4 / t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hc := sq_card_eq t ht0.le
    have hc' : ((Nz Gsq t).ncard : ℝ) = 4 * (⌊t⌋₊ : ℝ) ^ 2 + 4 * (⌊t⌋₊ : ℝ) := by
      have : (((Nz Gsq t).ncard + 1 : ℕ) : ℝ) = (((2 * ⌊t⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by
        rw [hc]
      push_cast at this
      linarith
    have hm1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have hm2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm0 : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg _
    have e1 : (4 - 4 / t) * t ^ 2 = 4 * t ^ 2 - 4 * t := by field_simp
    have e2 : (4 + 4 / t) * t ^ 2 = 4 * t ^ 2 + 4 * t := by field_simp
    constructor
    · rw [le_div_iff₀ (pow_pos ht0 2), e1, hc']
      nlinarith
    · rw [div_le_iff₀ (pow_pos ht0 2), e2, hc']
      nlinarith
  have hg : Tendsto (fun t : ℝ => 4 - 4 / t) atTop (𝓝 4) := by
    have h0 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub h0
  have hh : Tendsto (fun t : ℝ => 4 + 4 / t) atTop (𝓝 4) := by
    have h0 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (key t ht).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (key t ht).2

noncomputable def bPlane : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

theorem mem_lattice_iff (x : Plane) :
    x ∈ (Submodule.span ℤ (Set.range bPlane) : Set Plane) ↔ x ∈ IntVec := by
  rw [SetLike.mem_coe, bPlane.mem_span_iff_repr_mem ℤ x]
  constructor
  · intro h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨z, by simpa [bPlane] using hz.symm⟩
  · intro h i
    obtain ⟨z, hz⟩ := h i
    exact ⟨z, by simpa [bPlane] using hz.symm⟩

theorem covol_bPlane : ZLattice.covolume (Submodule.span ℤ (Set.range bPlane)) = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ MeasureTheory.volume
    (ZSpan.isAddFundamentalDomain bPlane MeasureTheory.volume)]
  rw [MeasureTheory.measureReal_def, MeasureTheory.measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped bPlane MeasureTheory.volume)]
  have h : MeasureTheory.volume (parallelepiped bPlane) = 1 := by
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).volume_parallelepiped
    simpa [bPlane] using this
  rw [h]
  simp

theorem disc_card_tendsto :
    Tendsto (fun c : ℝ => (Nat.card ({x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ c} ∩
      (Submodule.span ℤ (Set.range bPlane) : Set Plane) : Set Plane) : ℝ) / c) atTop
      (𝓝 Real.pi) := by
  have hset : {x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ 1} = Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, mem_closedBall_zero_iff]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  have h1 : ∀ x : Plane, ∀ ⦃r : ℝ⦄, 0 ≤ r → ‖r • x‖ ^ 2 = r ^ Module.finrank ℝ Plane * ‖x‖ ^ 2 := by
    intro x r hr
    rw [norm_smul, Real.norm_of_nonneg hr, mul_pow, finrank_euclideanSpace_fin]
  have h2 : Bornology.IsBounded {x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ 1} := by
    rw [hset]
    exact Metric.isBounded_closedBall
  have h3 : MeasurableSet {x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ 1} := by
    rw [hset]
    exact measurableSet_closedBall
  have h4 : MeasureTheory.volume (frontier {x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ 1})
      = 0 := by
    rw [hset, frontier_closedBall' (0 : Plane) 1]
    exact MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume 0 1
  have key := ZLattice.covolume.tendsto_card_le_div' (Submodule.span ℤ (Set.range bPlane))
    (X := (Set.univ : Set Plane)) (F := fun x : Plane => ‖x‖ ^ 2) (by simp) h1 h2 h3 h4
  have hvol : MeasureTheory.volume.real (Metric.closedBall (0 : Plane) 1) = Real.pi := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall_fin_two]
    simp [ENNReal.toReal_mul, Real.pi_pos.le]
  rw [hset, covol_bPlane, hvol, div_one] at key
  exact key

theorem card_A_eq (t : ℝ) (ht : 0 ≤ t) :
    Nat.card ({x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ t ^ 2} ∩
      (Submodule.span ℤ (Set.range bPlane) : Set Plane) : Set Plane) = (Nz Gdisc t).ncard + 1 := by
  have hA : ({x : Plane | x ∈ (Set.univ : Set Plane) ∧ ‖x‖ ^ 2 ≤ t ^ 2} ∩
      (Submodule.span ℤ (Set.range bPlane) : Set Plane) : Set Plane) =
      toE '' (insert 0 (Nz Gdisc t)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, true_and, mem_lattice_iff,
      intVec_eq_range, Set.mem_range, Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨hx, ⟨p, rfl⟩⟩
      refine ⟨p, ?_, rfl⟩
      by_cases hp : p = 0
      · exact Or.inl hp
      · right
        refine ⟨hp, ?_⟩
        show ‖toE p‖ ≤ t
        exact (sq_le_sq₀ (norm_nonneg _) ht).mp hx
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, ⟨p, rfl⟩⟩
      rcases hp with rfl | ⟨_, hp⟩
      · rw [toE_zero]
        simp
        positivity
      · exact (sq_le_sq₀ (norm_nonneg _) ht).mpr hp
  rw [Nat.card_coe_set_eq, hA, Set.ncard_image_of_injective _ toE_injective,
    Set.ncard_insert_of_notMem (by simp [Nz]) (Nz_finite Gdisc t)]

theorem disc_hN : Tendsto (fun t : ℝ => ((Nz Gdisc t).ncard : ℝ) / t ^ 2) atTop (𝓝 Real.pi) := by
  have h1 := disc_card_tendsto
  have h2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h3 := h1.comp h2
  have h4 : Tendsto (fun t : ℝ => 1 / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have h5 := h3.sub h4
  rw [sub_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp]
  rw [card_A_eq t ht.le]
  push_cast
  ring

/-! Assembly. -/

theorem V_diff (R : ℝ) : V R \ {0} = toE '' Nz Gdisc R := by
  ext v
  constructor
  · rintro ⟨⟨hv, hball⟩, hne⟩
    rw [intVec_eq_range] at hv
    obtain ⟨p, rfl⟩ := hv
    refine ⟨p, ⟨?_, ?_⟩, rfl⟩
    · intro h0
      apply hne
      rw [h0, toE_zero]
      rfl
    · exact mem_closedBall_zero_iff.mp hball
  · rintro ⟨p, ⟨hp0, hpR⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [intVec_eq_range]
      exact ⟨p, rfl⟩
    · exact mem_closedBall_zero_iff.mpr (show ‖toE p‖ ≤ R from hpR)
    · intro h
      exact hp0 ((toE_eq_zero_iff p).mp h)

theorem W_diff (R : ℝ) : W R \ {0} = toE '' Nz Gsq R := by
  have hiff : ∀ p : ℤ × ℤ, (∀ i, toE p i ∈ Set.Icc (-R) R) ↔ Gsq.f p ≤ R := by
    intro p
    rw [Fin.forall_fin_two, toE_apply0, toE_apply1, Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le]
    exact max_le_iff.symm
  ext v
  constructor
  · rintro ⟨⟨hv, hsq⟩, hne⟩
    rw [intVec_eq_range] at hv
    obtain ⟨p, rfl⟩ := hv
    refine ⟨p, ⟨?_, (hiff p).mp hsq⟩, rfl⟩
    intro h0
    apply hne
    rw [h0, toE_zero]
    rfl
  · rintro ⟨p, ⟨hp0, hpR⟩, rfl⟩
    refine ⟨⟨?_, (hiff p).mpr hpR⟩, ?_⟩
    · rw [intVec_eq_range]
      exact ⟨p, rfl⟩
    · intro h
      exact hp0 ((toE_eq_zero_iff p).mp h)

theorem numDirections_eq (A : Set Plane) (S : Set (ℤ × ℤ)) (h : A \ {0} = toE '' S) :
    numDirections A = (line '' S).ncard := by
  unfold numDirections
  rw [h, Set.image_image]
  rfl

/-! Exact count for the square. -/

theorem totient_moebius (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((m / d : ℕ) : ℤ) =
      (Nat.totient m : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp
    (fun n _ => by
      have := Nat.sum_totient n
      exact_mod_cast this) m hm
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * (b : ℤ))] at h
  exact h

def Mq (m : ℕ) : ℤ := (2 * (m : ℤ) + 1) ^ 2 - 1

theorem Mq_succ_sub (q : ℕ) : Mq (q + 1) - Mq q = 8 * ((q : ℤ) + 1) := by
  unfold Mq
  push_cast
  ring

theorem Mq_zero : Mq 0 = 0 := by
  simp [Mq]

theorem Qn_formula (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℤ) * Mq (n / d) =
      8 * ∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hext : ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℤ) * Mq (n / d) =
        ∑ d ∈ Finset.Icc 1 (n + 1), (ArithmeticFunction.moebius d : ℤ) * Mq (n / d) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h0 : n / (n + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0, Mq_zero]
      simp
    have hdiff : ∀ d ∈ Finset.Icc 1 (n + 1),
        (ArithmeticFunction.moebius d : ℤ) * Mq ((n + 1) / d) -
          (ArithmeticFunction.moebius d : ℤ) * Mq (n / d) =
        if d ∣ n + 1 then (ArithmeticFunction.moebius d : ℤ) * (8 * (((n + 1) / d : ℕ) : ℤ))
        else 0 := by
      intro d _
      rw [← mul_sub]
      by_cases h : d ∣ n + 1
      · have h1 : (n + 1) / d = n / d + 1 := by
          rw [Nat.succ_div, if_pos h]
        rw [if_pos h, h1, Mq_succ_sub]
        push_cast
        ring
      · have h1 : (n + 1) / d = n / d := by
          rw [Nat.succ_div, if_neg h]
          rfl
        rw [if_neg h, h1]
        simp
    have key : ∑ d ∈ Finset.Icc 1 (n + 1), (ArithmeticFunction.moebius d : ℤ) * Mq ((n + 1) / d) -
        ∑ d ∈ Finset.Icc 1 (n + 1), (ArithmeticFunction.moebius d : ℤ) * Mq (n / d) =
        8 * (Nat.totient (n + 1) : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, ← Finset.sum_filter]
      have hfilt : Finset.filter (fun d => d ∣ n + 1) (Finset.Icc 1 (n + 1)) =
          (n + 1).divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩
          exact ⟨h, by omega⟩
        · rintro ⟨h, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
      rw [hfilt, ← totient_moebius (n + 1) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    have hT : ∑ k ∈ Finset.Icc 1 (n + 1), (Nat.totient k : ℤ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℤ) + (Nat.totient (n + 1) : ℤ) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [hT]
    linarith [key, ih, hext]

theorem pr_sq_card (R : ℝ) (hR : 0 ≤ R) :
    ((Pr Gsq R).ncard : ℤ) = 8 * ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, (Nat.totient k : ℤ) := by
  rw [pr_card_eq Gsq R, ← Qn_formula ⌊R⌋₊]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := (Finset.mem_Icc.mp he).1
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hc := sq_card_eq (R / e) (by positivity)
  rw [Nat.floor_div_natCast] at hc
  have h2 : ((Nz Gsq (R / e)).ncard : ℤ) = Mq (⌊R⌋₊ / e) := by
    unfold Mq
    have h3 : (((Nz Gsq (R / e)).ncard + 1 : ℕ) : ℤ) = (((2 * (⌊R⌋₊ / e) + 1) ^ 2 : ℕ) : ℤ) := by
      rw [hc]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h3
    linarith
  rw [h2]

theorem W_exact (R : ℝ) (hR : 0 < R) :
    numDirections (W R) = 4 * ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, Nat.totient k := by
  have h0 : 2 * numDirections (W R) = (Pr Gsq R).ncard := by
    rw [numDirections_eq _ _ (W_diff R)]
    exact two_mul_card_lines Gsq R
  have h1 := pr_sq_card R hR.le
  have h2 : ((numDirections (W R) : ℕ) : ℤ) * 2 =
      8 * ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, (Nat.totient k : ℤ) := by
    rw [← h1, ← h0]
    push_cast
    ring
  have h3 : (numDirections (W R) : ℤ) = 4 * ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, (Nat.totient k : ℤ) := by
    linarith
  exact_mod_cast h3

theorem part_V :
    Tendsto (fun R : ℝ => (numDirections (V R) : ℝ) / R ^ 2) atTop (𝓝 (3 / Real.pi)) := by
  have h := pr_asymp Gdisc Real.pi disc_hN
  have h2 := h.const_mul (1 / 2 : ℝ)
  have e : ∀ R : ℝ, (numDirections (V R) : ℝ) / R ^ 2 =
      1 / 2 * (((Pr Gdisc R).ncard : ℝ) / R ^ 2) := by
    intro R
    have h0 : 2 * numDirections (V R) = (Pr Gdisc R).ncard := by
      rw [numDirections_eq _ _ (V_diff R)]
      exact two_mul_card_lines Gdisc R
    have h' : (2 : ℝ) * (numDirections (V R) : ℝ) = ((Pr Gdisc R).ncard : ℝ) := by
      exact_mod_cast h0
    rw [← h']
    ring
  have hc : (1 / 2 : ℝ) * (Real.pi * (6 / Real.pi ^ 2)) = 3 / Real.pi := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hc] at h2
  exact h2.congr (fun R => (e R).symm)

theorem part_W :
    Tendsto (fun R : ℝ => (numDirections (W R) : ℝ) / R ^ 2) atTop (𝓝 (12 / Real.pi ^ 2)) := by
  have h := pr_asymp Gsq 4 sq_hN
  have h2 := h.const_mul (1 / 2 : ℝ)
  have e : ∀ R : ℝ, (numDirections (W R) : ℝ) / R ^ 2 =
      1 / 2 * (((Pr Gsq R).ncard : ℝ) / R ^ 2) := by
    intro R
    have h0 : 2 * numDirections (W R) = (Pr Gsq R).ncard := by
      rw [numDirections_eq _ _ (W_diff R)]
      exact two_mul_card_lines Gsq R
    have h' : (2 : ℝ) * (numDirections (W R) : ℝ) = ((Pr Gsq R).ncard : ℝ) := by
      exact_mod_cast h0
    rw [← h']
    ring
  have hc : (1 / 2 : ℝ) * (4 * (6 / Real.pi ^ 2)) = 12 / Real.pi ^ 2 := by
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hc] at h2
  exact h2.congr (fun R => (e R).symm)

end OMA.P_mo_309218

theorem OMA.solution : type_of% @OMA.S_mo_309218.main := by
  exact ⟨fun R hR => OMA.P_mo_309218.W_exact R hR, OMA.P_mo_309218.part_V,
    OMA.P_mo_309218.part_W⟩
