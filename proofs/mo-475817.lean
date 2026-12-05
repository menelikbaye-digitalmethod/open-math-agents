import OMAStatements.S_mo_475817

namespace GlobeTrotters

open Real
open scoped BigOperators

/-- On the finite grid, each condition can exclude at most one point along
each line parallel to its own coordinate. -/
private lemma grid_escape {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (hN : Fintype.card ι < N)
    (bad : ι → (ι → Fin N) → Prop)
    (line : ∀ i x y, bad i x → bad i y → (∀ k, k ≠ i → x k = y k) → x = y) :
    ∃ x, ∀ i, ¬bad i x := by
  classical
  by_contra! h
  choose f hf using h
  let encode (p : (ι → Fin N) × Fin N) : ι × (ι → Fin N) :=
    (f p.1, Function.update p.1 (f p.1) p.2)
  have hinj : Function.Injective encode := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have hi : f x = f y := congrArg Prod.fst he
    have hu : Function.update x (f x) a = Function.update y (f x) b := by
      simpa only [encode, ← hi] using congrArg Prod.snd he
    have hxy : x = y := line (f x) x y (hf x) (hi.symm ▸ hf y) (by
      intro k hk
      simpa [Function.update_of_ne hk] using congrFun hu k)
    subst y
    have hab : a = b := by simpa using congrFun hu (f x)
    simp [hab]
  have bound := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at bound
  have hpos : 0 < N ^ Fintype.card ι := pow_pos (by omega) _
  nlinarith [Nat.mul_lt_mul_of_pos_right hN hpos]

private lemma small_angle_dist (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    dist (u : Angle) (v : Angle) = |u-v| := by
  rw [dist_eq_norm, ← Real.Angle.coe_sub]
  apply (AddCircle.norm_coe_eq_abs_iff (2 * π) (by positivity)).2
  rw [abs_of_pos (by positivity : 0 < 2 * π), abs_le]
  constructor <;> linarith [Real.pi_gt_three, hu.1, hu.2, hv.1, hv.2]

/-- The same margin works for every choice of nonzero frequencies and phase
offsets. The time may be chosen beyond any prescribed horizon. -/
private lemma avoid {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : ι → ℝ) (_ : ∀ i, v i ≠ 0) (target : ι → Angle) (T : ℝ),
      ∃ t : ℝ, T < t ∧ ∀ i, ε ≤ dist ((v i * t : ℝ) : Angle) (target i) := by
  classical
  let N := Fintype.card ι + 1
  have hn : 0 < N := by dsimp [N]; omega
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  let u (a : Fin N) : ℝ := a.val / (N : ℝ)
  have ub (a : Fin N) : u a ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by dsimp [u]; positivity, ?_⟩
    dsimp [u]
    rw [div_le_iff₀ hN, one_mul]
    exact_mod_cast a.isLt.le
  refine ⟨1 / (3 * N), by positivity, ?_⟩
  intro v hv target T
  let time (x : ι → Fin N) := T + 1 + ∑ k, (|1 / v k| + u (x k) / v k)
  have ht (x) : T < time x := by
    have hsum : 0 ≤ ∑ k, (|1 / v k| + u (x k) / v k) := by
      apply Finset.sum_nonneg
      intro k _
      have hab : |u (x k) / v k| ≤ |1 / v k| := by
        rw [abs_div (u (x k)), abs_div (1 : ℝ), abs_one, abs_of_nonneg (ub _).1]
        exact div_le_div_of_nonneg_right (ub _).2 (abs_nonneg _)
      linarith [neg_abs_le (u (x k) / v k)]
    dsimp [time]
    linarith
  let bad (i : ι) (x : ι → Fin N) := dist ((v i * time x : ℝ) : Angle) (target i) < 1 / (3*N)
  obtain ⟨x, hx⟩ := grid_escape N (by dsimp [N]; omega) bad (by
    intro i x y bx by' hxy
    funext k
    by_cases h : k = i
    · subst k
      have hsum : (∑ k ∈ Finset.univ.erase i, (|1 / v k| + u (x k) / v k)) =
          ∑ k ∈ Finset.univ.erase i, (|1 / v k| + u (y k) / v k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hxy k (Finset.ne_of_mem_erase hk)]
      have hd : v i * time x - v i * time y = u (x i) - u (y i) := by
        dsimp [time]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => |1 / v k| + u (y k) / v k) (Finset.mem_univ i), hsum]
        field_simp [hv i]
        ring
      have he : dist ((v i * time x : ℝ) : Angle) ((v i * time y : ℝ) : Angle) =
          |u (x i) - u (y i)| := by
        rw [← small_angle_dist _ _ (ub _) (ub _), dist_eq_norm, dist_eq_norm,
          ← Angle.coe_sub, ← Angle.coe_sub, hd]
      have hh := dist_triangle_right ((v i * time x : ℝ) : Angle)
        ((v i * time y : ℝ) : Angle) (target i)
      rw [he] at hh
      change dist _ _ < _ at bx by'
      have hab : |u (x i) - u (y i)| < 1/N := by
        have hc : 1 / (3 * (N : ℝ)) + 1 / (3 * N) < 1/N := by
          field_simp
          linarith
        linarith
      dsimp [u] at hab
      rw [← sub_div, abs_div, abs_of_pos hN, div_lt_div_iff_of_pos_right hN, abs_lt] at hab
      apply Fin.ext
      exact_mod_cast (show ((x i).val : ℤ) = (y i).val by
        have h1 : -1 < ((x i).val : ℤ) - (y i).val := by exact_mod_cast hab.1
        have h2 : ((x i).val : ℤ) - (y i).val < 1 := by exact_mod_cast hab.2
        omega)
    · exact hxy k h)
  exact ⟨time x, ht x, fun i => le_of_not_gt (hx i)⟩

open OMA.S_mo_475817

private lemma meridian_cos {n : ℕ} (i k : Fin n) (hik : i ≠ k) :
    (Real.cos (π * ((i.val : ℝ) - k.val) / n)) ^ 2 < 1 := by
  let s := π * ((i.val : ℝ) - k.val) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hid : (i.val : ℝ) ≠ k.val := by exact_mod_cast (Fin.val_ne_of_ne hik)
  have hpos : 0 < |s| := abs_pos.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hid)) hn.ne')
  have hlt : |s| < π := by
    dsimp [s]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos Real.pi_pos, div_lt_iff₀ hn,
      mul_lt_mul_iff_right₀ Real.pi_pos, abs_lt]
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) k.val]
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by rfl) hlt.le hpos
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le le_rfl hlt
  rw [Real.cos_zero, Real.cos_abs] at h1
  rw [Real.cos_pi, Real.cos_abs] at h2
  change Real.cos s ^ 2 < 1
  nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1 + Real.cos s by linarith)]

private lemma separated_pos {n : ℕ} (i k : Fin n) (a b : Angle)
    (hp : a.cos ≠ 0) (hs : i ≠ k ∨ a ≠ b) : 0 < separation i k a b := by
  apply Real.arccos_pos.mpr
  by_cases hik : i = k
  · subst k
    have hab : a ≠ b := hs.resolve_left (by simp)
    have ha : (a + -b).cos ≠ 1 := by
      rw [← Angle.cos_zero, ne_eq, Angle.cos_eq_iff_eq_or_eq_neg]
      simpa [← sub_eq_add_neg, sub_eq_zero] using hab
    have hle : (a + -b).cos ≤ 1 := by
      induction a + -b using Angle.induction_on with
      | h x => exact Real.cos_le_one _
    simpa [Angle.cos_add] using lt_of_le_of_ne hle ha
  · let c := Real.cos (π * ((i.val : ℝ) - k.val) / n)
    have h1 := Angle.cos_sq_add_sin_sq a
    have h2 := Angle.cos_sq_add_sin_sq b
    have h3 : (a.cos * c) ^ 2 + a.sin ^ 2 < 1 := by
      nlinarith [mul_pos (sq_pos_of_ne_zero hp) (sub_pos.mpr (meridian_cos i k hik))]
    change a.cos * b.cos * c + a.sin * b.sin < 1
    nlinarith [sq_nonneg (a.cos*c - b.cos), sq_nonneg (a.sin - b.sin)]

private abbrev Config (n : ℕ) := (Fin n × Fin n) × (Angle × Angle)

private lemma radius {n : ℕ} (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i k : Fin n) (a b : Angle),
      ε ≤ dist a ((π / 2 : ℝ) : Angle) → ε ≤ dist a ((-π / 2 : ℝ) : Angle) →
      (i ≠ k ∨ ε ≤ dist a b) → r ≤ separation i k a b := by
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let : CompactSpace Angle := AddCircle.compactSpace _
  let S : Set (Config n) := {z | (z.1.1 ≠ z.1.2 ∨ ε ≤ dist z.2.1 z.2.2) ∧
    ε ≤ dist z.2.1 ((π/2 : ℝ) : Angle) ∧ ε ≤ dist z.2.1 ((-π/2 : ℝ) : Angle)}
  let D (z : Config n) := separation z.1.1 z.1.2 z.2.1 z.2.2
  have aa : Continuous (fun z : Config n => z.2.1) := continuous_fst.comp continuous_snd
  have bb : Continuous (fun z : Config n => z.2.2) := continuous_snd.comp continuous_snd
  have hsep : IsClosed {z : Config n | z.1.1 ≠ z.1.2} :=
    (isClosed_discrete ({p : Fin n × Fin n | p.1 ≠ p.2})).preimage continuous_fst
  have hS : IsClosed S := (hsep.union (isClosed_le continuous_const (aa.dist bb))).inter
    ((isClosed_le continuous_const (aa.dist continuous_const)).inter
      (isClosed_le continuous_const (aa.dist continuous_const)))
  have hl : Continuous (fun z : Config n => Real.cos (π * ((z.1.1.val : ℝ) - z.1.2.val) / n)) :=
    (continuous_of_discreteTopology : Continuous
      (fun q : Fin n × Fin n => Real.cos (π * ((q.1.val : ℝ) - q.2.val) / n))).comp continuous_fst
  have hD : Continuous D := Real.continuous_arccos.comp
    (((Angle.continuous_cos.comp aa).mul (Angle.continuous_cos.comp bb)).mul hl |>.add
      ((Angle.continuous_sin.comp aa).mul (Angle.continuous_sin.comp bb)))
  have pos (z : Config n) (hz : z ∈ S) : 0 < D z := by
    obtain ⟨hor, hpos, hneg⟩ := hz
    apply separated_pos
    · intro hz'
      rcases Angle.cos_eq_zero_iff.mp hz' with h | h
      · rw [h, dist_self] at hpos
        linarith
      · rw [h, dist_self] at hneg
        linarith
    · exact hor.imp_right fun h => dist_pos.mp (he.trans_le h)
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hm⟩ := hS.isCompact.exists_isMinOn hne hD.continuousOn
    refine ⟨D z, pos z hz, ?_⟩
    intro i k a b h₁ h₂ h₃
    have hy : ((i,k),(a,b)) ∈ S := ⟨h₃,h₁,h₂⟩
    exact hm (a := ((i,k),(a,b))) hy
  · exact ⟨1, zero_lt_one, fun i k a b h₁ h₂ h₃ =>
      (hne ⟨((i,k),(a,b)), h₃,h₁,h₂⟩).elim⟩

end GlobeTrotters

open Real GlobeTrotters OMA.S_mo_475817

private theorem every_runner :
    ∀ n : ℕ, 0 < n → ∃ r : ℝ, 0 < r ∧
      ∀ v : Fin n → Fin n → ℝ, (∀ i j, 0 < v i j) →
      (∀ i, Function.Injective (v i)) → ∀ i j : Fin n, ∀ T : ℝ,
      ∃ t : ℝ, T < t ∧ ∀ k l : Fin n, (k, l) ≠ (i, j) →
        r ≤ separation i k (v i j * t) (v k l * t) := by
  intro n _
  obtain ⟨ε, he, select⟩ := avoid (ι := Option (Fin n))
  obtain ⟨r, hr, lower⟩ := radius (n := n) ε he
  refine ⟨r, hr, ?_⟩
  intro v hv inj i j T
  let speed : Option (Fin n) → ℝ
    | none => v i j
    | some l => if l = j then v i j else v i j - v i l
  let target : Option (Fin n) → Angle
    | none => ((-π/2 : ℝ) : Angle)
    | some l => if l = j then ((π/2 : ℝ) : Angle) else 0
  have hn (k) : speed k ≠ 0 := by
    cases k with
    | none => exact (hv i j).ne'
    | some l =>
      by_cases h : l = j
      · simpa [speed, h] using (hv i j).ne'
      · simpa [speed, h] using sub_ne_zero.mpr (fun eq => h ((inj i eq).symm))
  obtain ⟨t, ht, good⟩ := select speed hn target T
  refine ⟨t, ht, ?_⟩
  intro k l hkl
  apply lower
  · simpa [speed, target] using good (some j)
  · exact good none
  · by_cases hik : i = k
    · subst k
      right
      have hl : l ≠ j := by rintro rfl; exact hkl rfl
      have h := good (some l)
      simp only [target, speed, if_neg hl, sub_mul, Angle.coe_sub, dist_zero_right] at h
      rwa [dist_eq_norm]
    · exact Or.inl hik


theorem OMA.solution : type_of% @OMA.S_mo_475817.main := by
  intro n hn
  obtain ⟨r, hr, h⟩ := every_runner n hn
  refine ⟨r, hr, ?_⟩
  intro v hv inj
  let i : Fin n := ⟨0, hn⟩
  have hi (k : Fin n) : Function.Injective (v k) := by
    intro a b hab
    exact congrArg Prod.snd (inj (a₁ := (k,a)) (a₂ := (k,b)) hab)
  exact ⟨i, i, h v hv hi i i 0⟩
