import OMAStatements.S_mo_323713
import Mathlib

namespace OMA.W252V

def S : Setoid ℝ where
  r a b := ∃ α β : ℚ, α ≠ 0 ∧ a = α * b + β
  iseqv := by
    refine ⟨fun a => ⟨1, 0, one_ne_zero, by simp⟩, ?_, ?_⟩
    · rintro a b ⟨α, β, hα, h⟩
      refine ⟨α⁻¹, -(β / α), inv_ne_zero hα, ?_⟩
      have : (α : ℝ) ≠ 0 := by exact_mod_cast hα
      rw [h]; push_cast; field_simp; ring
    · rintro a b c ⟨α, β, hα, h⟩ ⟨α', β', hα', h'⟩
      refine ⟨α * α', α * β' + β, mul_ne_zero hα hα', ?_⟩
      rw [h, h']; push_cast; ring

theorem card_le : Cardinal.mk ℝ ≤ Cardinal.mk (Quotient S) := by
  have h1 : Cardinal.mk ℝ ≤ Cardinal.mk (Quotient S) * Cardinal.aleph0 := by
    apply Cardinal.mk_le_mk_mul_of_mk_preimage_le (Quotient.mk S)
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      have hsub : (Quotient.mk S ⁻¹' {Quotient.mk S a}) ⊆
          Set.range (fun p : ℚ × ℚ => (p.1 : ℝ) * a + p.2) := by
        intro b hb
        have : S b a := Quotient.exact hb
        obtain ⟨α, β, -, h⟩ := this
        exact ⟨(α, β), h.symm⟩
      calc Cardinal.mk (Quotient.mk S ⁻¹' {Quotient.mk S a})
          ≤ Cardinal.mk (Set.range (fun p : ℚ × ℚ => (p.1 : ℝ) * a + p.2)) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.aleph0 := by
            rw [Cardinal.mk_le_aleph0_iff]
            exact Set.countable_coe_iff.mpr (Set.countable_range _)
  by_contra hlt
  push Not at hlt
  have : Cardinal.mk (Quotient S) * Cardinal.aleph0 < Cardinal.mk ℝ := by
    apply Cardinal.mul_lt_of_lt
    · rw [Cardinal.mk_real]; exact Cardinal.aleph0_le_continuum
    · exact hlt
    · rw [Cardinal.mk_real]; exact Cardinal.aleph0_lt_continuum
  exact absurd h1 (not_le.mpr this)

theorem exists_u : ∃ u : ℝ → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x, Irrational (u x)) ∧
    ∀ x x' : ℝ, x ∈ Set.Icc (0:ℝ) 1 → x' ∈ Set.Icc (0:ℝ) 1 → ∀ α β : ℚ,
      u x = α * u x' + β → x = x' := by
  classical
  obtain ⟨g⟩ := card_le
  let e : ℝ → Quotient S := fun x => if g x = Quotient.mk S 0 then g (x + 2) else g x
  have he0 : ∀ x, e x ≠ Quotient.mk S 0 := by
    intro x
    simp only [e]
    split_ifs with h
    · intro h'; have := g.injective (h'.trans h.symm); linarith
    · exact h
  have hinj : ∀ x x', x ∈ Set.Icc (0:ℝ) 1 → x' ∈ Set.Icc (0:ℝ) 1 → e x = e x' → x = x' := by
    intro x x' hx hx' h
    simp only [e] at h
    split_ifs at h with h1 h2 h2
    · have := g.injective h; linarith [hx.1, hx.2, hx'.1, hx'.2]
    · have := g.injective h; linarith [hx.1, hx.2, hx'.1, hx'.2]
    · have := g.injective h; linarith [hx.1, hx.2, hx'.1, hx'.2]
    · exact g.injective h
  have hirr : ∀ x, Irrational (Quotient.out (e x)) := by
    intro x ⟨q, hq⟩
    apply he0 x
    rw [← Quotient.out_eq (e x)]
    exact Quotient.sound ⟨1, q, one_ne_zero, by rw [← hq]; simp⟩
  refine ⟨fun x => Int.fract (Quotient.out (e x)), fun x => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    fun x => ?_, ?_⟩
  · dsimp only
    rw [← Int.self_sub_floor]
    exact (hirr x).sub_intCast _
  · intro x x' hx hx' α β h
    by_cases hα : α = 0
    · subst hα
      exfalso
      apply hirr x
      refine ⟨β + ⌊Quotient.out (e x)⌋, ?_⟩
      dsimp only at h
      rw [← Int.self_sub_floor] at h
      push_cast at h ⊢; linarith
    apply hinj x x' hx hx'
    rw [← Quotient.out_eq (e x), ← Quotient.out_eq (e x')]
    apply Quotient.sound
    refine ⟨α, β + ⌊Quotient.out (e x)⌋ - α * ⌊Quotient.out (e x')⌋, hα, ?_⟩
    dsimp only at h
    rw [← Int.self_sub_floor, ← Int.self_sub_floor] at h
    push_cast at h ⊢; linarith

end OMA.W252V

namespace OMA.W252V

theorem exists_phi : ∃ φ : ℝ → ℝ, Function.Injective φ ∧ ∀ t, φ t ∈ Set.Ioc (1/2 : ℝ) 1 := by
  have h : Cardinal.mk ℝ ≤ Cardinal.mk (Set.Ioc (1/2 : ℝ) 1) := by
    rw [Cardinal.mk_real, Cardinal.mk_Ioc_real (by norm_num)]
  obtain ⟨g⟩ := h
  exact ⟨fun t => (g t : ℝ), fun a b hab => g.injective (Subtype.ext hab), fun t => (g t).2⟩

noncomputable def U : ℝ → ℝ := Classical.choose exists_u
theorem U_mem (x : ℝ) : 0 ≤ U x ∧ U x ≤ 1 := (Classical.choose_spec exists_u).1 x
theorem U_irr (x : ℝ) : Irrational (U x) := (Classical.choose_spec exists_u).2.1 x
theorem U_ind : ∀ x x' : ℝ, x ∈ Set.Icc (0:ℝ) 1 → x' ∈ Set.Icc (0:ℝ) 1 → ∀ α β : ℚ,
      U x = α * U x' + β → x = x' := (Classical.choose_spec exists_u).2.2

noncomputable def Φ : ℝ → ℝ := Classical.choose exists_phi
theorem Φ_inj : Function.Injective Φ := (Classical.choose_spec exists_phi).1
theorem Φ_mem (t : ℝ) : Φ t ∈ Set.Ioc (1/2 : ℝ) 1 := (Classical.choose_spec exists_phi).2 t

def δ (n : ℕ) : ℚ := 1 / 8 * (1 / 2) ^ n
def qq (n : ℕ) : ℚ := min ((n.unpair.1 : ℚ) / (n.unpair.2 + 1)) 1
def aa (n : ℕ) : ℚ := qq n * (1 - δ n)
noncomputable def ρ (n : ℕ) (x : ℝ) : ℝ := (aa n : ℝ) + (δ n : ℝ) * U x

theorem δ_cast (n : ℕ) : (δ n : ℝ) = 1 / 8 * (1 / 2) ^ n := by simp [δ]

theorem δ_pos (n : ℕ) : 0 < (δ n : ℝ) := by rw [δ_cast]; positivity

theorem δ_le (n : ℕ) : (δ n : ℝ) ≤ 1 / 8 := by
  rw [δ_cast]
  have : ((1:ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem qq_mem (n : ℕ) : 0 ≤ (qq n : ℝ) ∧ (qq n : ℝ) ≤ 1 := by
  have h1 : (0 : ℚ) ≤ qq n := by unfold qq; apply le_min (by positivity) (by norm_num)
  have h2 : qq n ≤ 1 := min_le_right _ _
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem aa_cast (n : ℕ) : (aa n : ℝ) = (qq n : ℝ) * (1 - (δ n : ℝ)) := by simp [aa]

theorem ρ_bounds (n : ℕ) (x : ℝ) : (aa n : ℝ) ≤ ρ n x ∧ ρ n x ≤ (aa n : ℝ) + δ n := by
  have := U_mem x; have := δ_pos n
  unfold ρ
  constructor <;> nlinarith

theorem ρ_mem (n : ℕ) (x : ℝ) : ρ n x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ρ_bounds n x
  have := qq_mem n; have := δ_pos n; have := δ_le n
  rw [aa_cast] at h1 h2
  constructor <;> nlinarith

theorem ρ_inj {n m : ℕ} {x x' : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hx' : x' ∈ Set.Icc (0:ℝ) 1)
    (h : ρ n x = ρ m x') : n = m ∧ x = x' := by
  have hn : (δ n : ℝ) ≠ 0 := (δ_pos n).ne'
  have hnq : δ n ≠ 0 := by exact_mod_cast hn
  have hxx : x = x' := by
    apply U_ind x x' hx hx' (δ m / δ n) ((aa m - aa n) / δ n)
    unfold ρ at h
    push_cast
    field_simp
    linarith
  subst hxx
  refine ⟨?_, rfl⟩
  by_contra hnm
  have hd : δ n ≠ δ m := by
    intro e
    apply hnm
    unfold δ at e
    have : ((1:ℚ) / 2) ^ n = (1 / 2) ^ m := by linarith
    exact pow_right_injective₀ (by norm_num) (by norm_num) this
  have hd' : ((δ n : ℝ) - δ m) ≠ 0 := by
    intro e; apply hd; exact_mod_cast (sub_eq_zero.mp e)
  apply U_irr x
  refine ⟨(aa m - aa n) / (δ n - δ m), ?_⟩
  unfold ρ at h
  push_cast
  field_simp
  linarith

def P (t : ℝ) : Prop := ∃ n, ∃ x ∈ Set.Icc (0:ℝ) 1, ρ n x = t

open Classical in
noncomputable def F (t x : ℝ) : ℝ :=
  if h : (x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ n, ρ n x = t) then (1 / 2) ^ (Nat.find h.2)
  else if (¬ P t ∧ Φ t = x) then 1 else 0

theorem F_rho {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : F (ρ n x) x = (1 / 2) ^ n := by
  have h : (x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ m, ρ m x = ρ n x) := ⟨hx, n, rfl⟩
  unfold F
  rw [dif_pos h]
  congr 1
  exact (ρ_inj hx hx (Nat.find_spec h.2)).1

theorem F_nonneg (t x : ℝ) : 0 ≤ F t x := by
  unfold F; split_ifs <;> positivity

theorem F_zero_of_lt {t x : ℝ} (hx : x < 1 / 2) (h : ¬ ∃ n, ρ n x = t) : F t x = 0 := by
  unfold F
  rw [dif_neg (fun h' => h h'.2), if_neg]
  rintro ⟨-, e⟩
  have := (Φ_mem t).1
  linarith

theorem tsum_const {x r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hx2 : x < 1 / 2)
    (hr : ∀ n, r ∉ Set.Icc (aa n : ℝ) (aa n + δ n)) :
    (∑' t : Set.Icc (0:ℝ) 1, if (t : ℝ) ≤ r then F t x else 0) =
      ∑' n : ℕ, if (aa n : ℝ) ≤ r then ((1:ℝ) / 2) ^ n else 0 := by
  let g : ℕ → Set.Icc (0:ℝ) 1 := fun n => ⟨ρ n x, ρ_mem n x⟩
  have hg : Function.Injective g := fun a b e => (ρ_inj hx hx (congrArg Subtype.val e)).1
  rw [← hg.tsum_eq]
  · congr 1
    funext n
    simp only [g, F_rho hx]
    obtain ⟨b1, b2⟩ := ρ_bounds n x
    by_cases ha : (aa n : ℝ) ≤ r
    · have : ρ n x ≤ r := by
        by_contra hc
        exact hr n ⟨ha, by linarith⟩
      rw [if_pos this, if_pos ha]
    · rw [if_neg (by intro h; exact ha (le_trans b1 h)), if_neg ha]
  · intro t ht
    rw [Function.mem_support] at ht
    by_contra hc
    apply ht
    have : ¬ ∃ n, ρ n x = t := by
      rintro ⟨n, hn⟩
      exact hc ⟨n, Subtype.ext hn⟩
    rw [F_zero_of_lt hx2 this]
    simp

end OMA.W252V

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323713.main) := by
  intro hmain
  have H1 : ∀ r : Set.Icc (0:ℝ) 1, ∃ x ∈ Set.Icc (0:ℝ) 1,
      0 < OMA.W252V.F r x ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ x → OMA.W252V.F r y = 0 := by
    intro r
    by_cases hP : OMA.W252V.P r
    · obtain ⟨n, x, hx, hρ⟩ := hP
      refine ⟨x, hx, ?_, ?_⟩
      · rw [← hρ, OMA.W252V.F_rho hx]; positivity
      · intro y hy hyx
        unfold OMA.W252V.F
        rw [dif_neg, if_neg]
        · rintro ⟨h, -⟩; exact h ⟨n, x, hx, hρ⟩
        · rintro ⟨-, m, hm⟩
          exact hyx (OMA.W252V.ρ_inj hy hx (hm.trans hρ.symm)).2
    · have hm := OMA.W252V.Φ_mem r
      refine ⟨OMA.W252V.Φ r, ⟨by linarith [hm.1], hm.2⟩, ?_, ?_⟩
      · unfold OMA.W252V.F
        rw [dif_neg, if_pos ⟨hP, rfl⟩]
        · norm_num
        · rintro ⟨h1, m, hm⟩; exact hP ⟨m, _, h1, hm⟩
      · intro y hy hyx
        unfold OMA.W252V.F
        rw [dif_neg, if_neg]
        · rintro ⟨-, e⟩; exact hyx e.symm
        · rintro ⟨-, m, hm⟩; exact hP ⟨m, y, hy, hm⟩
  have H2 : ∀ x ∈ Set.Icc (0:ℝ) 1, Summable (fun r : Set.Icc (0:ℝ) 1 => OMA.W252V.F r x) := by
    intro x hx
    classical
    let A : Set.Icc (0:ℝ) 1 → ℝ := fun t =>
      if h : ∃ n, OMA.W252V.ρ n x = t then (1 / 2) ^ (Nat.find h) else 0
    let B : Set.Icc (0:ℝ) 1 → ℝ := fun t =>
      if (¬ OMA.W252V.P t ∧ OMA.W252V.Φ t = x) then 1 else 0
    have hAB : (fun r : Set.Icc (0:ℝ) 1 => OMA.W252V.F r x) = fun t => A t + B t := by
      funext t
      simp only [A, B]
      by_cases h : ∃ n, OMA.W252V.ρ n x = t
      · have hP : OMA.W252V.P t := by obtain ⟨n, hn⟩ := h; exact ⟨n, x, hx, hn⟩
        unfold OMA.W252V.F
        rw [dif_pos ⟨hx, h⟩, dif_pos h, if_neg (fun h' => h'.1 hP)]
        simp
      · unfold OMA.W252V.F
        rw [dif_neg (fun h' => h h'.2), dif_neg h]
        simp
    rw [hAB]
    apply Summable.add
    · let g : ℕ → Set.Icc (0:ℝ) 1 := fun n => ⟨OMA.W252V.ρ n x, OMA.W252V.ρ_mem n x⟩
      have hg : Function.Injective g := fun a b e =>
        (OMA.W252V.ρ_inj hx hx (congrArg Subtype.val e)).1
      rw [← hg.summable_iff]
      · have : A ∘ g = fun n => ((1:ℝ) / 2) ^ n := by
          funext n
          simp only [Function.comp, A, g]
          have h : ∃ m, OMA.W252V.ρ m x = OMA.W252V.ρ n x := ⟨n, rfl⟩
          rw [dif_pos h]
          congr 1
          exact (OMA.W252V.ρ_inj hx hx (Nat.find_spec h)).1
        rw [this]
        exact summable_geometric_two
      · intro t ht
        simp only [A]
        rw [dif_neg]
        rintro ⟨n, hn⟩
        exact ht ⟨n, Subtype.ext hn⟩
    · apply summable_of_finite_support
      apply Set.Subsingleton.finite
      intro a ha b hb
      simp only [Function.mem_support, B] at ha hb
      split_ifs at ha hb with h1 h2
      · exact Subtype.ext (OMA.W252V.Φ_inj (h1.2.trans h2.2.symm))
      all_goals simp_all
  have H3 : ∀ x ∈ Set.Icc (0:ℝ) 1, Set.Icc (0:ℝ) 1 ⊆
      closure {r : ℝ | ∃ t : Set.Icc (0:ℝ) 1, (t : ℝ) = r ∧ 0 < OMA.W252V.F t x} := by
    intro x hx y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    set j := ⌊y * (k + 1)⌋₊ with hj
    have hk1 : (0:ℝ) < k + 1 := by positivity
    have hj1 : (j : ℝ) ≤ y * (k + 1) := Nat.floor_le (by nlinarith [hy.1])
    have hj2 : y * (k + 1) < j + 1 := Nat.lt_floor_add_one _
    let n := Nat.pair j k
    have hun : n.unpair = (j, k) := Nat.unpair_pair j k
    have hq : (OMA.W252V.qq n : ℝ) = j / (k + 1) := by
      unfold OMA.W252V.qq
      rw [hun]
      have : (j : ℚ) / (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (j : ℝ) ≤ k + 1 := by nlinarith [hy.2]
        exact_mod_cast this
      rw [min_eq_left this]
      push_cast; ring
    have hkn : k ≤ n := Nat.right_le_pair j k
    have hδ : (OMA.W252V.δ n : ℝ) ≤ 1 / (k + 1) := by
      rw [OMA.W252V.δ_cast]
      have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by
        have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast this
      have h3 : (1:ℝ) / 8 * ((1:ℝ) / 2) ^ n = 1 / (8 * 2 ^ n) := by
        rw [div_pow, one_pow]; ring
      rw [h3, div_le_div_iff₀ (by positivity) hk1]
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      nlinarith
    refine ⟨OMA.W252V.ρ n x, ⟨⟨_, OMA.W252V.ρ_mem n x⟩, rfl, ?_⟩, ?_⟩
    · show 0 < OMA.W252V.F (OMA.W252V.ρ n x) x
      rw [OMA.W252V.F_rho hx]; positivity
    · have hu := OMA.W252V.U_mem x
      have hρ : OMA.W252V.ρ n x - j / (k + 1) =
          (OMA.W252V.δ n : ℝ) * (OMA.W252V.U x - j / (k + 1)) := by
        unfold OMA.W252V.ρ
        rw [OMA.W252V.aa_cast, hq]; ring
      have hqm := OMA.W252V.qq_mem n
      rw [hq] at hqm
      have hδp := OMA.W252V.δ_pos n
      have e1 : |OMA.W252V.ρ n x - j / (k + 1)| ≤ 1 / (k + 1) := by
        rw [hρ, abs_mul, abs_of_pos hδp]
        have : |OMA.W252V.U x - j / (k + 1)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hqm.1, hqm.2]
        nlinarith [abs_nonneg (OMA.W252V.U x - j / (k + 1))]
      have e2 : |y - j / (k + 1)| ≤ 1 / (k + 1) := by
        have e : y - j / (k + 1) = (y * (k + 1) - j) / (k + 1) := by field_simp
        rw [e, abs_div, abs_of_pos hk1, div_le_div_iff_of_pos_right hk1, abs_le]
        constructor <;> linarith
      rw [Real.dist_eq]
      calc |y - OMA.W252V.ρ n x| ≤ |y - j / (k + 1)| + |OMA.W252V.ρ n x - j / (k + 1)| := by
            rw [abs_sub_comm (OMA.W252V.ρ n x)]; exact abs_sub_le _ _ _
        _ < ε := by linarith
  have hconc := hmain (fun t x => OMA.W252V.F t x) H1 H2 H3
  have hc : ∀ᵐ r ∂(volume.restrict (Set.Icc (0:ℝ) 1)), ∀ᵐ x ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      ¬ ContinuousWithinAt (fun x => ∑' t : Set.Icc (0:ℝ) 1,
        if (t : ℝ) ≤ r then OMA.W252V.F t x else 0) (Set.Icc (0:ℝ) 1) x := hconc
  set R := {r : ℝ | ∀ n, r ∉ Set.Icc (OMA.W252V.aa n : ℝ) (OMA.W252V.aa n + OMA.W252V.δ n)}
  have hRsub : R ⊆ {r | ¬ ∀ᵐ x ∂(volume.restrict (Set.Icc (0:ℝ) 1)),
      ¬ ContinuousWithinAt (fun x => ∑' t : Set.Icc (0:ℝ) 1,
        if (t : ℝ) ≤ r then OMA.W252V.F t x else 0) (Set.Icc (0:ℝ) 1) x} := by
    intro r hr hae
    rw [ae_iff] at hae
    simp only [not_not] at hae
    have hsub : Set.Ioo (0:ℝ) (1 / 2) ⊆ {x | ContinuousWithinAt (fun x => ∑' t : Set.Icc (0:ℝ) 1,
        if (t : ℝ) ≤ r then OMA.W252V.F t x else 0) (Set.Icc (0:ℝ) 1) x} := by
      intro x hx
      have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
      refine Set.mem_setOf.mpr ?_
      apply ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (α := ℝ) (s := Set.Icc (0:ℝ) 1) (x := x)
          (b := ∑' n : ℕ, if (OMA.W252V.aa n : ℝ) ≤ r then ((1:ℝ) / 2) ^ n else 0))
      · have : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin x (Set.Icc (0:ℝ) 1) :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)
        filter_upwards [this, self_mem_nhdsWithin] with z hz hzI
        exact OMA.W252V.tsum_const hzI hz hr
      · exact OMA.W252V.tsum_const hxI hx.2 hr
    have := measure_mono (μ := volume.restrict (Set.Icc (0:ℝ) 1)) hsub
    rw [hae, Measure.restrict_apply' measurableSet_Icc,
      Set.inter_eq_left.mpr (show Set.Ioo (0:ℝ) (1 / 2) ⊆ Set.Icc 0 1 from
        fun z hz => ⟨hz.1.le, by linarith [hz.2]⟩), Real.volume_Ioo] at this
    norm_num at this
  rw [ae_iff] at hc
  have h0 := measure_mono_null hRsub hc
  rw [Measure.restrict_apply' measurableSet_Icc] at h0
  have hcov : Set.Icc (0:ℝ) 1 ⊆ (R ∩ Set.Icc (0:ℝ) 1) ∪
      ⋃ n, Set.Icc (OMA.W252V.aa n : ℝ) (OMA.W252V.aa n + OMA.W252V.δ n) := by
    intro z hz
    by_cases h : z ∈ R
    · exact Or.inl ⟨h, hz⟩
    · right
      simp only [R, Set.mem_ofPred_eq, not_forall, not_not] at h
      exact Set.mem_iUnion.mpr h
  have h1 := measure_mono (μ := volume) hcov
  have h2 := measure_union_le (μ := volume) (R ∩ Set.Icc (0:ℝ) 1)
    (⋃ n, Set.Icc (OMA.W252V.aa n : ℝ) (OMA.W252V.aa n + OMA.W252V.δ n))
  have h3 := measure_iUnion_le (μ := volume)
    (fun n => Set.Icc (OMA.W252V.aa n : ℝ) (OMA.W252V.aa n + OMA.W252V.δ n))
  simp only [Real.volume_Icc, add_sub_cancel_left] at h1 h3
  rw [h0, zero_add] at h2
  have hsum : ∑' n, ENNReal.ofReal (OMA.W252V.δ n : ℝ) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (OMA.W252V.δ_pos n).le)]
    · congr 1
      simp only [OMA.W252V.δ_cast]
      rw [tsum_mul_left, tsum_geometric_two]; norm_num
    · simp only [OMA.W252V.δ_cast]
      exact summable_geometric_two.mul_left _
  have := h1.trans (h2.trans (h3.trans hsum.le))
  norm_num at this

