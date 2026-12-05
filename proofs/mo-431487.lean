import OMAStatements.S_mo_431487
import Mathlib

namespace P431487

open OMA.S_mo_431487 Filter

lemma d1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

lemma pigeon (N : ℕ) (a b : Fin N → ℝ) (x : ℕ → ℝ) (hx : StrictMono x) :
    ∃ i, i < 2 * N + 1 ∧
      ∀ j, (x i ∈ Set.Icc (a j) (b j) ↔ x (i + 1) ∈ Set.Icc (a j) (b j)) := by
  classical
  by_contra hne
  have h2 : ∀ i : Fin (2 * N + 1), ∃ j,
      (x i < a j ∧ a j ≤ x (i + 1)) ∨ (x i ≤ b j ∧ b j < x (i + 1)) := by
    intro i
    by_contra hcon
    apply hne
    refine ⟨i, i.isLt, fun j => ?_⟩
    have hj := not_exists.mp hcon j
    push_neg at hj
    have hlt : x i < x (i + 1) := hx (Nat.lt_succ_self _)
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨by linarith, hj.2 h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨?_, by linarith⟩
      by_contra h4
      push_neg at h4
      have := hj.1 h4
      linarith
  choose jf hjf using h2
  let g : Fin (2 * N + 1) → Fin N × Bool :=
    fun i => (jf i, decide (x i < a (jf i) ∧ a (jf i) ≤ x (i + 1)))
  have hkey : ∀ i i' : Fin (2 * N + 1), i.val < i'.val → g i = g i' → False := by
    intro i i' hlt h
    have hj : jf i = jf i' := congrArg Prod.fst h
    have hd : decide (x i < a (jf i) ∧ a (jf i) ≤ x (i + 1)) =
        decide (x i' < a (jf i') ∧ a (jf i') ≤ x (i' + 1)) := congrArg Prod.snd h
    have hiff := decide_eq_decide.mp hd
    have hm : x (i + 1) ≤ x i' := hx.monotone (Nat.succ_le_of_lt hlt)
    by_cases hP : x i < a (jf i) ∧ a (jf i) ≤ x (i + 1)
    · have hP' := hiff.mp hP
      rw [← hj] at hP'
      linarith [hP.2, hP'.1]
    · have hP' : ¬ (x i' < a (jf i') ∧ a (jf i') ≤ x (i' + 1)) := fun h => hP (hiff.mpr h)
      have q1 := (hjf i).resolve_left hP
      have q2 := (hjf i').resolve_left hP'
      rw [← hj] at q2
      linarith [q1.2, q2.1]
  have hg : Function.Injective g := by
    intro i i' h
    by_contra hii
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii) with hlt | hlt
    · exact hkey i i' hlt h
    · exact hkey i' i hlt h.symm
  have := Fintype.card_le_of_injective g hg
  simp at this
  omega

/-- The amplitude. -/
noncomputable def amp (N : ℕ) (s : ℝ) : ℝ := 1 / (2 * (Real.pi * ((N : ℝ) + 1)) ^ s)

/-- The oscillating function. -/
noncomputable def fN (N : ℕ) (s : ℝ) (x : ↥(cube 1 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (amp N s * Real.cos (Real.pi * ((N : ℝ) + 1) * (x.val 0 + 1)))

lemma hL (N : ℕ) : 0 < Real.pi * ((N : ℝ) + 1) := by positivity

lemma amp_pos (N : ℕ) (s : ℝ) : 0 < amp N s := by
  unfold amp
  have := Real.rpow_pos_of_pos (hL N) s
  positivity

lemma fN_dist (N : ℕ) (s : ℝ) (x y : ↥(cube 1 1)) :
    dist (fN N s x) (fN N s y) =
      amp N s * |Real.cos (Real.pi * ((N : ℝ) + 1) * (x.val 0 + 1))
        - Real.cos (Real.pi * ((N : ℝ) + 1) * (y.val 0 + 1))| := by
  rw [d1]
  simp only [fN, EuclideanSpace.single_apply, if_true]
  rw [← mul_sub, abs_mul, abs_of_pos (amp_pos N s)]

lemma cos_bd (N : ℕ) (x y : ↥(cube 1 1)) :
    |Real.cos (Real.pi * ((N : ℝ) + 1) * (x.val 0 + 1))
        - Real.cos (Real.pi * ((N : ℝ) + 1) * (y.val 0 + 1))|
      ≤ Real.pi * ((N : ℝ) + 1) * |x.val 0 - y.val 0| := by
  refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
  have : Real.pi * ((N : ℝ) + 1) * (x.val 0 + 1) - Real.pi * ((N : ℝ) + 1) * (y.val 0 + 1)
      = Real.pi * ((N : ℝ) + 1) * (x.val 0 - y.val 0) := by ring
  rw [this, abs_mul, abs_of_pos (hL N)]

lemma modulus (N : ℕ) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x y : ↥(cube 1 1)) :
    dist (fN N s x) (fN N s y) ≤ (dist x y) ^ s := by
  rw [fN_dist]
  have hd : dist x y = |x.val 0 - y.val 0| := by rw [Subtype.dist_eq, d1]
  rw [hd]
  set t := |x.val 0 - y.val 0| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  set L := Real.pi * ((N : ℝ) + 1) with hLdef
  have hLp : 0 < L := hL N
  have hc1 := cos_bd N x y
  rw [← ht, ← hLdef] at hc1
  set D := |Real.cos (L * (x.val 0 + 1)) - Real.cos (L * (y.val 0 + 1))| with hD
  have hc2 : D ≤ 2 := by
    have h1 := Real.abs_cos_le_one (L * (x.val 0 + 1))
    have h2 := Real.abs_cos_le_one (L * (y.val 0 + 1))
    have := abs_sub (Real.cos (L * (x.val 0 + 1))) (Real.cos (L * (y.val 0 + 1)))
    linarith
  have hq0 : 0 ≤ (L * t) ^ s := Real.rpow_nonneg (by positivity) s
  have hq : D ≤ 2 * (L * t) ^ s := by
    by_cases h : L * t ≤ 1
    · rcases (mul_nonneg hLp.le ht0).eq_or_lt with h0 | h0
      · linarith
      · have := Real.rpow_le_rpow_of_exponent_ge h0 h hs1
        rw [Real.rpow_one] at this
        linarith
    · have := Real.one_le_rpow (le_of_not_ge h) hs0.le
      linarith
  rw [Real.mul_rpow hLp.le ht0] at hq
  have hLs : 0 < L ^ s := Real.rpow_pos_of_pos hLp s
  have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht0 s
  have ha : amp N s = 1 / (2 * L ^ s) := rfl
  calc amp N s * D ≤ amp N s * (2 * (L ^ s * t ^ s)) :=
        mul_le_mul_of_nonneg_left hq (amp_pos N s).le
    _ = t ^ s := by rw [ha]; field_simp

lemma unifcont (N : ℕ) (s : ℝ) : UniformContinuous (fN N s) := by
  have hK : 0 ≤ amp N s * (Real.pi * ((N : ℝ) + 1)) := mul_nonneg (amp_pos N s).le (hL N).le
  apply LipschitzWith.uniformContinuous (K := Real.toNNReal (amp N s * (Real.pi * ((N : ℝ) + 1))))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ hK, fN_dist]
  have hd : dist x y = |x.val 0 - y.val 0| := by rw [Subtype.dist_eq, d1]
  rw [hd]
  refine (mul_le_mul_of_nonneg_left (cos_bd N x y) (amp_pos N s).le).trans (le_of_eq ?_)
  ring

/-- The sample points. -/
noncomputable def xr (N : ℕ) (i : ℕ) : ℝ := -1 + (i : ℝ) / ((N : ℝ) + 1)

lemma xr_mono (N : ℕ) : StrictMono (xr N) := by
  intro i j hij
  unfold xr
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have : (i : ℝ) < j := by exact_mod_cast hij
  have := div_lt_div_of_pos_right this hN
  linarith

lemma mem (N i : ℕ) (hi : i ≤ 2 * N + 1) :
    EuclideanSpace.single (0 : Fin 1) (xr N i) ∈ cube 1 1 := by
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp only [EuclideanSpace.single_apply, if_true, Set.mem_Icc]
  unfold xr
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : (0 : ℝ) ≤ (i : ℝ) / ((N : ℝ) + 1) := by positivity
  have h2 : (i : ℝ) / ((N : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ hN]
    have : (i : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hi
    linarith
  constructor <;> linarith

lemma key (N : ℕ) (s : ℝ) (a b : Fin N → Fin 1 → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    (δ : ℝ) (herr : ∀ x : ↥(cube 1 1), ‖boxSum a b k x.val - fN N s x‖ ≤ δ) :
    amp N s ≤ δ := by
  obtain ⟨i, hi, hpat⟩ := pigeon N (fun j => a j 0) (fun j => b j 0) (xr N) (xr_mono N)
  have hbox : boxSum a b k (EuclideanSpace.single (0 : Fin 1) (xr N i)) =
      boxSum a b k (EuclideanSpace.single (0 : Fin 1) (xr N (i + 1))) := by
    unfold boxSum
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hy : ∀ y : ℝ, (∀ i' : Fin 1, (EuclideanSpace.single (0 : Fin 1) y) i' ∈
        Set.Icc (a j i') (b j i')) ↔ y ∈ Set.Icc (a j 0) (b j 0) := by
      intro y
      simp [Fin.forall_fin_one]
    exact if_congr ((hy _).trans ((hpat j).trans (hy _).symm)) rfl rfl
  have h1 := herr ⟨_, mem N i (by omega)⟩
  have h2 := herr ⟨_, mem N (i + 1) (by omega)⟩
  simp only at h1 h2
  rw [hbox] at h1
  set v := boxSum a b k (EuclideanSpace.single (0 : Fin 1) (xr N (i + 1))) with hv
  have h3 : dist (fN N s ⟨_, mem N i (by omega)⟩) (fN N s ⟨_, mem N (i + 1) (by omega)⟩)
      ≤ 2 * δ := by
    rw [dist_eq_norm]
    calc ‖fN N s ⟨_, mem N i (by omega)⟩ - fN N s ⟨_, mem N (i + 1) (by omega)⟩‖
        = ‖(v - fN N s ⟨_, mem N (i + 1) (by omega)⟩) - (v - fN N s ⟨_, mem N i (by omega)⟩)‖ := by
          congr 1; abel
      _ ≤ ‖v - fN N s ⟨_, mem N (i + 1) (by omega)⟩‖ + ‖v - fN N s ⟨_, mem N i (by omega)⟩‖ :=
          norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  rw [fN_dist] at h3
  simp only [EuclideanSpace.single_apply, if_true] at h3
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e1 : Real.pi * ((N : ℝ) + 1) * (xr N i + 1) = (i : ℕ) * Real.pi := by
    unfold xr; field_simp; ring
  have e2 : Real.pi * ((N : ℝ) + 1) * (xr N (i + 1) + 1) = ((i + 1 : ℕ) : ℝ) * Real.pi := by
    unfold xr; push_cast; field_simp; ring
  rw [e1, e2, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi] at h3
  have e3 : |(-1 : ℝ) ^ i - (-1) ^ (i + 1)| = 2 := by
    rcases Nat.even_or_odd i with h | h
    · rw [pow_succ, h.neg_one_pow]; norm_num
    · rw [pow_succ, h.neg_one_pow]; norm_num
  rw [e3] at h3
  linarith

lemma size (N : ℕ) (hN1 : 1 ≤ N) (r s c : ℝ) (hr : 0 < r) (hs0 : 0 < s) (hsr : s ≤ r / 2)
    (hc : 0 < c) (hB : 2 * c * (8 : ℝ) ^ (r / 2) ≤ (N : ℝ) ^ (r / 2)) :
    c * (N : ℝ) ^ (-r) ≤ amp N s := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpi : Real.pi * ((N : ℝ) + 1) ≤ 8 * N := by
    have := mul_le_mul_of_nonneg_right Real.pi_le_four (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1)
    linarith
  have hLp := hL N
  have h1 : (Real.pi * ((N : ℝ) + 1)) ^ s ≤ (8 * (N : ℝ)) ^ (r / 2) :=
    (Real.rpow_le_rpow hLp.le hpi hs0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hsr)
  have h2 : (8 * (N : ℝ)) ^ (r / 2) = 8 ^ (r / 2) * (N : ℝ) ^ (r / 2) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h3 : (N : ℝ) ^ r = (N : ℝ) ^ (r / 2) * (N : ℝ) ^ (r / 2) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have h4 : (N : ℝ) ^ (-r) = ((N : ℝ) ^ r)⁻¹ := Real.rpow_neg (by linarith) r
  have hNrpos : 0 < (N : ℝ) ^ r := Real.rpow_pos_of_pos (by linarith) r
  have hLs : 0 < (Real.pi * ((N : ℝ) + 1)) ^ s := Real.rpow_pos_of_pos hLp s
  have hX : 0 < (N : ℝ) ^ (r / 2) := Real.rpow_pos_of_pos (by linarith) _
  unfold amp
  rw [h4, ← div_eq_mul_inv, div_le_div_iff₀ hNrpos (by positivity)]
  calc c * (2 * (Real.pi * ((N : ℝ) + 1)) ^ s)
      ≤ c * (2 * (8 ^ (r / 2) * (N : ℝ) ^ (r / 2))) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = (2 * c * 8 ^ (r / 2)) * (N : ℝ) ^ (r / 2) := by ring
    _ ≤ (N : ℝ) ^ (r / 2) * (N : ℝ) ^ (r / 2) := mul_le_mul_of_nonneg_right hB hX.le
    _ = 1 * (N : ℝ) ^ r := by rw [h3]; ring

end P431487

theorem OMA.solution : type_of% @OMA.S_mo_431487.main := by
  intro H
  obtain ⟨r, hr, H⟩ := H 1 one_pos 1 1 one_pos one_pos
  have hs0 : 0 < min (r / 2) 1 := lt_min (by positivity) one_pos
  have hs1 : min (r / 2) 1 ≤ 1 := min_le_right _ _
  have hsr : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
  obtain ⟨c, hc, N₀, H⟩ := H (fun t => t ^ (min (r / 2) 1)) (Real.zero_rpow hs0.ne')
    (fun x hx y hy hxy => Real.rpow_le_rpow hx hxy hs0.le)
    ((Real.continuousAt_rpow_const 0 _ (Or.inr hs0.le)).continuousWithinAt)
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 2 * c * (8 : ℝ) ^ (r / 2) ≤ (N : ℝ) ^ (r / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < r / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hB, hN0, hN1⟩ :=
    (hev.and ((Filter.eventually_ge_atTop N₀).and (Filter.eventually_ge_atTop 1))).exists
  obtain ⟨a, b, k, δ, hδ, herr⟩ := H N hN0 (by omega) (P431487.fN N (min (r / 2) 1))
    (P431487.unifcont N _) (P431487.modulus N _ hs0 hs1)
  have hA := P431487.key N _ a b k δ herr
  have hfin := P431487.size N hN1 r _ c hr hs0 hsr hc hB
  linarith
