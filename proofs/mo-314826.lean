import OMAStatements.S_mo_314826

namespace MO314826Proof

open Matrix Finset OMA.S_mo_314826

private def allConst (n : ℕ) (b : Bool) : Word n :=
  ⟨List.replicate (2 * n) b, List.length_replicate⟩

private lemma allConst_ne {n : ℕ} (hn : 0 < n) : allConst n false ≠ allConst n true := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := congrArg (fun w => w.1.head?) h
  have h2 : 2 * m.succ = (2 * m + 1) + 1 := by omega
  change (List.replicate (2 * m.succ) false).head? = (List.replicate (2 * m.succ) true).head? at h1
  rw [h2] at h1
  simp only [List.replicate_succ, List.head?_cons] at h1
  cases h1

private lemma terminal_iff {n : ℕ} (s : Word n) :
    terminal s ↔ s = allConst n false ∨ s = allConst n true := by
  unfold terminal allConst
  constructor
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

private def leadRun (b : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => if x = b then leadRun b xs + 1 else 0

private lemma leadRun_le_length (b : Bool) (l : List Bool) : leadRun b l ≤ l.length := by
  induction l with
  | nil => simp [leadRun]
  | cons x xs ih =>
    simp only [leadRun, List.length_cons]
    split_ifs <;> omega

private lemma leadRun_eq_length_iff (b : Bool) (l : List Bool) :
    leadRun b l = l.length ↔ l = List.replicate l.length b := by
  induction l with
  | nil => simp [leadRun]
  | cons x xs ih =>
    simp only [leadRun, List.length_cons, List.replicate_succ]
    constructor
    · intro h
      by_cases hxb : x = b
      · subst hxb
        simp only [↓reduceIte] at h
        have hlen : leadRun x xs = xs.length := by omega
        exact congrArg (List.cons x) (ih.mp hlen)
      · simp only [hxb, ↓reduceIte] at h
        omega
    · intro h
      have hx : x = b := (List.cons.inj h).1
      have hxs : xs = List.replicate xs.length b := (List.cons.inj h).2
      subst hx
      simp [ih.mpr hxs]

private lemma leadRun_append_ge (b : Bool) (u v : List Bool) :
    leadRun b u ≤ leadRun b (u ++ v) := by
  induction u with
  | nil => simp [leadRun]
  | cons x xs ih =>
    simp only [List.cons_append, leadRun]
    split_ifs <;> omega

private lemma leadRun_take (b : Bool) (l : List Bool) (k : ℕ) :
    leadRun b (l.take k) = min (leadRun b l) k := by
  induction l generalizing k with
  | nil => simp [leadRun]
  | cons x xs ih =>
    cases k with
    | zero => simp [leadRun]
    | succ k =>
      simp only [List.take_succ_cons, leadRun]
      split_ifs with hxb
      · rw [ih k]; omega
      · simp

private lemma reflectLeft_replicate (k : ℕ) (b : Bool) :
    reflectLeft (List.replicate (k + 1) b) = List.replicate (2 * (k + 1)) b := by
  rw [List.replicate_succ, reflectLeft, List.reverse_replicate, ← List.replicate_add]
  have h2 : 2 * (k + 1) = (k + k) + 1 + 1 := by omega
  rw [h2, List.replicate_succ, List.replicate_succ]

private lemma leftWord_leadRun {n : ℕ} (hn : 0 < n) (s : Word n) (b : Bool)
    (hhead : 1 ≤ leadRun b (s.1.take n)) :
    terminal (leftWord s) ∨
      min (leadRun b (s.1.take n) + 1) n ≤ leadRun b ((leftWord s).1.take n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlen : (s.1.take (m + 1)).length = m + 1 := by
    rw [List.length_take, s.2, Nat.min_eq_left (by omega)]
  cases htake : s.1.take (m + 1) with
  | nil =>
    rw [htake] at hlen; simp at hlen
  | cons x u =>
    rw [htake] at hhead hlen
    have hxb : x = b := by
      simp only [leadRun] at hhead
      split_ifs at hhead with h
      · exact h
      · omega
    subst hxb
    have hru : leadRun x (x :: u) = leadRun x u + 1 := by simp [leadRun]
    by_cases hfull : leadRun x u = u.length
    · left
      have hu_len : u.length = m := by simp at hlen; omega
      have hu_rep : u = List.replicate m x := by
        have := (leadRun_eq_length_iff x u).mp hfull
        rwa [hu_len] at this
      have hlw : (leftWord s).1 = List.replicate (2 * (m + 1)) x := by
        change reflectLeft (s.1.take (m + 1)) = List.replicate (2 * (m + 1)) x
        rw [htake, hu_rep, ← List.replicate_succ, reflectLeft_replicate]
      cases x
      · left; exact hlw
      · right; exact hlw
    · right
      have hlw_run : leadRun x u ≤ leadRun x (u ++ u.reverse) := leadRun_append_ge x u u.reverse
      have hfull_run : leadRun x ((leftWord s).1) = leadRun x (u ++ u.reverse) + 2 := by
        change leadRun x (reflectLeft (s.1.take (m + 1))) = _
        rw [htake]
        simp [reflectLeft, leadRun]
      rw [leadRun_take, hfull_run, hru]
      omega

private lemma exists_iterate_leftWord_terminal {n : ℕ} (hn : 0 < n) (s : Word n) :
    ∃ k : ℕ, terminal (leftWord^[k] s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlen : (s.1.take (m + 1)).length = m + 1 := by
    rw [List.length_take, s.2, Nat.min_eq_left (by omega)]
  cases htake : s.1.take (m + 1) with
  | nil => rw [htake] at hlen; simp at hlen
  | cons b u =>
    have haux : ∀ d : ℕ, ∀ t : Word (m + 1), 1 ≤ leadRun b (t.1.take (m + 1)) →
        (m + 1) - leadRun b (t.1.take (m + 1)) ≤ d → ∃ k : ℕ, terminal (leftWord^[k] t) := by
      intro d
      induction d with
      | zero =>
        intro t ht1 htd
        have htl : (t.1.take (m + 1)).length = m + 1 := by
          rw [List.length_take, t.2, Nat.min_eq_left (by omega)]
        have hltlen : leadRun b (t.1.take (m + 1)) ≤ m + 1 := by
          have := leadRun_le_length b (t.1.take (m + 1))
          omega
        have heq : leadRun b (t.1.take (m + 1)) = m + 1 := by omega
        have ht_rep : t.1.take (m + 1) = List.replicate (m + 1) b := by
          have := (leadRun_eq_length_iff b (t.1.take (m + 1))).mp (by rw [htl, heq])
          rwa [htl] at this
        refine ⟨1, ?_⟩
        have hlw : (leftWord t).1 = List.replicate (2 * (m + 1)) b := by
          change reflectLeft (t.1.take (m + 1)) = List.replicate (2 * (m + 1)) b
          rw [ht_rep, reflectLeft_replicate]
        cases b
        · left; exact hlw
        · right; exact hlw
      | succ d ih =>
        intro t ht1 htd
        rcases leftWord_leadRun hn t b ht1 with hterm | hinc
        · exact ⟨1, by simpa using hterm⟩
        · change min (leadRun b (t.1.take (m + 1)) + 1) (m + 1) ≤
            leadRun b ((leftWord t).1.take (m + 1)) at hinc
          have h1 : 1 ≤ leadRun b ((leftWord t).1.take (m + 1)) := by omega
          have h2 : (m + 1) - leadRun b ((leftWord t).1.take (m + 1)) ≤ d := by omega
          rcases ih (leftWord t) h1 h2 with ⟨k, hk⟩
          exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    have h1 : 1 ≤ leadRun b (s.1.take (m + 1)) := by rw [htake]; simp [leadRun]
    exact haux (m + 1) s h1 (by omega)

private lemma dirMatrix_mulVec_apply {n : ℕ} (v : Word n → ℚ) (s : Word n) :
    (dirMatrix n *ᵥ v) s =
      if terminal s then v s else v s - (v (leftWord s) + v (rightWord s)) / 2 := by
  simp only [Matrix.mulVec, dotProduct, dirMatrix, Matrix.of_apply, dirichlet]
  by_cases hs : terminal s
  · simp [hs, ite_mul, one_mul, zero_mul]
  · simp only [hs, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    congr 1
    have hterm : ∀ t : Word n,
        ((if leftWord s = t then (1 : ℚ) else 0) + (if rightWord s = t then 1 else 0)) / 2 * v t =
          (if leftWord s = t then v t else 0) * (2 : ℚ)⁻¹ + (if rightWord s = t then v t else 0) * (2 : ℚ)⁻¹ := by
      intro t
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

private lemma dirMatrix_mulVec_nonneg_imp_nonneg {n : ℕ} (hn : 0 < n) (v : Word n → ℚ)
    (hv : ∀ s, 0 ≤ (dirMatrix n *ᵥ v) s) : ∀ s, 0 ≤ v s := by
  have hne : (Finset.univ : Finset (Word n)).Nonempty :=
    ⟨allConst n false, Finset.mem_univ _⟩
  obtain ⟨s₀, _, hs₀_min⟩ := Finset.exists_min_image Finset.univ v hne
  by_contra hneg
  push Not at hneg
  obtain ⟨s₁, hs₁⟩ := hneg
  have hm_neg : v s₀ < 0 := lt_of_le_of_lt (hs₀_min s₁ (Finset.mem_univ _)) hs₁
  have hiter : ∀ k : ℕ, v (leftWord^[k] s₀) = v s₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set s := leftWord^[k] s₀
      have hvs := hv s
      rw [dirMatrix_mulVec_apply] at hvs
      by_cases ht : terminal s
      · rw [if_pos ht, ih] at hvs
        linarith
      · rw [if_neg ht, ih] at hvs
        have hl : v s₀ ≤ v (leftWord s) := hs₀_min (leftWord s) (Finset.mem_univ _)
        have hr : v s₀ ≤ v (rightWord s) := hs₀_min (rightWord s) (Finset.mem_univ _)
        linarith
  obtain ⟨k, hk⟩ := exists_iterate_leftWord_terminal hn s₀
  have hvk := hv (leftWord^[k] s₀)
  rw [dirMatrix_mulVec_apply, if_pos hk, hiter k] at hvk
  linarith

private lemma dirMatrix_isUnit_det {n : ℕ} (hn : 0 < n) : IsUnit (dirMatrix n).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ h
  have h0 : dirMatrix n *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hge : ∀ s, 0 ≤ (v₁ - v₂) s :=
    dirMatrix_mulVec_nonneg_imp_nonneg hn (v₁ - v₂) (fun s => by rw [h0]; exact le_rfl)
  have hle : ∀ s, 0 ≤ (v₂ - v₁) s := by
    apply dirMatrix_mulVec_nonneg_imp_nonneg hn (v₂ - v₁)
    intro s
    have : dirMatrix n *ᵥ (v₂ - v₁) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    rw [this]
    exact le_rfl
  ext s
  have h1 := hge s
  have h2 := hle s
  simp only [Pi.sub_apply] at h1 h2
  linarith

private lemma dirMatrix_mul_greenMatrix {n : ℕ} (hn : 0 < n) :
    dirMatrix n * greenMatrix n = 1 :=
  Matrix.mul_nonsing_inv (dirMatrix n) (dirMatrix_isUnit_det hn)

private lemma greenMatrix_mul_dirMatrix {n : ℕ} (hn : 0 < n) :
    greenMatrix n * dirMatrix n = 1 :=
  Matrix.nonsing_inv_mul (dirMatrix n) (dirMatrix_isUnit_det hn)

private lemma greenMatrix_nonneg {n : ℕ} (hn : 0 < n) (s t : Word n) :
    0 ≤ greenMatrix n s t := by
  let v : Word n → ℚ := fun x => greenMatrix n x t
  have hv : ∀ x, 0 ≤ (dirMatrix n *ᵥ v) x := by
    intro x
    have hmul : (dirMatrix n *ᵥ v) x = (dirMatrix n * greenMatrix n) x t := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, v]
    rw [hmul, dirMatrix_mul_greenMatrix hn, Matrix.one_apply]
    split_ifs <;> norm_num
  exact dirMatrix_mulVec_nonneg_imp_nonneg hn v hv s

private lemma weight_nonneg {n : ℕ} (hn : 0 < n) (s : Word n) : 0 ≤ weight n s := by
  unfold weight
  split_ifs
  · exact le_rfl
  · have := greenMatrix_nonneg hn (alternating n) s
    linarith

private lemma count_reflectLeft (u : List Bool) :
    (reflectLeft u).count true = 2 * u.count true := by
  cases u with
  | nil => simp [reflectLeft]
  | cons b xs =>
    simp only [reflectLeft, List.count_cons, List.count_append, List.count_reverse]
    cases b <;> simp <;> omega

private lemma count_leftWord_add_rightWord {n : ℕ} (s : Word n) :
    (leftWord s).1.count true + (rightWord s).1.count true = 2 * s.1.count true := by
  have h1 : (leftWord s).1.count true = 2 * (s.1.take n).count true :=
    count_reflectLeft (s.1.take n)
  have h2 : (rightWord s).1.count true = 2 * (s.1.drop n).count true := by
    simp only [rightWord, List.count_append, List.count_reverse]
    omega
  have h3 : (s.1.take n).count true + (s.1.drop n).count true = s.1.count true := by
    rw [← List.count_append, List.take_append_drop]
  omega

private lemma count_alternating (n : ℕ) : (alternating n).1.count true = n := by
  unfold alternating
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.count_append] at ih ⊢
    rw [ih]
    simp
    omega

private lemma greenMatrix_alt_terminals {n : ℕ} (hn : 0 < n) :
    greenMatrix n (alternating n) (allConst n false) = 1 / 2 ∧
      greenMatrix n (alternating n) (allConst n true) = 1 / 2 := by
  have hne := allConst_ne hn
  have hinv := greenMatrix_mul_dirMatrix hn
  have h_one : greenMatrix n (alternating n) (allConst n false) +
      greenMatrix n (alternating n) (allConst n true) = 1 := by
    let v : Word n → ℚ := fun _ => 1
    have hdv : ∀ s, (dirMatrix n *ᵥ v) s =
        if s = allConst n false ∨ s = allConst n true then 1 else 0 := by
      intro s
      rw [dirMatrix_mulVec_apply]
      by_cases ht : terminal s
      · rw [if_pos ht, if_pos ((terminal_iff s).mp ht)]
      · rw [if_neg ht, if_neg (mt (terminal_iff s).mpr ht)]
        norm_num [v]
    have h1 : (greenMatrix n *ᵥ (dirMatrix n *ᵥ v)) (alternating n) = v (alternating n) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have h2 : ∑ t : Word n, greenMatrix n (alternating n) t * (dirMatrix n *ᵥ v) t = 1 := by
      simpa [Matrix.mulVec, dotProduct, v] using h1
    have hpair : ∀ t : Word n,
        greenMatrix n (alternating n) t * (dirMatrix n *ᵥ v) t =
        (if t = allConst n false then greenMatrix n (alternating n) t else 0) +
        (if t = allConst n true then greenMatrix n (alternating n) t else 0) := by
      intro t
      rw [hdv t]
      by_cases hf : t = allConst n false
      · subst hf; simp [hne]
      · by_cases ht : t = allConst n true
        · subst ht; simp [hf]
        · simp [hf, ht]
    simp_rw [hpair] at h2
    rw [Finset.sum_add_distrib] at h2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    exact h2
  have h_cnt : greenMatrix n (alternating n) (allConst n true) = 1 / 2 := by
    let v : Word n → ℚ := fun s => (s.1.count true : ℚ)
    have hdv : ∀ s, (dirMatrix n *ᵥ v) s =
        if s = allConst n true then (2 * n : ℚ) else 0 := by
      intro s
      rw [dirMatrix_mulVec_apply]
      by_cases ht : s = allConst n true
      · subst ht
        have hterm : terminal (allConst n true) := (terminal_iff _).mpr (Or.inr rfl)
        rw [if_pos hterm, if_pos rfl]
        simp [v, allConst]
      · by_cases hf : s = allConst n false
        · subst hf
          have hterm : terminal (allConst n false) := (terminal_iff _).mpr (Or.inl rfl)
          rw [if_pos hterm, if_neg ht]
          simp [v, allConst, List.count_replicate]
        · have hnot : ¬ terminal s := by rw [terminal_iff]; tauto
          rw [if_neg hnot, if_neg ht]
          have hcnt : (v (leftWord s) + v (rightWord s)) = 2 * v s := by
            simp only [v]
            exact_mod_cast count_leftWord_add_rightWord s
          linarith
    have h1 : (greenMatrix n *ᵥ (dirMatrix n *ᵥ v)) (alternating n) = v (alternating n) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have h2 : ∑ t : Word n, greenMatrix n (alternating n) t * (dirMatrix n *ᵥ v) t = (n : ℚ) := by
      have halt : v (alternating n) = (n : ℚ) := by simp [v, count_alternating]
      rw [← halt]
      simpa [Matrix.mulVec, dotProduct] using h1
    have hsum : ∑ t : Word n, greenMatrix n (alternating n) t * (dirMatrix n *ᵥ v) t =
        greenMatrix n (alternating n) (allConst n true) * (2 * n : ℚ) := by
      rw [Finset.sum_eq_single (allConst n true)]
      · simp [hdv]
      · intro t _ ht; simp [hdv t, ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at h2
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp at h2 ⊢
    linarith
  exact ⟨by linarith, h_cnt⟩

private lemma dilate_isHermitian {m k : ℕ} (A : Rect m k) : (dilate A)ᴴ = dilate A := by
  simp [dilate, Matrix.fromBlocks_conjTranspose]

private lemma evalWord_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (u v : List Bool) :
    evalWord X Y (u ++ v) = evalWord X Y u * evalWord X Y v := by
  simp [evalWord]

private lemma evalWord_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (u : List Bool) :
    (evalWord X Y u)ᴴ = evalWord X Y u.reverse := by
  induction u with
  | nil => simp [evalWord]
  | cons b xs ih =>
    have hcons : evalWord X Y (b :: xs) = (if b then Y else X) * evalWord X Y xs := by
      simp [evalWord]
    rw [hcons, Matrix.conjTranspose_mul, ih, List.reverse_cons, evalWord_append]
    congr 1
    cases b <;> simp [evalWord, hX, hY]

private lemma trace_conjTranspose_re {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (Mᴴ).trace.re = M.trace.re := by
  rw [Matrix.trace_conjTranspose]
  simp

private lemma frobSq_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ frobSq M := by
  unfold frobSq
  have hre : (M * Mᴴ).trace.re = ∑ i : ι, ∑ j : ι, (M i j * star (M i j)).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change Complex.reAddGroupHom (∑ i : ι, ∑ j : ι, M i j * star (M i j)) = _
    simp only [map_sum]
    rfl
  rw [hre]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (M i j * star (M i j)).re = (M i j).re ^ 2 + (M i j).im ^ 2 := by
    simp [Complex.mul_re]
    ring
  rw [h]
  positivity

private lemma frobSq_diff_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) (s : Word n) :
    frobSq (evalWord X Y (s.1.take n) - (evalWord X Y (s.1.drop n))ᴴ) =
      (evalWord X Y (leftWord s).1).trace.re + (evalWord X Y (rightWord s).1).trace.re -
        2 * (evalWord X Y s.1).trace.re := by
  set U := evalWord X Y (s.1.take n)
  set V := evalWord X Y (s.1.drop n)
  have h1 : (U - Vᴴ) * (U - Vᴴ)ᴴ = U * Uᴴ + Vᴴ * V - U * V - Vᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    noncomm_ring
  have htr : ((U - Vᴴ) * (U - Vᴴ)ᴴ).trace.re =
      (U * Uᴴ).trace.re + (Vᴴ * V).trace.re - 2 * (U * V).trace.re := by
    rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
    have hvu : (Vᴴ * Uᴴ).trace.re = (U * V).trace.re := by
      have : Vᴴ * Uᴴ = (U * V)ᴴ := (Matrix.conjTranspose_mul U V).symm
      rw [this, trace_conjTranspose_re]
    simp only [Complex.sub_re, Complex.add_re, hvu]
    ring
  unfold frobSq
  rw [htr]
  have hUV : U * V = evalWord X Y s.1 := by
    rw [← evalWord_append, List.take_append_drop]
  have hVV : Vᴴ * V = evalWord X Y (rightWord s).1 := by
    simp only [V, rightWord]
    rw [evalWord_conjTranspose hX hY, ← evalWord_append]
  have hUU : (U * Uᴴ).trace = (evalWord X Y (leftWord s).1).trace := by
    simp only [U, leftWord]
    cases htake : s.1.take n with
    | nil => simp [evalWord, reflectLeft]
    | cons b xs =>
      simp only [reflectLeft]
      set M : Matrix ι ι ℂ := if b then Y else X
      have hM : Mᴴ = M := by cases b <;> simp [M, hX, hY]
      set W := evalWord X Y xs
      have hU_eq : evalWord X Y (b :: xs) = M * W := by simp [evalWord, M, W]
      have hL_eq : evalWord X Y (b :: b :: (xs ++ xs.reverse)) = M * M * (W * Wᴴ) := by
        rw [evalWord_conjTranspose hX hY]
        simp [evalWord, M, W, Matrix.mul_assoc]
      rw [hU_eq, hL_eq, Matrix.conjTranspose_mul, hM]
      calc (M * W * (Wᴴ * M)).trace
          = (M * (W * Wᴴ) * M).trace := by simp [Matrix.mul_assoc]
        _ = (M * (M * (W * Wᴴ))).trace := Matrix.trace_mul_comm _ M
        _ = (M * M * (W * Wᴴ)).trace := by simp [Matrix.mul_assoc]
  rw [hUV, hVV, hUU]

private lemma dilate_mul_dilate {m k : ℕ} (A B : Rect m k) :
    dilate A * dilate B = Matrix.fromBlocks (A * Bᴴ) 0 0 (Aᴴ * B) := by
  unfold dilate
  rw [Matrix.fromBlocks_multiply]
  simp

private lemma fromBlocks_diag_pow {m k : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) :
    (Matrix.fromBlocks P 0 0 Q) ^ n = Matrix.fromBlocks (P ^ n) 0 0 (Q ^ n) := by
  induction n with
  | zero =>
    simp [Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]
    simp

private lemma fromBlocks_trace {m k : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin k) (Fin k) ℂ) :
    (Matrix.fromBlocks P 0 0 Q).trace = P.trace + Q.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]

private lemma evalWord_replicate_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (n : ℕ) :
    evalWord X Y (alternating n).1 = (X * Y) ^ n := by
  unfold alternating
  induction n with
  | zero => simp [evalWord]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, evalWord_append] at ih ⊢
    rw [ih, pow_succ']
    simp [evalWord]

private lemma evalWord_replicate_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (b : Bool) (n : ℕ) :
    evalWord X Y (allConst n b).1 = ((if b then Y else X) ^ 2) ^ n := by
  simp only [evalWord, allConst, List.map_replicate, List.prod_replicate, pow_mul]

private lemma mul_pow_shift {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin m) ℂ) (n : ℕ) :
    A * (B * A) ^ n = (A * B) ^ n * A := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A * (B * A) ^ (n + 1)
        = A * ((B * A) * (B * A) ^ n) := by rw [pow_succ']
      _ = (A * B) * (A * (B * A) ^ n) := by simp [Matrix.mul_assoc]
      _ = (A * B) * ((A * B) ^ n * A) := by rw [ih]
      _ = (A * B) ^ (n + 1) * A := by rw [← Matrix.mul_assoc, ← pow_succ']

private lemma trace_pow_mul_comm {m k : ℕ} {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin m) ℂ) :
    ((B * A) ^ n).trace = ((A * B) ^ n).trace := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  calc ((B * A) ^ (r + 1)).trace
      = (B * (A * (B * A) ^ r)).trace := by rw [pow_succ', Matrix.mul_assoc]
    _ = (A * (B * A) ^ r * B).trace := Matrix.trace_mul_comm B _
    _ = ((A * B) ^ r * A * B).trace := by rw [mul_pow_shift]
    _ = ((A * B) ^ (r + 1)).trace := by rw [Matrix.mul_assoc, ← pow_succ]

private lemma trace_dilate_allFalse {m k n : ℕ} (hn : 0 < n) (A B : Rect m k) :
    (evalWord (dilate A) (dilate B) (allConst n false).1).trace.re =
      2 * ((A * Aᴴ) ^ n).trace.re := by
  rw [evalWord_replicate_two_mul]
  simp only [Bool.false_eq_true, ↓reduceIte, sq, dilate_mul_dilate, fromBlocks_diag_pow,
    fromBlocks_trace, Complex.add_re, trace_pow_mul_comm hn A Aᴴ]
  ring

private lemma trace_dilate_allTrue {m k n : ℕ} (hn : 0 < n) (A B : Rect m k) :
    (evalWord (dilate A) (dilate B) (allConst n true).1).trace.re =
      2 * ((B * Bᴴ) ^ n).trace.re := by
  rw [evalWord_replicate_two_mul]
  simp only [↓reduceIte, sq, dilate_mul_dilate, fromBlocks_diag_pow,
    fromBlocks_trace, Complex.add_re, trace_pow_mul_comm hn B Bᴴ]
  ring

private lemma trace_dilate_alternating {m k n : ℕ} (hn : 0 < n) (A B : Rect m k) :
    (evalWord (dilate A) (dilate B) (alternating n).1).trace.re =
      2 * ((A * Bᴴ) ^ n).trace.re := by
  rw [evalWord_replicate_pair, dilate_mul_dilate, fromBlocks_diag_pow,
    fromBlocks_trace, Complex.add_re]
  have h1 : ((Aᴴ * B) ^ n).trace.re = ((A * Bᴴ) ^ n).trace.re := by
    rw [trace_pow_mul_comm hn B Aᴴ]
    have hconj : ((A * Bᴴ) ^ n)ᴴ = (B * Aᴴ) ^ n := by
      rw [Matrix.conjTranspose_pow, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hconj, trace_conjTranspose_re]
  rw [h1]
  ring

private lemma sos_identity {n m k : ℕ} (hn : 0 < n) (A B : Rect m k) :
    ((A * Aᴴ) ^ n).trace.re + ((B * Bᴴ) ^ n).trace.re - 2 * ((A * Bᴴ) ^ n).trace.re =
      ∑ s : Word n, (weight n s : ℝ) * frobSq
        (evalWord (dilate A) (dilate B) (s.1.take n) - (evalWord (dilate A) (dilate B) (s.1.drop n))ᴴ) := by
  let X := dilate A
  let Y := dilate B
  have hX : Xᴴ = X := dilate_isHermitian A
  have hY : Yᴴ = Y := dilate_isHermitian B
  let τ : Word n → ℝ := fun s => (evalWord X Y s.1).trace.re
  let f : Word n → ℝ := fun s =>
    frobSq (evalWord X Y (s.1.take n) - (evalWord X Y (s.1.drop n))ᴴ)
  let DR : Matrix (Word n) (Word n) ℝ := (dirMatrix n).map (Rat.cast : ℚ → ℝ)
  let GR : Matrix (Word n) (Word n) ℝ := (greenMatrix n).map (Rat.cast : ℚ → ℝ)
  have hGD : GR * DR = 1 := by
    ext s t
    simp only [GR, DR, Matrix.mul_apply, Matrix.map_apply]
    have hcast : ∑ x : Word n, (greenMatrix n s x : ℝ) * (dirMatrix n x t : ℝ) =
        ((∑ x : Word n, greenMatrix n s x * dirMatrix n x t : ℚ) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    have hq : ∑ x : Word n, greenMatrix n s x * dirMatrix n x t = (1 : Matrix (Word n) (Word n) ℚ) s t := by
      rw [← Matrix.mul_apply, greenMatrix_mul_dirMatrix hn]
    rw [hq, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hDτ : ∀ s : Word n, (DR *ᵥ τ) s =
      if terminal s then τ s else -(f s) / 2 := by
    intro s
    have hDR : (DR *ᵥ τ) s =
        if terminal s then τ s else τ s - (τ (leftWord s) + τ (rightWord s)) / 2 := by
      simp only [Matrix.mulVec, dotProduct, DR, Matrix.map_apply, dirMatrix, Matrix.of_apply,
        dirichlet]
      by_cases hs : terminal s
      · have hterm : ∀ t : Word n,
            ((((if s = t then (1 : ℚ) else 0) - if terminal s then 0 else
              ((if leftWord s = t then 1 else 0) + (if rightWord s = t then 1 else 0)) / 2) : ℚ) : ℝ) * τ t =
            if s = t then τ t else 0 := by
          intro t
          simp only [hs, ↓reduceIte, sub_zero]
          split_ifs <;> simp
        simp_rw [hterm]
        simp [hs]
      · have hterm : ∀ t : Word n,
            ((((if s = t then (1 : ℚ) else 0) - if terminal s then 0 else
              ((if leftWord s = t then 1 else 0) + (if rightWord s = t then 1 else 0)) / 2) : ℚ) : ℝ) * τ t =
            (if s = t then τ t else 0) -
              ((if leftWord s = t then τ t else 0) * (2 : ℝ)⁻¹ + (if rightWord s = t then τ t else 0) * (2 : ℝ)⁻¹) := by
          intro t
          simp only [hs, ↓reduceIte]
          split_ifs <;> norm_num <;> ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [hs, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
        ring
    rw [hDR]
    by_cases hs : terminal s
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hf := frobSq_diff_eq hX hY s
      change f s = τ (leftWord s) + τ (rightWord s) - 2 * τ s at hf
      linarith
  have hrec : τ (alternating n) = ∑ s : Word n, GR (alternating n) s * (DR *ᵥ τ) s := by
    have h1 : (GR *ᵥ (DR *ᵥ τ)) (alternating n) = τ (alternating n) := by
      rw [Matrix.mulVec_mulVec, hGD, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using h1.symm
  have hsplit : ∀ s : Word n,
      GR (alternating n) s * (DR *ᵥ τ) s =
        (if s = allConst n false then GR (alternating n) s * τ s else 0) +
        (if s = allConst n true then GR (alternating n) s * τ s else 0) -
        (weight n s : ℝ) * f s := by
    intro s
    rw [hDτ s]
    have hne := allConst_ne hn
    by_cases hf : s = allConst n false
    · subst hf
      have ht : terminal (allConst n false) := (terminal_iff _).mpr (Or.inl rfl)
      simp [ht, hne, weight]
    · by_cases ht' : s = allConst n true
      · subst ht'
        have ht : terminal (allConst n true) := (terminal_iff _).mpr (Or.inr rfl)
        simp [ht, hf, weight]
      · have hnt : ¬ terminal s := by rw [terminal_iff]; tauto
        simp only [hnt, ↓reduceIte, hf, ht', zero_add, zero_sub, weight, Rat.cast_div,
          Rat.cast_ofNat, GR, Matrix.map_apply]
        ring
  rw [Finset.sum_congr rfl fun s _ => hsplit s, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hrec
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrec
  obtain ⟨hGF, hGT⟩ := greenMatrix_alt_terminals hn
  have hGRF : GR (alternating n) (allConst n false) = 1 / 2 := by
    simp [GR, hGF]
  have hGRT : GR (alternating n) (allConst n true) = 1 / 2 := by
    simp [GR, hGT]
  rw [hGRF, hGRT] at hrec
  have hτF : τ (allConst n false) = 2 * ((A * Aᴴ) ^ n).trace.re := trace_dilate_allFalse hn A B
  have hτT : τ (allConst n true) = 2 * ((B * Bᴴ) ^ n).trace.re := trace_dilate_allTrue hn A B
  have hτA : τ (alternating n) = 2 * ((A * Bᴴ) ^ n).trace.re := trace_dilate_alternating hn A B
  rw [hτF, hτT, hτA] at hrec
  linarith

theorem main_proof : ∀ (n : ℕ), 0 < n → (∀ s : Word n, 0 ≤ weight n s) ∧
    ∀ (m k : ℕ) (A B : Rect m k),
      ((A * Aᴴ) ^ n).trace.re + ((B * Bᴴ) ^ n).trace.re - 2 * ((A * Bᴴ) ^ n).trace.re =
        ∑ s : Word n, (weight n s : ℝ) * frobSq
          (evalWord (dilate A) (dilate B) (s.1.take n) - (evalWord (dilate A) (dilate B) (s.1.drop n))ᴴ) ∧
      2 * ((A * Bᴴ) ^ n).trace.re ≤ ((A * Aᴴ) ^ n).trace.re + ((B * Bᴴ) ^ n).trace.re := by
  intro n hn
  refine ⟨weight_nonneg hn, fun m k A B => ?_⟩
  have hid := sos_identity hn A B
  refine ⟨hid, ?_⟩
  have hsum_nonneg : 0 ≤ ∑ s : Word n, (weight n s : ℝ) * frobSq
      (evalWord (dilate A) (dilate B) (s.1.take n) - (evalWord (dilate A) (dilate B) (s.1.drop n))ᴴ) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (frobSq_nonneg _)
    exact_mod_cast weight_nonneg hn s
  linarith

end MO314826Proof

theorem OMA.solution : type_of% @OMA.S_mo_314826.main := MO314826Proof.main_proof
