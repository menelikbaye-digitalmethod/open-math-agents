import OMAStatements.S_mo_495930

namespace OMA_mo_495930

open OMA.S_mo_495930

private noncomputable def clamp01 (u : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 u), le_max_left 0 _, max_le (by norm_num) (min_le_left 1 u)⟩

private lemma clamp01_continuous : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clamp01_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    clamp01 u = ⟨u, hu⟩ := by
  ext
  simp [clamp01, min_eq_right hu.2, max_eq_right hu.1]

-- Recursive k-th forward difference
private def fwdDiff (f : ℝ → ℝ) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, u => f u
  | k + 1, u => fwdDiff f h k (u + h) - fwdDiff f h k u

private lemma fwdDiff_continuous {f : ℝ → ℝ} (hf : Continuous f) (h : ℝ) :
    ∀ k, Continuous (fwdDiff f h k)
  | 0 => hf
  | k + 1 => ((fwdDiff_continuous hf h k).comp (continuous_id.add continuous_const)).sub
      (fwdDiff_continuous hf h k)

private lemma fwdDiff_sub (f g : ℝ → ℝ) (h : ℝ) :
    ∀ k u, fwdDiff (fun x => f x - g x) h k u = fwdDiff f h k u - fwdDiff g h k u
  | 0, _ => rfl
  | k + 1, u => by
    simp only [fwdDiff, fwdDiff_sub f g h k]
    ring

private lemma fwdDiff_const_mul (c : ℝ) (f : ℝ → ℝ) (h : ℝ) :
    ∀ k u, fwdDiff (fun x => c * f x) h k u = c * fwdDiff f h k u
  | 0, _ => rfl
  | k + 1, u => by
    simp only [fwdDiff, fwdDiff_const_mul c f h k]
    ring

private lemma fwdDiff_add (f g : ℝ → ℝ) (h : ℝ) :
    ∀ k u, fwdDiff (fun x => f x + g x) h k u = fwdDiff f h k u + fwdDiff g h k u
  | 0, _ => rfl
  | k + 1, u => by
    simp only [fwdDiff, fwdDiff_add f g h k]
    ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ℝ) :
    ∀ k u, fwdDiff (fun x => ∑ i ∈ s, f i x) h k u = ∑ i ∈ s, fwdDiff (f i) h k u
  | 0, _ => rfl
  | k + 1, u => by
    simp only [fwdDiff, fwdDiff_sum s f h k, Finset.sum_sub_distrib]

-- Falling factorial polynomial: prod_{i < r} (X - i * h)
private noncomputable def fallPoly (h : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | r + 1 => fallPoly h r * (Polynomial.X - Polynomial.C ((r : ℝ) * h))

private lemma fallPoly_eval_succ (h : ℝ) (r : ℕ) (u : ℝ) :
    (fallPoly h r).eval (u + h) - (fallPoly h r).eval u =
      match r with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℝ) * h * (fallPoly h m).eval u := by
  induction r with
  | zero => simp [fallPoly]
  | succ m ih =>
    simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    cases m with
    | zero => simp [fallPoly]
    | succ m' =>
      have hsub : (fallPoly h (m' + 1)).eval (u + h) =
          (fallPoly h (m' + 1)).eval u + ((m' + 1 : ℕ) : ℝ) * h * (fallPoly h m').eval u := by
        linarith [ih]
      rw [hsub]
      simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      ring

private lemma fwdDiff_fallPoly (h : ℝ) :
    ∀ k r u, fwdDiff (fun x => (fallPoly h r).eval x) h k u =
      if k ≤ r then ((Nat.descFactorial r k : ℕ) : ℝ) * h ^ k * (fallPoly h (r - k)).eval u else 0 := by
  intro k
  induction k with
  | zero => intro r u; simp [fwdDiff]
  | succ k ih =>
    intro r u
    unfold fwdDiff
    rw [ih r (u + h), ih r u]
    by_cases hkr : k + 1 ≤ r
    · have hkr' : k ≤ r := by omega
      simp only [hkr, hkr', ↓reduceIte]
      have hpos : r - k = (r - (k + 1)) + 1 := by omega
      rw [hpos, ← mul_sub, fallPoly_eval_succ]
      dsimp only
      have hdesc : ((Nat.descFactorial r (k + 1) : ℕ) : ℝ) =
          ((r - k : ℕ) : ℝ) * ((Nat.descFactorial r k : ℕ) : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul]
      have h1 : (((r - (k + 1) : ℕ) + 1 : ℕ) : ℝ) = ((r - k : ℕ) : ℝ) := by
        exact_mod_cast hpos.symm
      rw [hdesc, h1, pow_succ]
      ring
    · by_cases hkr' : k ≤ r
      · have heq : r = k := by omega
        subst heq
        simp only [hkr, hkr', ↓reduceIte, Nat.sub_self, fallPoly, Polynomial.eval_one, sub_self]
      · simp [hkr, hkr']

private lemma fallPoly_eval_zero (h : ℝ) (r : ℕ) :
    (fallPoly h r).eval 0 = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [fallPoly]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    induction r with
    | zero => simp [fallPoly]
    | succ r ih =>
      change (fallPoly h (r + 1) * (Polynomial.X - Polynomial.C (((r + 1 : ℕ) : ℝ) * h))).eval 0 = 0
      rw [Polynomial.eval_mul, ih, zero_mul]

private lemma fallPoly_natDegree_le (h : ℝ) : ∀ r, (fallPoly h r).natDegree ≤ r
  | 0 => by simp [fallPoly]
  | r + 1 => by
    unfold fallPoly
    calc (fallPoly h r * (Polynomial.X - Polynomial.C ((r : ℝ) * h))).natDegree
        ≤ (fallPoly h r).natDegree + (Polynomial.X - Polynomial.C ((r : ℝ) * h)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ r + 1 := by
          have := fallPoly_natDegree_le h r
          have h1 : (Polynomial.X - Polynomial.C ((r : ℝ) * h)).natDegree ≤ 1 := by
            compute_degree!
          omega

-- Newton interpolating polynomial of degree < k matching fwdDiff f h r 0 for r < k
private noncomputable def newtonPoly (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range k,
    Polynomial.C (fwdDiff f h r 0 / ((r.factorial : ℝ) * h ^ r)) * fallPoly h r

private lemma newtonPoly_natDegree_lt (f : ℝ → ℝ) (h : ℝ) {k : ℕ} (hk : 0 < k) :
    (newtonPoly f h k).natDegree < k := by
  unfold newtonPoly
  have haux : ∀ s : Finset ℕ, (∀ r ∈ s, r < k) →
      (∑ r ∈ s, Polynomial.C (fwdDiff f h r 0 / ((r.factorial : ℝ) * h ^ r)) * fallPoly h r).natDegree < k := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [hk]
    | @insert a s ha ih =>
      intro hlt
      rw [Finset.sum_insert ha]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      refine max_lt ?_ (ih fun r hr => hlt r (Finset.mem_insert_of_mem hr))
      calc (Polynomial.C _ * fallPoly h a).natDegree
          ≤ (Polynomial.C _).natDegree + (fallPoly h a).natDegree := Polynomial.natDegree_mul_le
        _ = (fallPoly h a).natDegree := by simp
        _ ≤ a := fallPoly_natDegree_le h a
        _ < k := hlt a (Finset.mem_insert_self a s)
  exact haux (Finset.range k) fun r hr => Finset.mem_range.mp hr

private lemma fwdDiff_newtonPoly_zero (f : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (k r : ℕ) (hr : r < k) :
    fwdDiff (fun x => (newtonPoly f h k).eval x) h r 0 = fwdDiff f h r 0 := by
  have heval : (fun x => (newtonPoly f h k).eval x) =
      fun x => ∑ j ∈ Finset.range k,
        (fwdDiff f h j 0 / ((j.factorial : ℝ) * h ^ j)) * (fallPoly h j).eval x := by
    funext x
    simp [newtonPoly, Polynomial.eval_finset_sum]
  rw [heval, fwdDiff_sum]
  rw [Finset.sum_eq_single r]
  · rw [fwdDiff_const_mul, fwdDiff_fallPoly, if_pos (le_refl r), Nat.sub_self, fallPoly_eval_zero,
      if_pos rfl, mul_one, Nat.descFactorial_self]
    have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hpow : h ^ r ≠ 0 := pow_ne_zero r hh
    field_simp [hfac, hpow]
  · intro j _ hjr
    rw [fwdDiff_const_mul, fwdDiff_fallPoly]
    split_ifs with hle
    · rw [fallPoly_eval_zero, if_neg (by omega)]; ring
    · ring
  · intro hm; exact absurd (Finset.mem_range.mpr hr) hm

private lemma fwdDiff_newtonPoly_top (f : ℝ → ℝ) (h : ℝ) (k : ℕ) (u : ℝ) :
    fwdDiff (fun x => (newtonPoly f h k).eval x) h k u = 0 := by
  have heval : (fun x => (newtonPoly f h k).eval x) =
      fun x => ∑ j ∈ Finset.range k,
        (fwdDiff f h j 0 / ((j.factorial : ℝ) * h ^ j)) * (fallPoly h j).eval x := by
    funext x
    simp [newtonPoly, Polynomial.eval_finset_sum]
  rw [heval, fwdDiff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [fwdDiff_const_mul, fwdDiff_fallPoly, if_neg (by omega), mul_zero]

private lemma zero_on_grid_of_fwdDiff_zero {g : ℝ → ℝ} {h : ℝ} {k N : ℕ}
    (hinit : ∀ r < k, fwdDiff g h r 0 = 0)
    (htop : ∀ j, j + k ≤ N → fwdDiff g h k ((j : ℝ) * h) = 0) :
    ∀ r ≤ k, ∀ j, j + r ≤ N → fwdDiff g h r ((j : ℝ) * h) = 0 := by
  -- Reverse induction on r from k down to 0
  intro r hr
  obtain ⟨d, hd⟩ : ∃ d, r + d = k := ⟨k - r, by omega⟩
  induction d generalizing r with
  | zero =>
    have hrk : r = k := by omega
    subst hrk; exact htop
  | succ d ih =>
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact hinit r (by omega)
    | succ j ihj =>
      have h1 := ih (r + 1) (by omega) (by omega) j (by omega)
      unfold fwdDiff at h1
      have hshift : (j : ℝ) * h + h = ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [hshift] at h1
      have h0 := ihj (by omega)
      linarith

private lemma exists_nonzero_fwdDiff {φ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hcont : Continuous φ) (hnp : NonPolynomial φ) (k : ℕ) (hk : 0 < k) :
    ∃ δ : ℝ, 0 < δ ∧ (k : ℝ) * δ < 1 ∧ ∃ a : ℝ, 0 < a ∧ a + (k : ℝ) * δ < 1 ∧
      fwdDiff (fun u => φ (clamp01 u)) δ k a ≠ 0 := by
  let f : ℝ → ℝ := fun u => φ (clamp01 u)
  have hf_cont : Continuous f := hcont.comp clamp01_continuous
  by_contra hnone
  push Not at hnone
  -- First show fwdDiff f δ k a = 0 for ALL δ > 0 and ALL a ∈ [0, 1 - k * δ] by continuity!
  have hzero_all : ∀ δ : ℝ, 0 < δ → (k : ℝ) * δ < 1 → ∀ a : ℝ, 0 ≤ a → a + (k : ℝ) * δ ≤ 1 →
      fwdDiff f δ k a = 0 := by
    intro δ hδ hkδ a ha0 ha1
    -- Approximate (δ, a) from the interior: let δ_n = δ * (1 - 1/(n+3)), a_n = ...
    -- Even simpler: fix δ' < δ? No, fix δ and shrink a inward if a = 0 or a + k*δ = 1!
    -- Since k*δ < 1, 0 < 1 - k*δ! So the open interval (0, 1 - k*δ) is nonempty and dense in [0, 1 - k*δ]!
    have hcont_fd : Continuous (fwdDiff f δ k) := fwdDiff_continuous hf_cont δ k
    have hlim : Filter.Tendsto (fun n : ℕ =>
        let t : ℝ := 1 / ((n : ℝ) + 2)
        (1 - t) * a + t * ((1 - (k : ℝ) * δ) / 2)) Filter.atTop (nhds a) := by
      have ht0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n => ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub ht0).mul (tendsto_const_nhds (x := a))).add
        (ht0.mul (tendsto_const_nhds (x := (1 - (k : ℝ) * δ) / 2)))
      simpa using h1
    have hev : ∀ n : ℕ, fwdDiff f δ k
        ((1 - 1 / ((n : ℝ) + 2)) * a + (1 / ((n : ℝ) + 2)) * ((1 - (k : ℝ) * δ) / 2)) = 0 := by
      intro n
      set t : ℝ := 1 / ((n : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_lt1 : t < 1 := by
        dsimp only [t]
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmid_pos : 0 < (1 - (k : ℝ) * δ) / 2 := by linarith
      have ha'_pos : 0 < (1 - t) * a + t * ((1 - (k : ℝ) * δ) / 2) := by nlinarith
      have ha'_hi : (1 - t) * a + t * ((1 - (k : ℝ) * δ) / 2) + (k : ℝ) * δ < 1 := by nlinarith
      exact hnone δ hδ hkδ _ ha'_pos ha'_hi
    have hlim_val := (hcont_fd.tendsto a).comp hlim
    have hlim_zero : Filter.Tendsto (fun n : ℕ => fwdDiff f δ k
        ((1 - 1 / ((n : ℝ) + 2)) * a + (1 / ((n : ℝ) + 2)) * ((1 - (k : ℝ) * δ) / 2)))
        Filter.atTop (nhds 0) := by
      simp_rw [hev]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_val hlim_zero
  -- Now for every m ≥ 2, h_m = 1 / (k * m) has k * h_m = 1/m < 1, so f agrees with newtonPoly f h_m k on all j / (k * m)!
  let P0 : Polynomial ℝ := newtonPoly f (1 / ((k * 2 : ℕ) : ℝ)) k
  have hagree : ∀ (m : ℕ), 2 ≤ m → ∀ j ≤ k * m, f ((j : ℝ) / ((k * m : ℕ) : ℝ)) =
      (newtonPoly f (1 / ((k * m : ℕ) : ℝ)) k).eval ((j : ℝ) / ((k * m : ℕ) : ℝ)) := by
    intro m hm j hj
    set N := k * m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; exact_mod_cast (by nlinarith : 0 < k * m)
    set h : ℝ := 1 / (N : ℝ)
    have hh_pos : 0 < h := by positivity
    have hkh_lt1 : (k : ℝ) * h < 1 := by
      dsimp only [h, N]; push_cast
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [mul_one_div, div_lt_one (by positivity)]
      nlinarith
    let g : ℝ → ℝ := fun x => f x - (newtonPoly f h k).eval x
    have hinit : ∀ r < k, fwdDiff g h r 0 = 0 := by
      intro r hr
      dsimp only [g]
      rw [fwdDiff_sub, fwdDiff_newtonPoly_zero f (ne_of_gt hh_pos) k r hr, sub_self]
    have htop : ∀ i, i + k ≤ N → fwdDiff g h k ((i : ℝ) * h) = 0 := by
      intro i hi
      dsimp only [g]
      rw [fwdDiff_sub, fwdDiff_newtonPoly_top, sub_zero]
      refine hzero_all h hh_pos hkh_lt1 ((i : ℝ) * h) (by positivity) ?_
      have hiR : ((i : ℝ) + (k : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hi
      dsimp only [h]
      have : (i : ℝ) * (1 / (N : ℝ)) + (k : ℝ) * (1 / (N : ℝ)) = ((i : ℝ) + (k : ℝ)) / (N : ℝ) := by ring
      rw [this, div_le_one hN_pos]
      exact hiR
    have h0 := zero_on_grid_of_fwdDiff_zero hinit htop 0 (Nat.zero_le k) j (by omega)
    dsimp only [g, fwdDiff] at h0
    have hdiv : (j : ℝ) / (N : ℝ) = (j : ℝ) * h := by dsimp only [h]; ring
    rw [hdiv]; linarith
  -- Show newtonPoly f (1 / (k * (2 * m))) k = P0 by agreeing at the k points r / (2k) for r < k!
  have hP_eq : ∀ m : ℕ, 1 ≤ m → newtonPoly f (1 / ((k * (2 * m) : ℕ) : ℝ)) k = P0 := by
    intro m hm
    let Pm := newtonPoly f (1 / ((k * (2 * m) : ℕ) : ℝ)) k
    have hdiff_deg : (Pm - P0).natDegree < k := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      exact max_lt (newtonPoly_natDegree_lt _ _ hk) (newtonPoly_natDegree_lt _ _ hk)
    by_contra hne
    have hsub_ne : Pm - P0 ≠ 0 := sub_ne_zero.mpr hne
    let pts : Finset ℝ := (Finset.range k).image (fun r : ℕ => (r : ℝ) / ((k * 2 : ℕ) : ℝ))
    have hpts_card : pts.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro r₁ _ r₂ _ heq
      have hden : ((k * 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (r₁ : ℝ) = (r₂ : ℝ) := by field_simp [hden] at heq; exact heq
      exact_mod_cast this
    have hpts_sub : pts ⊆ (Pm - P0).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
      have h1 := hagree 2 (le_refl 2) r (by omega)
      have h2 := hagree (2 * m) (by omega) (r * m) (by nlinarith)
      have hfrac : ((r * m : ℕ) : ℝ) / ((k * (2 * m) : ℕ) : ℝ) = (r : ℝ) / ((k * 2 : ℕ) : ℝ) := by
        push_cast
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm0, hk0]
      rw [hfrac] at h2
      dsimp only [Pm, P0]
      linarith
    have hle1 : pts.card ≤ (Pm - P0).roots.toFinset.card := Finset.card_le_card hpts_sub
    have hle2 : (Pm - P0).roots.toFinset.card ≤ (Pm - P0).roots.card := Multiset.toFinset_card_le _
    have hle3 : (Pm - P0).roots.card ≤ (Pm - P0).natDegree := Polynomial.card_roots' _
    omega
  -- Now f agrees with P0 on ALL dyadic/grid points j / (2 * k * m) in [0, 1], hence everywhere on [0, 1] by continuity!
  obtain ⟨t, ht_ne⟩ := hnp P0
  have heq_t : φ t = P0.eval (t : ℝ) := by
    have hseq : ∀ n : ℕ, f ((⌊(t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ)⌋₊ : ℝ) / ((k * (2 * (n + 1)) : ℕ) : ℝ)) =
        P0.eval ((⌊(t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ)⌋₊ : ℝ) / ((k * (2 * (n + 1)) : ℕ) : ℝ)) := by
      intro n
      have hle : ⌊(t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ)⌋₊ ≤ k * (2 * (n + 1)) := by
        by_contra hlt
        push Not at hlt
        have h1 : ((k * (2 * (n + 1)) + 1 : ℕ) : ℝ) ≤ (t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ) :=
          (Nat.le_floor_iff (mul_nonneg t.2.1 (Nat.cast_nonneg _))).mp hlt
        have h2 : (t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ) ≤ 1 * ((k * (2 * (n + 1)) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg _)
        push_cast at h1 h2
        linarith
      have h1 := hagree (2 * (n + 1)) (by omega) _ hle
      rwa [hP_eq (n + 1) (by omega)] at h1
    have hlim_x : Filter.Tendsto (fun n : ℕ =>
        (⌊(t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ)⌋₊ : ℝ) / ((k * (2 * (n + 1)) : ℕ) : ℝ))
        Filter.atTop (nhds (t : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      set M : ℝ := ((k * (2 * (n + 1)) : ℕ) : ℝ)
      have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast (by nlinarith : 0 < k * (2 * (n + 1)))
      have hfl1 : (⌊(t : ℝ) * M⌋₊ : ℝ) ≤ (t : ℝ) * M := Nat.floor_le (mul_nonneg t.2.1 hM_pos.le)
      have hfl2 : (t : ℝ) * M < (⌊(t : ℝ) * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hM_pos]; exact hfl1)]
      have hsub : (t : ℝ) - (⌊(t : ℝ) * M⌋₊ : ℝ) / M < 1 / M := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]; linarith
      have hM_ge : (N : ℝ) < M := by
        have hlt : N < k * (2 * (n + 1)) := by nlinarith
        dsimp only [M]
        exact_mod_cast hlt
      have h1M : 1 / M < ε := by
        rw [div_lt_iff₀ hM_pos]
        have h1 : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
        nlinarith
      linarith
    have hl1 := (hf_cont.tendsto (t : ℝ)).comp hlim_x
    have hl2 := (P0.continuous.tendsto (t : ℝ)).comp hlim_x
    have hl2' : Filter.Tendsto (fun n : ℕ =>
        f ((⌊(t : ℝ) * ((k * (2 * (n + 1)) : ℕ) : ℝ)⌋₊ : ℝ) / ((k * (2 * (n + 1)) : ℕ) : ℝ)))
        Filter.atTop (nhds (P0.eval (t : ℝ))) := by
      simpa only [Function.comp_def, ← hseq] using hl2
    have hfeq : f (t : ℝ) = P0.eval (t : ℝ) := tendsto_nhds_unique hl1 hl2'
    simpa [f, clamp01_of_mem t.2] using hfeq
  exact ht_ne heq_t

-- Iterated 1D integral averaging operator: avg f δ k u
private noncomputable def avg (f : ℝ → ℝ) (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, u => f u
  | k + 1, u => ∫ s in (0 : ℝ)..δ, avg f δ k (u + s)

private lemma avg_continuous {f : ℝ → ℝ} (hf : Continuous f) (δ : ℝ) :
    ∀ k, Continuous (avg f δ k)
  | 0 => hf
  | k + 1 => by
    have ih := avg_continuous hf δ k
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hδ0 : δ = 0
    · refine ⟨1, by norm_num, fun u _ => ?_⟩
      simp [avg, hδ0, hε]
    · have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
      -- Uniform continuity of ih on compact [u₀ - 1, u₀ + 1] × [min 0 δ, max 0 δ]
      let K : Set ℝ := Set.Icc (u₀ - 1 + min 0 δ) (u₀ + 1 + max 0 δ)
      have huc : UniformContinuousOn (avg f δ k) K := isCompact_Icc.uniformContinuousOn_of_continuous ih.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨η, hη_pos, hη⟩ := huc (ε / (2 * |δ|)) (by positivity)
      refine ⟨min 1 η, lt_min (by norm_num) hη_pos, fun u hu => ?_⟩
      have hu1 : |u - u₀| < 1 := by rw [Real.dist_eq] at hu; exact lt_of_lt_of_le hu (min_le_left _ _)
      have huη : |u - u₀| < η := by rw [Real.dist_eq] at hu; exact lt_of_lt_of_le hu (min_le_right _ _)
      rw [Real.dist_eq]
      dsimp only [avg]
      have hint1 : IntervalIntegrable (fun s => avg f δ k (u + s)) MeasureTheory.volume 0 δ :=
        (ih.comp (continuous_const.add continuous_id)).intervalIntegrable 0 δ
      have hint2 : IntervalIntegrable (fun s => avg f δ k (u₀ + s)) MeasureTheory.volume 0 δ :=
        (ih.comp (continuous_const.add continuous_id)).intervalIntegrable 0 δ
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hbound : ‖∫ s in (0 : ℝ)..δ, (avg f δ k (u + s) - avg f δ k (u₀ + s))‖ ≤
          (ε / (2 * |δ|)) * |δ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [Set.mem_uIoc] at hs
        have hs_icc : s ∈ Set.Icc (min 0 δ) (max 0 δ) := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨le_trans (min_le_left _ _) h1.le, le_trans h2 (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) h1.le, le_trans h2 (le_max_left _ _)⟩
        have hm1 : u + s ∈ K := by
          dsimp only [K]; rw [abs_lt] at hu1; constructor <;> linarith [hs_icc.1, hs_icc.2]
        have hm2 : u₀ + s ∈ K := by
          dsimp only [K]; constructor <;> linarith [hs_icc.1, hs_icc.2]
        have hdist : dist (u + s) (u₀ + s) < η := by
          rw [Real.dist_eq]; simpa [add_sub_add_right_eq_sub] using huη
        have hle := (hη (u + s) hm1 (u₀ + s) hm2 hdist).le
        rwa [Real.dist_eq, ← Real.norm_eq_abs] at hle
      rw [Real.norm_eq_abs, sub_zero] at hbound
      have hlt : ε / (2 * |δ|) * |δ| < ε := by
        have : ε / (2 * |δ|) * |δ| = ε / 2 := by field_simp [ne_of_gt hδ_pos]
        linarith
      exact lt_of_le_of_lt hbound hlt

-- Magic commutation identity: fwdDiff (avg f δ 1) h 1 = avg (fwdDiff f δ 1) h 1
private lemma fwdDiff_avg_one {f : ℝ → ℝ} (hf : Continuous f) (δ h u : ℝ) :
    fwdDiff (avg f δ 1) h 1 u = avg (fwdDiff f δ 1) h 1 u := by
  simp only [fwdDiff, avg]
  have h1 : ∫ s in (0 : ℝ)..δ, f (u + h + s) = ∫ y in (u + h)..(u + h + δ), f y := by
    simpa [add_assoc] using intervalIntegral.integral_comp_add_left f (u + h) (a := 0) (b := δ)
  have h2 : ∫ s in (0 : ℝ)..δ, f (u + s) = ∫ y in u..(u + δ), f y := by
    simp [intervalIntegral.integral_comp_add_left f u (a := 0) (b := δ)]
  have h3 : ∫ s in (0 : ℝ)..h, (f (u + s + δ) - f (u + s)) =
      (∫ y in (u + δ)..(u + δ + h), f y) - (∫ y in u..(u + h), f y) := by
    have hint1 : IntervalIntegrable (fun s => f (u + s + δ)) MeasureTheory.volume 0 h :=
      (hf.comp ((continuous_const.add continuous_id).add continuous_const)).intervalIntegrable 0 h
    have hint2 : IntervalIntegrable (fun s => f (u + s)) MeasureTheory.volume 0 h :=
      (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
    rw [intervalIntegral.integral_sub hint1 hint2]
    congr 1
    · have : (fun s => f (u + s + δ)) = fun s => f ((u + δ) + s) := by ext s; ring_nf
      rw [this]
      simpa using intervalIntegral.integral_comp_add_left f (u + δ) (a := 0) (b := h)
    · simpa using intervalIntegral.integral_comp_add_left f u (a := 0) (b := h)
  rw [h1, h2, h3]
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := u) (b := u + h) (c := u + h + δ)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := u) (b := u + δ) (c := u + δ + h)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have heq : (∫ y in u..(u + h + δ), f y) = ∫ y in u..(u + δ + h), f y := by
    have : u + h + δ = u + δ + h := by ring
    rw [this]
  linarith

private lemma fwdDiff_succ_right (f : ℝ → ℝ) (h : ℝ) :
    ∀ k u, fwdDiff f h (k + 1) u = fwdDiff (fwdDiff f h 1) h k u
  | 0, _ => rfl
  | k + 1, u => by
    change fwdDiff f h (k + 1) (u + h) - fwdDiff f h (k + 1) u =
      fwdDiff (fwdDiff f h 1) h k (u + h) - fwdDiff (fwdDiff f h 1) h k u
    rw [fwdDiff_succ_right f h k (u + h), fwdDiff_succ_right f h k u]

private lemma fwdDiff_avg_same {f : ℝ → ℝ} (hf : Continuous f) (δ h u : ℝ) :
    fwdDiff (avg f δ 1) h 1 u = avg (fwdDiff f h 1) δ 1 u := by
  simp only [fwdDiff, avg]
  have hint1 : IntervalIntegrable (fun s => f (u + h + s)) MeasureTheory.volume 0 δ :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 δ
  have hint2 : IntervalIntegrable (fun s => f (u + s)) MeasureTheory.volume 0 δ :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 δ
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have : u + h + s = u + s + h := by ring
  rw [this]

private lemma fwdDiff_one_avg_many {f : ℝ → ℝ} (hf : Continuous f) (δ h : ℝ) :
    ∀ m u, fwdDiff (avg f δ m) h 1 u = avg (fwdDiff f h 1) δ m u
  | 0, _ => rfl
  | m + 1, u => by
    change fwdDiff (avg (avg f δ m) δ 1) h 1 u = avg (fwdDiff f h 1) δ (m + 1) u
    rw [fwdDiff_avg_same (avg_continuous hf δ m) δ h u]
    dsimp only [avg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact fwdDiff_one_avg_many hf δ h m (u + s)

private lemma fwdDiff_many_avg_one {f : ℝ → ℝ} (hf : Continuous f) (δ h : ℝ) :
    ∀ k u, fwdDiff (avg f δ 1) h k u = avg (fwdDiff f h k) δ 1 u
  | 0, _ => rfl
  | k + 1, u => by
    rw [fwdDiff_succ_right (avg f δ 1) h k u]
    have h1 : fwdDiff (avg f δ 1) h 1 = avg (fwdDiff f h 1) δ 1 := by
      funext x; exact fwdDiff_avg_same hf δ h x
    have h2 : fwdDiff f h (k + 1) = fwdDiff (fwdDiff f h 1) h k := by
      funext x; exact fwdDiff_succ_right f h k x
    rw [h1, h2]
    exact fwdDiff_many_avg_one (fwdDiff_continuous hf h 1) δ h k u

private lemma fwdDiff_avg_comm {f : ℝ → ℝ} (hf : Continuous f) (δ h : ℝ) :
    ∀ k u, fwdDiff (avg f δ k) h k u = avg (fwdDiff f δ k) h k u
  | 0, _ => rfl
  | k + 1, u => by
    rw [fwdDiff_succ_right (avg f δ (k + 1)) h k u]
    have hstep : fwdDiff (avg f δ (k + 1)) h 1 = avg (avg (fwdDiff f δ 1) δ k) h 1 := by
      funext x
      change fwdDiff (avg (avg f δ k) δ 1) h 1 x = avg (avg (fwdDiff f δ 1) δ k) h 1 x
      rw [fwdDiff_avg_one (avg_continuous hf δ k) δ h x]
      dsimp only [avg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact fwdDiff_one_avg_many hf δ δ k (x + s)
    rw [hstep, fwdDiff_many_avg_one (avg_continuous (fwdDiff_continuous hf δ 1) δ k) h h k u]
    dsimp only [avg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [fwdDiff_avg_comm (fwdDiff_continuous hf δ 1) δ h k (u + s)]
    have hfd : fwdDiff (fwdDiff f δ 1) δ k = fwdDiff f δ (k + 1) := by
      funext x; exact (fwdDiff_succ_right f δ k x).symm
    rw [hfd]

-- Normalized iterated average: normAvg g c k u = ∫_0^1 ... ∫_0^1 g(u + c*(s_1 + ... + s_k))
private noncomputable def normAvg (g : ℝ → ℝ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0, u => g u
  | k + 1, u => ∫ s in (0 : ℝ)..1, normAvg g c k (u + c * s)

private lemma normAvg_continuous {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    ∀ k, Continuous (normAvg g c k)
  | 0 => hg
  | k + 1 => by
    have ih := normAvg_continuous hg c k
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : Set ℝ := Set.Icc (u₀ - 1 + min 0 c) (u₀ + 1 + max 0 c)
    have huc : UniformContinuousOn (normAvg g c k) K :=
      isCompact_Icc.uniformContinuousOn_of_continuous ih.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (by positivity)
    refine ⟨min 1 η, lt_min (by norm_num) hη_pos, fun u hu => ?_⟩
    have hu1 : |u - u₀| < 1 := by rw [Real.dist_eq] at hu; exact lt_of_lt_of_le hu (min_le_left _ _)
    have huη : |u - u₀| < η := by rw [Real.dist_eq] at hu; exact lt_of_lt_of_le hu (min_le_right _ _)
    rw [Real.dist_eq]
    dsimp only [normAvg]
    have hint1 : IntervalIntegrable (fun s => normAvg g c k (u + c * s)) MeasureTheory.volume 0 1 :=
      (ih.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s => normAvg g c k (u₀ + c * s)) MeasureTheory.volume 0 1 :=
      (ih.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbound : ‖∫ s in (0 : ℝ)..1, (normAvg g c k (u + c * s) - normAvg g c k (u₀ + c * s))‖ ≤
        (ε / 2) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hcs : c * s ∈ Set.Icc (min 0 c) (max 0 c) := by
        rcases le_total 0 c with hc | hc
        · rw [min_eq_left hc, max_eq_right hc]
          exact ⟨mul_nonneg hc hs.1.le, by nlinarith [hs.2]⟩
        · rw [min_eq_right hc, max_eq_left hc]
          exact ⟨by nlinarith [hs.2], mul_nonpos_of_nonpos_of_nonneg hc hs.1.le⟩
      have hm1 : u + c * s ∈ K := by
        dsimp only [K]; rw [abs_lt] at hu1; constructor <;> linarith [hcs.1, hcs.2]
      have hm2 : u₀ + c * s ∈ K := by
        dsimp only [K]; constructor <;> linarith [hcs.1, hcs.2]
      have hdist : dist (u + c * s) (u₀ + c * s) < η := by
        rw [Real.dist_eq]; simpa [add_sub_add_right_eq_sub] using huη
      have hle := (hη (u + c * s) hm1 (u₀ + c * s) hm2 hdist).le
      rwa [Real.dist_eq, ← Real.norm_eq_abs] at hle
    rw [Real.norm_eq_abs] at hbound
    norm_num at hbound
    linarith

private lemma avg_eq_pow_mul_normAvg {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    ∀ k u, avg g c k u = c ^ k * normAvg g c k u
  | 0, u => by simp [avg, normAvg]
  | k + 1, u => by
    dsimp only [avg, normAvg]
    have hih : ∀ s, avg g c k (u + s) = c ^ k * normAvg g c k (u + s) :=
      fun s => avg_eq_pow_mul_normAvg hg c k (u + s)
    simp_rw [hih, intervalIntegral.integral_const_mul]
    by_cases hc : c = 0
    · subst hc; simp
    · have hch := intervalIntegral.integral_comp_mul_left (fun y => normAvg g c k (u + y))
        (a := (0 : ℝ)) (b := 1) (c := c) hc
      rw [mul_zero, mul_one, smul_eq_mul] at hch
      rw [hch, pow_succ]
      field_simp [hc]

private lemma normAvg_sub_le {g : ℝ → ℝ} (hg : Continuous g) (a c ε : ℝ) (k : ℕ) (hε : 0 ≤ ε)
    (hclose : ∀ x, |x - a| ≤ (k : ℝ) * |c| → |g x - g a| ≤ ε) :
    ∀ m ≤ k, ∀ u, |u - a| ≤ ((k - m : ℕ) : ℝ) * |c| → |normAvg g c m u - g a| ≤ ε
  | 0, _, u, hu => by
    simp only [Nat.sub_zero] at hu
    exact hclose u hu
  | m + 1, hm, u, hu => by
    dsimp only [normAvg]
    have hconst : g a = ∫ _s in (0 : ℝ)..1, g a := by simp
    conv_lhs => rw [hconst]
    have hint1 : IntervalIntegrable (fun s => normAvg g c m (u + c * s)) MeasureTheory.volume 0 1 :=
      ((normAvg_continuous hg c m).comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    have hle : ‖∫ s in (0 : ℝ)..1, (normAvg g c m (u + c * s) - g a)‖ ≤ ε * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]
      refine normAvg_sub_le hg a c ε k hε hclose m (by omega) (u + c * s) ?_
      have h1 : |u + c * s - a| ≤ |u - a| + |c * s| := by
        calc |u + c * s - a| = |(u - a) + c * s| := by ring_nf
          _ ≤ |u - a| + |c * s| := abs_add_le _ _
      have h2 : |c * s| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg hs.1.le]
        nlinarith [abs_nonneg c, hs.2]
      have h3 : ((k - (m + 1) : ℕ) : ℝ) + 1 = ((k - m : ℕ) : ℝ) := by
        have : k - (m + 1) + 1 = k - m := by omega
        exact_mod_cast this
      nlinarith [abs_nonneg c]
    rw [Real.norm_eq_abs] at hle
    norm_num at hle
    exact hle

private lemma fwdDiff_scale (g : ℝ → ℝ) (a h t : ℝ) :
    ∀ k u, fwdDiff (fun y => g (a + y * t)) h k u = fwdDiff g (h * t) k (a + u * t)
  | 0, _ => rfl
  | k + 1, u => by
    simp only [fwdDiff, fwdDiff_scale g a h t k]
    have : a + (u + h) * t = a + u * t + h * t := by ring
    rw [this]

private noncomputable def mkAff (F : ℝ → ℝ) (hF : Continuous F) (a x : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => F (a + x * (t : ℝ)), hF.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩

private lemma avg_one_mem_closure {φ : Set.Icc (0 : ℝ) 1 → ℝ}
    {F : ℝ → ℝ} (hF : Continuous F) {δ a x : ℝ} (hδ : 0 < δ)
    (hmem : ∀ s ∈ Set.Icc (0 : ℝ) δ,
      mkAff F hF (a + s) x ∈ (Submodule.span ℝ (AffineFamily φ)).topologicalClosure) :
    mkAff (avg F δ 1) (avg_continuous hF δ 1) a x ∈
      (Submodule.span ℝ (AffineFamily φ)).topologicalClosure := by
  let W := (Submodule.span ℝ (AffineFamily φ)).topologicalClosure
  have hcl : (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = closure (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
    dsimp only [W]
    rw [Submodule.topologicalClosure_coe, closure_closure]
  change mkAff (avg F δ 1) (avg_continuous hF δ 1) a x ∈ (W : Set _)
  rw [hcl, Metric.mem_closure_iff]
  intro ε hε
  -- Uniform continuity of F on K = [a + min 0 x, a + max 0 x + δ]
  let K : Set ℝ := Set.Icc (a + min 0 x) (a + max 0 x + δ)
  have huc : UniformContinuousOn F K := isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / (2 * δ)) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (δ / η)
  set N : ℕ := N0 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : δ / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : δ < η * (N0 : ℝ) := by rwa [div_lt_iff₀ hη_pos, mul_comm] at hN0
    have h2 : (N0 : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    nlinarith
  let S : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ∑ j ∈ Finset.range N, (δ / (N : ℝ)) • mkAff F hF (a + (j : ℝ) * (δ / (N : ℝ))) x
  have hS_mem : S ∈ W := by
    refine Submodule.sum_mem W fun j hj => Submodule.smul_mem W _ (hmem _ ?_)
    rw [Finset.mem_range] at hj
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hj
    refine ⟨by positivity, ?_⟩
    have : (j : ℝ) * (δ / (N : ℝ)) = ((j : ℝ) / (N : ℝ)) * δ := by ring
    rw [this]
    have hfrac : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj_le
    nlinarith
  refine ⟨S, hS_mem, ?_⟩
  rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro t
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  have hS_eval : S t = ∑ j ∈ Finset.range N,
      (δ / (N : ℝ)) * F (a + (j : ℝ) * (δ / (N : ℝ)) + x * (t : ℝ)) := by
    dsimp only [S]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mkAff,
      ContinuousMap.coe_mk]
  have hL_eval : mkAff (avg F δ 1) (avg_continuous hF δ 1) a x t =
      ∑ j ∈ Finset.range N, ∫ s in ((j : ℝ) * (δ / (N : ℝ)))..(((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ))),
        F (a + x * (t : ℝ) + s) := by
    dsimp only [mkAff, avg, ContinuousMap.coe_mk]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (μ := MeasureTheory.volume)
      (a := fun j : ℕ => (j : ℝ) * (δ / (N : ℝ)))
      (f := fun s => F (a + x * (t : ℝ) + s)) (n := N) (fun j _ =>
        (hF.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_mul] at hsum
    have hN_mul : (N : ℝ) * (δ / (N : ℝ)) = δ := mul_div_cancel₀ δ (ne_of_gt hN_pos)
    rw [hN_mul] at hsum
    exact hsum.symm
  rw [abs_sub_comm, hL_eval, hS_eval, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ j ∈ Finset.range N,
      |(∫ s in ((j : ℝ) * (δ / (N : ℝ)))..(((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ))),
          F (a + x * (t : ℝ) + s)) -
        (δ / (N : ℝ)) * F (a + (j : ℝ) * (δ / (N : ℝ)) + x * (t : ℝ))| ≤
      (ε / (2 * δ)) * (δ / (N : ℝ)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set c₀ : ℝ := (j : ℝ) * (δ / (N : ℝ))
    set c₁ : ℝ := ((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ))
    have hlen : c₁ - c₀ = δ / (N : ℝ) := by dsimp only [c₀, c₁]; push_cast; ring
    have hc_le : c₀ ≤ c₁ := by linarith [div_pos hδ hN_pos]
    have hconst : (δ / (N : ℝ)) * F (a + c₀ + x * (t : ℝ)) =
        ∫ _s in c₀..c₁, F (a + c₀ + x * (t : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hintF : IntervalIntegrable (fun s => F (a + x * (t : ℝ) + s)) MeasureTheory.volume c₀ c₁ :=
      (hF.comp (continuous_const.add continuous_id)).intervalIntegrable c₀ c₁
    rw [hconst, ← intervalIntegral.integral_sub hintF intervalIntegrable_const]
    have hbound : ‖∫ s in c₀..c₁, (F (a + x * (t : ℝ) + s) - F (a + c₀ + x * (t : ℝ)))‖ ≤
        (ε / (2 * δ)) * |c₁ - c₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [Set.uIoc_of_le hc_le] at hs
      have hxt : x * (t : ℝ) ∈ Set.Icc (min 0 x) (max 0 x) := by
        rcases le_total 0 x with hx | hx
        · rw [min_eq_left hx, max_eq_right hx]
          exact ⟨mul_nonneg hx t.2.1, by nlinarith [t.2.2]⟩
        · rw [min_eq_right hx, max_eq_left hx]
          exact ⟨by nlinarith [t.2.2], mul_nonpos_of_nonpos_of_nonneg hx t.2.1⟩
      have hc0_ge : 0 ≤ c₀ := by dsimp only [c₀]; positivity
      have hc1_le : c₁ ≤ δ := by
        dsimp only [c₁]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
        have : ((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ)) = (((j + 1 : ℕ) : ℝ) / (N : ℝ)) * δ := by ring
        rw [this]
        have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hj1
        nlinarith
      have hm1 : a + x * (t : ℝ) + s ∈ K := by
        dsimp only [K]; constructor <;> linarith [hxt.1, hxt.2, hs.1, hs.2]
      have hm2 : a + c₀ + x * (t : ℝ) ∈ K := by
        dsimp only [K]; constructor <;> linarith [hxt.1, hxt.2, hc0_ge, hc1_le, hc_le]
      have hdist : dist (a + x * (t : ℝ) + s) (a + c₀ + x * (t : ℝ)) < η := by
        rw [Real.dist_eq]
        have : a + x * (t : ℝ) + s - (a + c₀ + x * (t : ℝ)) = s - c₀ := by ring
        rw [this, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2]
      have hlt := hη _ hm1 _ hm2 hdist
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
      exact hlt.le
    rw [Real.norm_eq_abs, hlen, abs_of_pos (div_pos hδ hN_pos)] at hbound
    exact hbound
  calc
    |∑ j ∈ Finset.range N, ((∫ s in ((j : ℝ) * (δ / (N : ℝ)))..(((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ))),
          F (a + x * (t : ℝ) + s)) -
        (δ / (N : ℝ)) * F (a + (j : ℝ) * (δ / (N : ℝ)) + x * (t : ℝ)))|
      ≤ ∑ j ∈ Finset.range N, |(∫ s in ((j : ℝ) * (δ / (N : ℝ)))..(((j + 1 : ℕ) : ℝ) * (δ / (N : ℝ))),
          F (a + x * (t : ℝ) + s)) -
        (δ / (N : ℝ)) * F (a + (j : ℝ) * (δ / (N : ℝ)) + x * (t : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, ((ε / (2 * δ)) * (δ / (N : ℝ))) := Finset.sum_le_sum hterm_le
    _ = (N : ℝ) * ((ε / (2 * δ)) * (δ / (N : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by field_simp [ne_of_gt hδ, ne_of_gt hN_pos]
    _ < ε := by linarith

private lemma avg_k_mem_closure {φ : Set.Icc (0 : ℝ) 1 → ℝ} (hcont : Continuous φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (a x : ℝ), 0 ≤ a → 0 ≤ x → a + x + (k : ℝ) * δ ≤ 1 →
      mkAff (avg (fun u => φ (clamp01 u)) δ k)
        (avg_continuous (hcont.comp clamp01_continuous) δ k) a x ∈
        (Submodule.span ℝ (AffineFamily φ)).topologicalClosure
  | 0, a, x, ha, hx, hhi => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨a, x, ha, by linarith, by linarith, by linarith, fun t => ?_⟩
    dsimp only [mkAff, avg, ContinuousMap.coe_mk]
    have hmem : a + x * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [t.2.1]
      · nlinarith [t.2.2]
    rw [clamp01_of_mem hmem]
  | k + 1, a, x, ha, hx, hhi => by
    refine avg_one_mem_closure (avg_continuous (hcont.comp clamp01_continuous) δ k) hδ fun s hs => ?_
    refine avg_k_mem_closure hcont hδ k (a + s) x (by linarith [hs.1]) hx ?_
    push_cast at hhi
    linarith [hs.2]

private lemma fwdDiff_mkAff_mem_closure {φ : Set.Icc (0 : ℝ) 1 → ℝ}
    {F : ℝ → ℝ} (hF : Continuous F) (a h : ℝ) :
    ∀ (k : ℕ) (u : ℝ), (∀ j ≤ k, mkAff F hF a (u + (j : ℝ) * h) ∈
      (Submodule.span ℝ (AffineFamily φ)).topologicalClosure) →
      (⟨fun t : Set.Icc (0 : ℝ) 1 => fwdDiff (fun y => F (a + y * (t : ℝ))) h k u,
        by
          have h1 : (fun t : Set.Icc (0 : ℝ) 1 => fwdDiff (fun y => F (a + y * (t : ℝ))) h k u) =
              fun t : Set.Icc (0 : ℝ) 1 => fwdDiff F (h * (t : ℝ)) k (a + u * (t : ℝ)) := by
            funext t; exact fwdDiff_scale F a h (t : ℝ) k u
          rw [h1]
          clear h1
          induction k generalizing u with
          | zero => exact hF.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))
          | succ k ih =>
            have hshift : ∀ t : Set.Icc (0 : ℝ) 1,
                fwdDiff F (h * (t : ℝ)) (k + 1) (a + u * (t : ℝ)) =
                  fwdDiff F (h * (t : ℝ)) k (a + (u + h) * (t : ℝ)) -
                    fwdDiff F (h * (t : ℝ)) k (a + u * (t : ℝ)) := by
              intro t; simp only [fwdDiff]; ring_nf
            simp_rw [hshift]
            exact (ih (u + h)).sub (ih u)⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
        (Submodule.span ℝ (AffineFamily φ)).topologicalClosure
  | 0, u, hmem => by
    simpa [fwdDiff, mkAff] using hmem 0 (le_refl 0)
  | k + 1, u, hmem => by
    have h1 := fwdDiff_mkAff_mem_closure hF a h k (u + h) fun j hj => by
      have := hmem (j + 1) (by omega)
      convert this using 2
      push_cast; ring
    have h2 := fwdDiff_mkAff_mem_closure hF a h k u fun j hj => hmem j (by omega)
    have hsub := Submodule.sub_mem _ h1 h2
    convert hsub using 1
    ext t
    rfl

lemma monomial_mem_closure {φ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hcont : Continuous φ) (hsm : StrictMono φ) (hnp : NonPolynomial φ) (k : ℕ) :
    (⟨fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ k, continuous_subtype_val.pow k⟩ :
      C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ (Submodule.span ℝ (AffineFamily φ)).topologicalClosure := by
  let W := (Submodule.span ℝ (AffineFamily φ)).topologicalClosure
  let f : ℝ → ℝ := fun u => φ (clamp01 u)
  have hf_cont : Continuous f := hcont.comp clamp01_continuous
  cases k with
  | zero =>
    -- Pick a ∈ {0, 1} with φ a ≠ 0
    have hlt : φ ⟨0, by norm_num, by norm_num⟩ < φ ⟨1, by norm_num, by norm_num⟩ :=
      hsm (by show (0 : ℝ) < 1; norm_num)
    obtain ⟨a, ha0, ha1, hne⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ f a ≠ 0 := by
      by_cases h0 : φ ⟨0, by norm_num, by norm_num⟩ = 0
      · refine ⟨1, by norm_num, by norm_num, ?_⟩
        dsimp only [f]
        rw [clamp01_of_mem ⟨by norm_num, by norm_num⟩]
        linarith
      · refine ⟨0, by norm_num, by norm_num, ?_⟩
        dsimp only [f]
        rw [clamp01_of_mem ⟨by norm_num, by norm_num⟩]
        exact h0
    have hconst_mem : mkAff f hf_cont a 0 ∈ W := by
      apply Submodule.le_topologicalClosure _
      apply Submodule.subset_span
      refine ⟨a, 0, ha0, ha1, by linarith, by linarith, fun t => ?_⟩
      dsimp only [mkAff, ContinuousMap.coe_mk]
      simp only [zero_mul, add_zero]
      exact congrArg φ (clamp01_of_mem ⟨ha0, ha1⟩)
    have hsmul := Submodule.smul_mem W (f a)⁻¹ hconst_mem
    convert hsmul using 1
    ext t
    simp [mkAff, inv_mul_cancel₀ hne]
  | succ m =>
    set k := m + 1
    have hk : 0 < k := Nat.succ_pos m
    obtain ⟨δ, hδ_pos, hkδ_lt1, a, ha_pos, ha_hi, hnz⟩ := exists_nonzero_fwdDiff hcont hnp k hk
    let G : ℝ → ℝ := fwdDiff f δ k
    have hG_cont : Continuous G := fwdDiff_continuous hf_cont δ k
    let target : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t => G a * (t : ℝ) ^ k, continuous_const.mul (continuous_subtype_val.pow k)⟩
    have htarget_mem : target ∈ W := by
      have hcl : (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = closure (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
        dsimp only [W]
        rw [Submodule.topologicalClosure_coe, closure_closure]
      change target ∈ (W : Set _)
      rw [hcl, Metric.mem_closure_iff]
      intro ε hε
      -- Continuity of G at a gives η > 0 so |x - a| < η → |G x - G a| < ε / 2
      have hca := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := a)) (ε / 2) (by positivity)
      obtain ⟨η, hη_pos, hη⟩ := hca
      -- Choose h > 0 small enough that k * h ≤ 1 - a - k * δ and k * h < η / 2
      set h : ℝ := min ((1 - a - (k : ℝ) * δ) / (2 * (k : ℝ))) (η / (2 * (k : ℝ)))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hrem_pos : 0 < 1 - a - (k : ℝ) * δ := by linarith
      have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
      have hkh_hi : a + (k : ℝ) * h + (k : ℝ) * δ ≤ 1 := by
        have h1 : h ≤ (1 - a - (k : ℝ) * δ) / (2 * (k : ℝ)) := min_le_left _ _
        have h2 : (k : ℝ) * h ≤ (1 - a - (k : ℝ) * δ) / 2 := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))] at h1
          linarith
        linarith
      have hkh_lt_η : (k : ℝ) * h < η := by
        have h1 : h ≤ η / (2 * (k : ℝ)) := min_le_right _ _
        have h2 : (k : ℝ) * h ≤ η / 2 := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))] at h1
          linarith
        linarith
      have hfd_mem := fwdDiff_mkAff_mem_closure (φ := φ) (avg_continuous hf_cont δ k) a h k 0 fun j hj => by
        refine avg_k_mem_closure hcont hδ_pos k a (0 + (j : ℝ) * h) (le_of_lt ha_pos) (by positivity) ?_
        have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
        nlinarith
      obtain ⟨approx, happrox_mem, happrox_eq⟩ :
          ∃ approx : C(Set.Icc (0 : ℝ) 1, ℝ), approx ∈ W ∧
            ∀ t : Set.Icc (0 : ℝ) 1,
              approx t = (1 / h ^ k) * fwdDiff (fun y => avg f δ k (a + y * (t : ℝ))) h k 0 :=
        ⟨(1 / h ^ k) • _, Submodule.smul_mem W (1 / h ^ k) hfd_mem, fun _ => rfl⟩
      refine ⟨approx, happrox_mem, ?_⟩
      rw [dist_comm, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro t
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      have heval : approx t = (t : ℝ) ^ k * normAvg G (h * (t : ℝ)) k a := by
        rw [happrox_eq t]
        rw [fwdDiff_scale (avg f δ k) a h (t : ℝ) k 0, zero_mul, add_zero]
        rw [fwdDiff_avg_comm hf_cont δ (h * (t : ℝ)) k a]
        rw [avg_eq_pow_mul_normAvg hG_cont (h * (t : ℝ)) k a]
        have hh_ne : h ≠ 0 := ne_of_gt hh_pos
        rw [mul_pow]
        field_simp [pow_ne_zero k hh_ne]
      rw [heval]
      dsimp only [target, ContinuousMap.coe_mk]
      have hsub_eq : G a * (t : ℝ) ^ k - (t : ℝ) ^ k * normAvg G (h * (t : ℝ)) k a =
          -(t : ℝ) ^ k * (normAvg G (h * (t : ℝ)) k a - G a) := by ring
      rw [hsub_eq, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg t.2.1 k)]
      have htk_le : (t : ℝ) ^ k ≤ 1 := pow_le_one₀ t.2.1 t.2.2
      have hnorm_le : |normAvg G (h * (t : ℝ)) k a - G a| ≤ ε / 2 := by
        refine normAvg_sub_le (fwdDiff_continuous hf_cont δ k) a (h * (t : ℝ)) (ε / 2) k
          (by positivity) ?_ k (le_refl k) a (by simp)
        intro x hx
        have hht : |h * (t : ℝ)| ≤ h := by
          rw [abs_mul, abs_of_pos hh_pos, abs_of_nonneg t.2.1]
          nlinarith [t.2.2]
        have hdist : dist x a < η := by
          rw [Real.dist_eq]
          have : (k : ℝ) * |h * (t : ℝ)| ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_left hht (Nat.cast_nonneg k)
          linarith
        have hlt := hη hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
      nlinarith [abs_nonneg (normAvg G (h * (t : ℝ)) k a - G a)]
    have hsmul := Submodule.smul_mem W (G a)⁻¹ htarget_mem
    convert hsmul using 1
    ext t
    simp only [target, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
    exact (inv_mul_cancel_left₀ (show G a ≠ 0 from hnz) ((t : ℝ) ^ k)).symm

end OMA_mo_495930

theorem OMA.solution : type_of% @OMA.S_mo_495930.main := by
  intro φ hcont hsm hnp g ε hε
  let W := (Submodule.span ℝ (OMA.S_mo_495930.AffineFamily φ)).topologicalClosure
  have hpoly_le : (polynomialFunctions (Set.Icc (0 : ℝ) 1)).toSubmodule ≤ W := by
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩
    clear hq
    change Polynomial.toContinuousMapOn q (Set.Icc (0 : ℝ) 1) ∈ W
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have : (Polynomial.toContinuousMapOn (p₁ + p₂) (Set.Icc (0 : ℝ) 1)) =
          Polynomial.toContinuousMapOn p₁ (Set.Icc (0 : ℝ) 1) +
            Polynomial.toContinuousMapOn p₂ (Set.Icc (0 : ℝ) 1) := by
        ext t; simp
      rw [this]
      exact Submodule.add_mem W hp₁ hp₂
    | monomial n a =>
      have : Polynomial.toContinuousMapOn (Polynomial.monomial n a) (Set.Icc (0 : ℝ) 1) =
          a • (⟨fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ n, continuous_subtype_val.pow n⟩ :
            C(Set.Icc (0 : ℝ) 1, ℝ)) := by
        ext t; simp [Polynomial.eval_monomial]
      rw [this]
      exact Submodule.smul_mem W a (OMA_mo_495930.monomial_mem_closure hcont hsm hnp n)
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf_cl : f ∈ (polynomialFunctions (Set.Icc (0 : ℝ) 1)).topologicalClosure := by
      rw [polynomialFunctions_closure_eq_top (a := (0 : ℝ)) (b := 1)]
      trivial
    have hsub : (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆
        (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := fun x hx => hpoly_le hx
    have hclosed : IsClosed (W : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
      dsimp only [W]
      rw [Submodule.topologicalClosure_coe]
      exact isClosed_closure
    exact closure_minimal hsub hclosed hf_cl
  have hg_mem : g ∈ (W : Set _) := by rw [hW_top]; trivial
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hg_mem
  obtain ⟨h, hh_mem, hdist⟩ := hg_mem ε hε
  refine ⟨h, hh_mem, fun t => ?_⟩
  rw [dist_eq_norm] at hdist
  have hle : ‖g t - h t‖ ≤ ‖g - h‖ := ContinuousMap.norm_coe_le_norm (g - h) t
  rw [Real.norm_eq_abs] at hle
  linarith

