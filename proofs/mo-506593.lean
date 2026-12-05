import OMAStatements.S_mo_506593

/-!
# Concentrating sparsity by grouping adjacent terms

A negative answer to Mizar, MathOverflow 506593.
Source: https://mathoverflow.net/questions/506593
Credit: @jacklarmer
Tool: Codex (gpt-6.2-astra)

The ternary weights adapt the fixed-parameter digit example suggested by Mizar.
-/


namespace MO506593

def ones (i : ℕ) : ℕ :=
  if h : i = 0 then 0 else ones (i / 3) + (if i % 3 = 1 then 1 else 0)
termination_by i
decreasing_by omega

noncomputable def weight (s : ℝ) (i : ℕ) : ℝ := s ^ ones i

noncomputable def interval (f : ℕ → ℝ) (h k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, f (h + i)

@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; simp

@[simp] theorem ones_mul_three (q : ℕ) : ones (3*q) = ones q := by
  by_cases h : q = 0
  · simp [h]
  · conv_lhs => rw [ones]
    have h0 : 3*q ≠ 0 := by omega
    simp [h0]

@[simp] theorem ones_mul_three_add_one (q : ℕ) : ones (3*q + 1) = ones q + 1 := by
  conv_lhs => rw [ones]
  have hdiv : (3*q+1)/3 = q := by omega
  have hmod : (3*q+1)%3 = 1 := by omega
  simp [hdiv, hmod]

@[simp] theorem ones_mul_three_add_two (q : ℕ) : ones (3*q + 2) = ones q := by
  conv_lhs => rw [ones]
  have hdiv : (3*q+2)/3 = q := by omega
  have hmod : (3*q+2)%3 = 2 := by omega
  simp [hdiv, hmod]

theorem ones_succ_near (q : ℕ) :
    ones q ≤ ones (q+1) + 1 ∧ ones (q+1) ≤ ones q + 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨r, hqr⟩ : ∃ r : ℕ, q = 3*r ∨ q = 3*r+1 ∨ q = 3*r+2 := by
      exact ⟨q/3, by omega⟩
    rcases hqr with hq | hq | hq
    · subst q
      simp
      omega
    · subst q
      change ones (3*r+1) ≤ ones (3*r+2) + 1 ∧ ones (3*r+2) ≤ ones (3*r+1) + 1
      simp
      omega
    · have hr : r < q := by omega
      have hi := ih r hr
      have he : q+1 = 3*(r+1) := by omega
      rw [he, hq, ones_mul_three_add_two, ones_mul_three]
      exact hi

theorem ones_near {a b : ℕ} (hab : a ≤ b) :
    ones a ≤ ones b + (b-a) ∧ ones b ≤ ones a + (b-a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := ones_succ_near b
    omega

theorem interval_add (f : ℕ → ℝ) (h a b : ℕ) :
    interval f h (a+b) = interval f h a + interval f (h+a) b := by
  simp [interval, Finset.sum_range_add, Nat.add_assoc]

theorem aligned (s : ℝ) (q r : ℕ) :
    interval (weight s) (q*3^r) (3^r) = weight s q * (2+s)^r := by
  induction r generalizing q with
  | zero => simp [interval]
  | succ r ih =>
    have hlen : 3^(r+1) = 3^r + (3^r + 3^r) := by ring
    have hpos : q*3^(r+1) = (3*q)*3^r := by ring
    rw [hpos, hlen, interval_add, interval_add]
    have h1 : 3*q*3^r + 3^r = (3*q+1)*3^r := by ring
    have h2 : (3*q+1)*3^r + 3^r = (3*q+2)*3^r := by ring
    rw [h1, h2, ih, ih, ih]
    simp [weight, pow_succ]
    ring

end MO506593

namespace MO506593

/-- A moment estimate for the ternary construction. At some scale at least
    `m`, few squared weights reach `δ` times their mean. -/
theorem sparse_scale {s δ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (m : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hmoment : ∀ N : ℕ, ∑ i ∈ Finset.range (3 ^ N), g i = (2 + s) ^ N) :
    ∃ N : ℕ, m ≤ 3 ^ N ∧
      (((Finset.range (3 ^ N)).filter
        (fun i => δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2)).card : ℝ) ≤
        δ * (3 : ℝ) ^ N := by
  classical
  let u := Real.sqrt ((2 + s ^ 2) / 3)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have husq : u ^ 2 = (2 + s ^ 2) / 3 := Real.sq_sqrt (by positivity)
  let q := (2 + s) / (3 * u)
  have hq : 0 < q := div_pos (by positivity) (by positivity)
  have hq1 : q < 1 := by
    apply (div_lt_one (by positivity : 0 < 3 * u)).2
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs1)]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, q ^ K < δ * Real.sqrt δ :=
    exists_pow_lt_of_lt_one (mul_pos hδ (Real.sqrt_pos.2 hδ)) hq1
  let N := K + m
  have hN : q ^ N ≤ δ * Real.sqrt δ :=
    (pow_le_pow_of_le_one hq.le hq1.le (show K ≤ N by dsimp [N]; omega)).trans hK.le
  refine ⟨N, ?_, ?_⟩
  · exact le_trans (show m ≤ N by dsimp [N]; omega)
      (Nat.lt_pow_self (n := N) (by decide : 1 < 3)).le
  let T := (Finset.range (3 ^ N)).filter
    (fun i => δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2)
  let c := Real.sqrt δ * u ^ N
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 hδ) (pow_pos hu _)
  have hc2 : c ^ 2 = δ * ((2 + s ^ 2) / 3) ^ N := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hδ.le, ← pow_mul, Nat.mul_comm, pow_mul, husq]
  have hmarkov : (T.card : ℝ) * c ≤ (2 + s) ^ N := by
    calc
      (T.card : ℝ) * c = ∑ _i ∈ T, c := by simp
      _ ≤ ∑ i ∈ T, g i := Finset.sum_le_sum (fun i hi => by
        have ht := (Finset.mem_filter.mp hi).2
        change δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2 at ht
        rw [← hc2] at ht
        exact (sq_le_sq₀ hc.le (hg i)).mp ht)
      _ ≤ ∑ i ∈ Finset.range (3 ^ N), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hg i)
      _ = _ := hmoment N
  have hpow : (2 + s) ^ N ≤ δ * Real.sqrt δ * (3 * u) ^ N := by
    dsimp [q] at hN
    rw [div_pow] at hN
    exact (div_le_iff₀ (by positivity)).mp hN
  apply (le_of_mul_le_mul_right · hc)
  change (T.card : ℝ) * c ≤ δ * (3 : ℝ) ^ N * c
  calc
    _ ≤ _ := hmarkov
    _ ≤ _ := hpow
    _ = _ := by dsimp [c]; rw [mul_pow]; ring

end MO506593

namespace MO506593

open Filter Topology in
theorem exists_ratio_base {m : ℕ} (_hm : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ (a b : ℕ), b ≤ a + 7*m → (s^2)^a ≤ 2*(s^2)^b := by
  have hpow : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), (1 / 2 : ℝ) < (s ^ 2) ^ (7 * m) :=
    ((continuousAt_id.pow 2).pow (7 * m)).eventually (eventually_gt_nhds (by norm_num))
  have h : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), (0 < s ∧ (1 / 2 : ℝ) < (s ^ 2) ^ (7 * m)) ∧ s < 1 :=
    ((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).and hpow).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  obtain ⟨s, ⟨hs, hp⟩, hs₁⟩ := h.exists
  have hwidth : 1 ≤ 2 * (s^2)^(7*m) := by linarith
  refine ⟨s, hs, hs₁, ?_⟩
  intro a b hab
  have hmono : (s^2)^(a+7*m) ≤ (s^2)^b :=
    pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hs.le hs₁.le) hab
  rw [pow_add] at hmono
  calc
    (s^2)^a = (s^2)^a * 1 := (mul_one _).symm
    _ ≤ (s^2)^a * (2*(s^2)^(7*m)) := by gcongr
    _ = 2 * ((s^2)^a * (s^2)^(7*m)) := by ring
    _ ≤ 2*(s^2)^b := by gcongr

end MO506593

open Finset

namespace MO506593

private theorem block_nonneg (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) (a n : ℕ) :
    0 ≤ interval f a n :=
  Finset.sum_nonneg (fun _ _ ↦ hf _)

private theorem block_contained (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {a b p q : ℕ}
    (hab : a ≤ b) (hend : b + p ≤ a + q) :
    interval f b p ≤ interval f a q := by
  let l := b - a
  let u := (a + q) - (b + p)
  have hl : a+l = b := by dsimp [l]; omega
  have hq : q = (l + p) + u := by dsimp [l,u]; omega
  rw [hq, interval_add, interval_add, hl]
  linarith [block_nonneg f hf a l, block_nonneg f hf (a+(l+p)) u]

private theorem block_cells (f : ℕ → ℝ) (d q n : ℕ) :
    interval f (q*d) (n*d) = ∑ u ∈ range n, interval f ((q+u)*d) d := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [Nat.succ_mul, interval_add, ih, Finset.sum_range_succ, Nat.add_mul]

private theorem choose_cell_width {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ, 2 * 3^r ≤ k ∧ k < 6 * 3^r := by
  let a := k / 2
  have ha : 0 < a := by dsimp [a]; omega
  refine ⟨Nat.log 3 a, ?_, ?_⟩
  · have ht := Nat.pow_log_le_self 3 (Nat.ne_of_gt ha)
    dsimp [a] at ht ⊢
    omega
  · have ht := Nat.lt_pow_succ_log_self (b := 3) (by decide) a
    rw [pow_succ] at ht
    dsimp [a] at ht ⊢
    omega

theorem grouping_block_comparison (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {m : ℕ}
    (_hm : 0 < m)
    (hcells : ∀ (r p q : ℕ), p ≤ q + 7*m → q ≤ p + 7*m →
      interval f (p * 3^r) (3^r) ≤ 2 * interval f (q * 3^r) (3^r))
    {h k i j : ℕ} (hk : 0 < k) (hi : i < m) (hj : j < m) :
    interval f (h+i*k) k ≤ 14 * interval f (h+j*k) k := by
  by_cases hone : k = 1
  · subst k
    have hc := hcells 0 (h+i) (h+j) (by omega) (by omega)
    simp only [pow_zero, Nat.mul_one] at hc ⊢
    linarith [block_nonneg f hf (h+j) 1]
  obtain ⟨r, hdr, hkr⟩ := choose_cell_width (by omega : 2 ≤ k)
  let d := 3^r
  have hd : 0 < d := by dsimp [d]; positivity
  have hkd : k ≤ 6*d := Nat.le_of_lt hkr
  let b := h/d
  let c := fun z : ℕ => (h+z*k)/d
  have hclo (z : ℕ) : b ≤ c z :=
    Nat.div_le_div_right (by omega)
  have hchi (z : ℕ) : c z ≤ b + 6*z := by
    have hle : h+z*k ≤ h+(6*z)*d := by
      have := Nat.mul_le_mul_left z hkd
      nlinarith
    have hdiv := Nat.div_le_div_right (c := d) hle
    simpa [c,b,Nat.add_mul_div_right,hd] using hdiv
  have hleft (z : ℕ) : c z * d ≤ h+z*k := Nat.div_mul_le_self _ _
  have hright (z : ℕ) : h+z*k < (c z+1)*d := by
    simpa [c, Nat.mul_comm] using Nat.lt_mul_div_succ (h+z*k) hd
  have hupper : interval f (h+i*k) k ≤ interval f (c i*d) (7*d) := by
    apply block_contained f hf (hleft i)
    have hh := hright i
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  have hlower : interval f ((c j+1)*d) d ≤ interval f (h+j*k) k := by
    apply block_contained f hf (Nat.le_of_lt (hright j))
    have := hleft j
    change 2*d ≤ k at hdr
    nlinarith
  have heach (u : ℕ) (hu : u ∈ range 7) :
      interval f ((c i+u)*d) d ≤ 2 * interval f ((c j+1)*d) d := by
    apply hcells r
    · have := hchi i
      have := hclo j
      have := mem_range.mp hu
      omega
    · have := hchi j
      have := hclo i
      omega
  have hsum := Finset.sum_le_sum heach
  rw [← block_cells] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

end MO506593

namespace OMA.S_mo_506593
open Finset
noncomputable section

private theorem not_sparse_of_comparison {m : ℕ} (hm : 0 < m) (b : ℕ → ℝ)
    (hb : ∀ i < m, 0 ≤ b i) (hc : ∀ i < m, ∀ j < m, b i ≤ 14*b j) :
    ¬ SparseAt (1/16) m b := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hall (i : ℕ) (hi : i ∈ range m) :
      (1/16 : ℝ) * ((∑ j ∈ range m, b j) / m) ≤ b i := by
    have hi' := mem_range.mp hi
    have hsum : ∑ j ∈ range m, b j ≤ ∑ _j ∈ range m, 14 * b i :=
      sum_le_sum fun j hj => hc j (mem_range.mp hj) i hi'
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    have havg : (∑ j ∈ range m, b j) / m ≤ 14 * b i :=
      (div_le_iff₀ hm').2 (by simpa [mul_comm] using hsum)
    linarith [hb i hi']
  intro hs
  change (((range m).filter _).card : ℝ) ≤ _ at hs
  rw [filter_eq_self.mpr hall, card_range] at hs
  linarith

open MO506593

/-- For each proposed grouping length, a nearly uniform ternary digit weight
has comparable local block sums at every scale and is globally sparse. -/
theorem fails_concentration : ¬ Concentration := by
  classical
  intro h
  obtain ⟨m, hm, δ, hδ, guarantee⟩ := h (1/16) (by norm_num)
  obtain ⟨s, hs, hs1, hratio⟩ := exists_ratio_base hm
  have weight_pos (u : ℝ) (hu : 0 < u) (i : ℕ) : 0 < weight u i := by
    unfold weight
    positivity
  have total (u : ℝ) (N : ℕ) :
      ∑ i ∈ range (3^N), weight u i = (2+u)^N := by
    simpa [interval, weight, ones_zero] using aligned u 0 N
  obtain ⟨N, hmN, hcount⟩ := sparse_scale hs hs1 hδ m (weight s)
    (fun i => (weight_pos s hs i).le) (total s)
  have hsq (i : ℕ) : weight (s^2) i = (weight s i)^2 := by
    simp only [weight, ← pow_mul, Nat.mul_comm 2]
  have hsparse : SparseAt δ (3^N) (weight (s^2)) := by
    unfold SparseAt
    rw [total]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, div_pow, hsq] using hcount
  obtain ⟨h₀, k, hk, _, hgroup⟩ := guarantee (3^N) (weight (s^2)) hmN
    (fun i _ => weight_pos _ (sq_pos_of_pos hs) i) hsparse
  have cells (r p q : ℕ) (hp : p ≤ q + 7*m) (hq : q ≤ p + 7*m) :
      interval (weight (s^2)) (p*3^r) (3^r) ≤
        2*interval (weight (s^2)) (q*3^r) (3^r) := by
    rw [aligned, aligned]
    have near : ones q ≤ ones p + 7*m := by
      rcases le_total p q with hpq | hqp
      · have h₁ := (ones_near hpq).2
        omega
      · have h₂ := (ones_near hqp).1
        omega
    have hc := hratio (ones p) (ones q) near
    have hfac : 0 ≤ (2+s^2)^r := by positivity
    simpa only [weight, mul_assoc] using mul_le_mul_of_nonneg_right hc hfac
  have hn (x : ℕ) : 0 ≤ weight (s^2) x := (weight_pos _ (sq_pos_of_pos hs) x).le
  apply not_sparse_of_comparison hm (grouped (weight (s^2)) h₀ k) _ _ hgroup
  · intro i _
    exact sum_nonneg fun _ _ => hn _
  · intro i hi j hj
    exact grouping_block_comparison (weight (s^2)) hn hm cells hk hi hj

end
end OMA.S_mo_506593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506593.main) :=
  OMA.S_mo_506593.fails_concentration
