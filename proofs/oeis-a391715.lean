import OMAStatements.S_oeis_a391715

/-!
For the continued-fraction blocks with denominators at most `N`, the logarithm of the
concatenated continuant is asymptotic to `N² log N / 2`. The total digit count is asymptotic
to `(6 log 2 / π²) N² log N`. To obtain the digit count, pair the Euclidean remainders with
the primitive continuant states, estimate the resulting lattice counts by triangle areas,
and evaluate the weighted sum over coprime pairs by Möbius inversion.
-/

open Filter Finset
open scoped Topology BigOperators

namespace OMA.OeisA391715

open S_oeis_a391715

private def row (b : ℕ) : List ℕ :=
  (List.range' 1 (b - 1)).flatMap (fun k => cfList k b)

private lemma L_succ (n : ℕ) : L (n + 1) = L n ++ row (n + 2) := by
  simp [L, row, List.range'_concat, Nat.add_comm]

private lemma L_prefix {m n : ℕ} (h : m ≤ n) : (L m).IsPrefix (L n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    rw [L_succ]
    exact ih.trans (List.prefix_append _ _)

private lemma cf_pos {a b i : ℕ} (hab : a ≤ b) (hi : i ∈ cfList a b) : 0 < i := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rw [cfList] at hi
    split at hi
    · simp at hi
    · rename_i ha
      rw [List.mem_cons] at hi
      obtain rfl | hi := hi
      · exact Nat.div_pos hab (Nat.pos_of_ne_zero ha)
      · have : b % a < a := Nat.mod_lt _ (Nat.pos_of_ne_zero ha)
        exact ih _ this this.le hi

private lemma row_nonempty (n : ℕ) : row (n + 2) ≠ [] := by
  have hm : 1 ∈ List.range' 1 (n + 2 - 1) := by
    rw [List.mem_range']; simp
  have h : (n + 2) ∈ row (n + 2) := by
    apply List.mem_flatMap.mpr
    refine ⟨1, hm, ?_⟩
    rw [cfList]
    simp
  exact List.ne_nil_of_mem h

private lemma length_L_succ (n : ℕ) : (L n).length < (L (n + 1)).length := by
  rw [L_succ, List.length_append]
  have h := row_nonempty n
  cases hr : row (n + 2) with
  | nil => exact (h hr).elim
  | cons d ds => simp

private lemma length_L_ge (n : ℕ) : n ≤ (L n).length := by
  induction n with
  | zero => omega
  | succ n ih => have := length_L_succ n; omega

private lemma c_getD {i N : ℕ} (hi : i < (L N).length) :
    c (i + 1) = (L N).getD i 0 := by
  have h : i < (L (i + 1 + 2)).length := by
    have := length_L_ge (i + 1 + 2)
    omega
  have hp {m n : ℕ} (hmn : m ≤ n) (hm : i < (L m).length) :
      (L m).getD i 0 = (L n).getD i 0 := by
    obtain ⟨s, hs⟩ := L_prefix hmn
    rw [← hs, List.getD_append _ _ _ _ hm]
  unfold c
  rw [Nat.add_sub_cancel]
  rcases le_total N (i + 1 + 2) with hn | hn
  · exact (hp hn hi).symm
  · exact hp hn h

private lemma L_pos {N d : ℕ} (hd : d ∈ L N) : 0 < d := by
  obtain ⟨b, hb, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨k, hk, hd⟩ := List.mem_flatMap.mp hd
  rw [List.mem_range'] at hk
  exact cf_pos (by omega) hd

private lemma c_pos (i : ℕ) : 0 < c (i + 1) := by
  have hi : i < (L (i + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (length_L_ge _)
  rw [c_getD hi, List.getD_eq_getElem _ _ hi]
  exact L_pos (List.getElem_mem _)

private def step (p : ℕ × ℕ) (d : ℕ) : ℕ × ℕ := (d * p.1 + p.2, p.1)

private def run (p : ℕ × ℕ) (l : List ℕ) : ℕ × ℕ := l.foldl step p

private lemma run_append (p : ℕ × ℕ) (l r : List ℕ) :
    run p (l ++ r) = run (run p l) r := by
  simp [run, List.foldl_append]

private lemma run_cons (p : ℕ × ℕ) (d : ℕ) (l : List ℕ) :
    run p (d :: l) = run (step p d) l := rfl

private lemma run_order {p : ℕ × ℕ} {l : List ℕ} (hp : p.2 ≤ p.1)
    (hl : ∀ d ∈ l, 0 < d) : p.1 ≤ (run p l).1 ∧ (run p l).2 ≤ (run p l).1 := by
  induction l generalizing p with
  | nil => exact ⟨le_rfl, hp⟩
  | cons d l ih =>
    have hstep : p.1 ≤ (step p d).1 := by
      have hh := Nat.mul_le_mul_right p.1 (show 1 ≤ d from hl d (by simp))
      simp only [one_mul] at hh
      exact hh.trans (Nat.le_add_right _ _)
    rw [run_cons]
    have h := ih (p := step p d) hstep (fun e he => hl e (List.mem_cons_of_mem _ he))
    exact ⟨hstep.trans h.1, h.2⟩

private lemma run_take (N i : ℕ) (hi : i ≤ (L N).length) :
    run (1, 0) ((L N).take i) = (q i, if i = 0 then 0 else q (i - 1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hilt : i < (L N).length := hi
    rw [List.take_succ_eq_append_getElem hilt, run_append, ih (by omega)]
    have hc := c_getD hilt
    rw [List.getD_eq_getElem _ _ hilt] at hc
    rw [← hc]
    cases i <;> simp [run, step, q]

private lemma run_L (N : ℕ) : (run (1, 0) (L N)).1 = q (L N).length := by
  simpa using congrArg Prod.fst (run_take N (L N).length le_rfl)

private lemma q_mono : Monotone q := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    have := c_pos 0
    exact this
  | succ i =>
    have h := Nat.mul_le_mul_right (q (i + 1)) (show 1 ≤ c (i + 1 + 1) from c_pos (i + 1))
    simpa only [one_mul, q.eq_3] using h.trans (Nat.le_add_right _ (q i))

private lemma q_pos (i : ℕ) : 0 < q i := by
  have h := q_mono (Nat.zero_le i)
  exact h

/-- Pairing the continuant state with the two Euclidean remainders is invariant. -/
private lemma run_cf {a b : ℕ} (p : ℕ × ℕ) :
    (run p (cfList a b)).1 * a.gcd b = p.1 * b + p.2 * a := by
  induction a using Nat.strong_induction_on generalizing b p with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      rw [cfList]
      simp [run]
    · have hlt : b % a < a := Nat.mod_lt _ (Nat.pos_of_ne_zero ha)
      rw [cfList, dif_neg ha, run_cons]
      rw [show a.gcd b = (b % a).gcd a by rw [Nat.gcd_rec]]
      rw [ih _ hlt]
      simp only [step]
      calc
        ((b / a) * p.1 + p.2) * a + p.1 * (b % a) =
            p.1 * (b % a + a * (b / a)) + p.2 * a := by ring
        _ = _ := by rw [Nat.mod_add_div]


/-- The first coordinate is the denominator and the second is the numerator. -/
private def tri (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.2 < p.1)

private lemma mem_tri {N : ℕ} {p : ℕ × ℕ} :
    p ∈ tri N ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ N := by
  simp only [tri, mem_filter, mem_product, mem_Icc]
  omega

private lemma sum_tri {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ tri N, f p = ∑ b ∈ Icc 1 N, ∑ k ∈ Ico 1 b, f (b, k) := by
  rw [tri, sum_filter, sum_product]
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_Ico] at *
  omega

private lemma list_range_toFinset (s n : ℕ) :
    (List.range' s n).toFinset = Ico s (s + n) := by
  ext a
  rw [List.mem_toFinset, List.mem_range', mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨a - s, by omega, by omega⟩

private lemma sum_blocks {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ × ℕ → M) :
    ((List.range' 2 (N - 1)).map (fun b =>
      ((List.range' 1 (b - 1)).map (fun k => f (b, k))).sum)).sum =
      ∑ p ∈ tri N, f p := by
  rw [sum_tri, ← List.sum_toFinset _ (List.nodup_range')]
  simp_rw [← List.sum_toFinset _ (List.nodup_range'), list_range_toFinset]
  have hf : Ico 2 (2 + (N - 1)) = (Icc 1 N).filter (fun b => b ≠ 1) := by
    apply Finset.ext
    intro b
    simp only [mem_Ico, mem_filter, mem_Icc]
    omega
  rw [hf, sum_filter]
  apply sum_congr rfl
  intro b hb
  have hb₁ := (mem_Icc.mp hb).1
  rw [show 1 + (b - 1) = b by omega]
  split_ifs with h
  · rfl
  · push Not at h
    subst b
    simp

private lemma L_length_eq (N : ℕ) :
    (L (N - 1)).length = ∑ p ∈ tri N, (cfList p.2 p.1).length := by
  simpa only [L, List.length_flatMap] using sum_blocks N (fun p => (cfList p.2 p.1).length)

private lemma card_tri (N : ℕ) : 2 * (tri N).card = N * (N - 1) := by
  induction N with
  | zero => simp [tri]
  | succ N ih =>
    rw [card_eq_sum_ones, sum_tri] at ih ⊢
    simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at ih ⊢
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    cases N with
    | zero => simp
    | succ N =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at *
      nlinarith

private lemma log_run_cf {b k : ℕ} {p : ℕ × ℕ} (hk : 0 < k) (hkb : k ≤ b)
    (hp : 0 < p.1) (hord : p.2 ≤ p.1) :
    Real.log (b : ℝ) - Real.log (k.gcd b : ℝ) ≤
        Real.log (run p (cfList k b)).1 - Real.log p.1 ∧
    Real.log (run p (cfList k b)).1 - Real.log p.1 ≤ Real.log (b : ℝ) + Real.log 2 := by
  have hg := Nat.gcd_pos_of_pos_left b hk
  have ht := hp.trans_le (run_order hord (fun _ hd => cf_pos hkb hd)).1
  have hpn : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hgn : (k.gcd b : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have htn : ((run p (cfList k b)).1 : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast (hk.trans_le hkb).ne'
  have h := run_cf (a := k) (b := b) p
  have hc : ((run p (cfList k b)).1 : ℝ) * (k.gcd b : ℝ) =
      (p.1 : ℝ) * b + (p.2 : ℝ) * k := by exact_mod_cast h
  have hlo : (p.1 : ℝ) * b ≤ ((run p (cfList k b)).1 : ℝ) * (k.gcd b : ℝ) := by
    rw [hc]
    exact le_add_of_nonneg_right (by positivity)
  have hup : ((run p (cfList k b)).1 : ℝ) ≤ (p.1 : ℝ) * b * 2 := by
    have hu : p.2 * k ≤ p.1 * b := Nat.mul_le_mul hord hkb
    have hv : (run p (cfList k b)).1 ≤ (run p (cfList k b)).1 * k.gcd b :=
      Nat.le_mul_of_pos_right _ hg
    have hw : (run p (cfList k b)).1 ≤ p.1 * b * 2 := by omega
    exact_mod_cast hw
  constructor
  · have hh := Real.log_le_log (by positivity : 0 < (p.1 : ℝ) * b) hlo
    rw [Real.log_mul hpn hbn, Real.log_mul htn hgn] at hh
    linarith
  · have hh := Real.log_le_log (by positivity : 0 < ((run p (cfList k b)).1 : ℝ)) hup
    rw [Real.log_mul (mul_ne_zero hpn hbn) (by norm_num), Real.log_mul hpn hbn] at hh
    linarith

private lemma log_flatMap {ι : Type*} (l : List ι) (f : ι → List ℕ)
    (lo hi : ι → ℝ) (p : ℕ × ℕ) (hp : 0 < p.1) (hp' : p.2 ≤ p.1)
    (hpos : ∀ i ∈ l, ∀ d ∈ f i, 0 < d)
    (h : ∀ i ∈ l, ∀ s : ℕ × ℕ, 0 < s.1 → s.2 ≤ s.1 →
        lo i ≤ Real.log (run s (f i)).1 - Real.log s.1 ∧
        Real.log (run s (f i)).1 - Real.log s.1 ≤ hi i) :
    (l.map lo).sum ≤ Real.log (run p (l.flatMap f)).1 - Real.log p.1 ∧
    Real.log (run p (l.flatMap f)).1 - Real.log p.1 ≤ (l.map hi).sum := by
  induction l generalizing p with
  | nil => simp [run]
  | cons i l ih =>
    have h₁ := h i (by simp) p hp hp'
    have h₂ := run_order hp' (hpos i (by simp))
    have h₃ := ih (run p (f i)) (hp.trans_le h₂.1) h₂.2
      (fun j hj => hpos j (List.mem_cons_of_mem _ hj))
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.flatMap_cons, run_append, List.map_cons, List.sum_cons]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]

private lemma endpoint_log_bounds (N : ℕ) :
    (∑ p ∈ tri N, (Real.log (p.1 : ℝ) - Real.log (p.2.gcd p.1 : ℝ))) ≤
        Real.log (q (L (N - 1)).length : ℝ) ∧
    Real.log (q (L (N - 1)).length : ℝ) ≤
        ∑ p ∈ tri N, (Real.log (p.1 : ℝ) + Real.log 2) := by
  rw [← run_L, ← sum_blocks, ← sum_blocks]
  have h := log_flatMap (List.range' 2 (N - 1)) row
    (fun b => ((List.range' 1 (b - 1)).map (fun k => Real.log (b : ℝ) - Real.log (k.gcd b : ℝ))).sum)
    (fun b => ((List.range' 1 (b - 1)).map (fun _ => Real.log (b : ℝ) + Real.log 2)).sum)
    (1, 0) (by decide) (by decide) ?_ ?_
  · unfold row at h
    simpa only [L, Nat.cast_one, Real.log_one, sub_zero] using h
  · intro b _ d hd
    obtain ⟨k, hk, hkd⟩ := List.mem_flatMap.mp hd
    rw [List.mem_range'] at hk
    exact cf_pos (by omega) hkd
  · intro b _ s hsp hso
    apply log_flatMap _ _ _ _ s hsp hso
    · intro k hk d hd
      rw [List.mem_range'] at hk
      exact cf_pos (by omega) hd
    · intro k hk t htp hto
      rw [List.mem_range'] at hk
      exact log_run_cf (by omega) (by omega) htp hto


/-- The remaining Euclidean inputs for which the original denominator is at most `N`. -/
private def region (N u v : ℕ) : Finset (ℕ × ℕ) :=
  (tri N).filter (fun p => u * p.1 + v * p.2 ≤ N)

private lemma mem_region {N u v : ℕ} (hu : 0 < u) {p : ℕ × ℕ} :
    p ∈ region N u v ↔ 0 < p.2 ∧ p.2 < p.1 ∧ u * p.1 + v * p.2 ≤ N := by
  have h := Nat.le_mul_of_pos_left p.1 hu
  simp only [region, mem_filter, mem_tri]
  omega

private def areaCount (N u v : ℕ) : ℕ := (region N u v).card

private def cost (N u v : ℕ) : ℕ := ∑ p ∈ region N u v, (cfList p.2 p.1).length

private lemma cost_zero {N u v : ℕ} (hu : N < u) : cost N u v = 0 := by
  apply sum_eq_zero
  intro p hp
  have h := (mem_region (by omega : 0 < u)).mp hp
  have := Nat.le_mul_of_pos_right u (show 0 < p.1 by omega)
  omega

private lemma len_euclid {a b : ℕ} (ha : 0 < a) :
    (cfList a b).length = 1 + (cfList (b % a) a).length := by
  rw [cfList, dif_neg ha.ne', List.length_cons, Nat.add_comm]

/-- Every residual pair with a nonzero next remainder contributes to exactly one child state. -/
private lemma cost_step {N u v : ℕ} (hu : 0 < u) :
    cost N u v = areaCount N u v + ∑ d ∈ Icc 1 N, cost N (d * u + v) u := by
  unfold cost areaCount
  calc
    _ = (region N u v).card +
        ∑ p ∈ (region N u v).filter (fun p => p.1 % p.2 ≠ 0),
          (cfList (p.1 % p.2) p.2).length := by
      have he : (∑ p ∈ region N u v, (cfList p.2 p.1).length) =
          ∑ p ∈ region N u v, (1 + (cfList (p.1 % p.2) p.2).length) := by
        exact sum_congr rfl fun p hp => len_euclid ((mem_region hu).mp hp).1
      rw [he, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_filter]
      congr 1
      apply sum_congr rfl
      intro p hp
      split_ifs with h
      · rfl
      · push Not at h
        rw [h, cfList]
        simp
    _ = _ := by
      congr 1
      conv_rhs =>
        simp only [region, sum_filter]
        rw [← sum_product' (Icc 1 N) (tri N)]
        rw [← sum_filter]
      -- A Euclidean step replaces `(b,a)` by `(a,b % a)`.
      refine sum_bij' (fun p _ => (p.1 / p.2, (p.2, p.1 % p.2)))
        (fun x _ => (x.1 * x.2.1 + x.2.2, x.2.1)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨b, a⟩ hp
        obtain ⟨hp, hr⟩ := mem_filter.mp hp
        obtain ⟨ha, hab, h⟩ := (mem_region hu).mp hp
        simp only [mem_filter, mem_product, mem_Icc, mem_tri]
        have hb : b ≤ N := ((mem_tri.mp (mem_filter.mp hp).1).2.2)
        dsimp only at ha hab h hr ⊢
        have hmod := Nat.mod_lt b ha
        have hdiv := Nat.div_le_self b a
        have hpos := Nat.div_pos hab.le ha
        refine ⟨⟨by omega, ⟨by omega, hmod, by omega⟩⟩, ?_⟩
        calc
          _ = u * (b % a + a * (b / a)) + v * a := by ring
          _ ≤ N := by rwa [Nat.mod_add_div]
      · rintro ⟨d, b, a⟩ hx
        simp only [mem_filter, mem_product, mem_Icc, mem_tri] at hx
        obtain ⟨⟨⟨hd, _⟩, ha, hab, hb⟩, hw⟩ := hx
        have hb₀ : 0 < b := by omega
        have hdb := Nat.le_mul_of_pos_left b (show 0 < d by omega)
        have hmod : (d * b + a) % b = a := by
          rw [Nat.mul_comm d b, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
        dsimp only
        refine mem_filter.mpr ⟨(mem_region hu).mpr ⟨hb₀, by omega, ?_⟩, by simpa [hmod] using ha.ne'⟩
        calc
          _ = (d * u + v) * b + u * a := by ring
          _ ≤ N := hw
      · rintro ⟨b, a⟩ _
        simp [Nat.mod_add_div, Nat.add_comm, Nat.mul_comm]
      · rintro ⟨d, b, a⟩ hx
        simp only [mem_filter, mem_product, mem_Icc, mem_tri] at hx
        have hab := hx.1.2.2.1
        have hab' : 0 < b := by omega
        have hdiv : (d * b + a) / b = d := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hab', Nat.div_eq_of_lt hab, zero_add]
        have hmod : (d * b + a) % b = a := by
          rw [Nat.mul_comm d b, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
        exact Prod.ext hdiv (Prod.ext rfl hmod)
      · intros
        rfl

private def primitive (N : ℕ) : Finset (ℕ × ℕ) :=
  (tri N).filter (fun p => p.1.Coprime p.2)

private lemma mem_primitive {N : ℕ} {p : ℕ × ℕ} :
    p ∈ primitive N ↔ (0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ N) ∧ p.1.Coprime p.2 := by
  rw [primitive, mem_filter, mem_tri]

private lemma cost_children (N : ℕ) :
    (∑ p ∈ primitive N, ∑ d ∈ Icc 1 N, cost N (d * p.1 + p.2) p.1) =
    ∑ p ∈ (primitive N).filter (fun p => 1 < p.2), cost N p.1 p.2 := by
  rw [← sum_product']
  have hz : (∑ x ∈ (primitive N ×ˢ Icc 1 N).filter
        (fun x => x.2 * x.1.1 + x.1.2 ≤ N), cost N (x.2 * x.1.1 + x.1.2) x.1.1) =
      ∑ x ∈ primitive N ×ˢ Icc 1 N, cost N (x.2 * x.1.1 + x.1.2) x.1.1 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rfl
    · exact (cost_zero (by omega)).symm
  rw [← hz]
  refine sum_bij' (fun x _ => (x.2 * x.1.1 + x.1.2, x.1.1))
    (fun p _ => ((p.2, p.1 % p.2), p.1 / p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u, v⟩, d⟩ hx
    simp only [mem_filter, mem_product, mem_Icc, mem_primitive] at hx ⊢
    obtain ⟨⟨⟨⟨hv, hvu, hu⟩, hc⟩, hd, _⟩, hw⟩ := hx
    have hdu := Nat.le_mul_of_pos_left u (show 0 < d by omega)
    refine ⟨⟨⟨by omega, by omega, hw⟩, ?_⟩, by omega⟩
    rwa [Nat.add_comm, Nat.coprime_add_mul_right_left, Nat.coprime_comm]
  · rintro ⟨u, v⟩ hp
    simp only [mem_filter, mem_product, mem_Icc, mem_primitive] at hp ⊢
    obtain ⟨⟨⟨hv, hvu, hu⟩, hc⟩, hv₁⟩ := hp
    have hr := Nat.mod_lt u hv
    have hr₀ : 0 < u % v := by
      by_contra! hz
      have h := hc.gcd_eq_one
      rw [Nat.gcd_comm u v, Nat.gcd_rec, show u % v = 0 by omega, Nat.gcd_zero_left] at h
      omega
    have hd := Nat.div_pos hvu.le hv
    have hd' := Nat.div_le_self u v
    have hc' : v.Coprime (u % v) := by
      simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm v (u % v), ← Nat.gcd_rec v u,
        Nat.gcd_comm v u] using hc
    exact ⟨⟨⟨⟨hr₀, hr, by omega⟩, hc'⟩, by omega, by omega⟩,
      by rwa [Nat.mul_comm (u / v), Nat.add_comm, Nat.mod_add_div]⟩
  · rintro ⟨⟨u, v⟩, d⟩ hx
    simp only [mem_filter, mem_product, mem_Icc, mem_primitive] at hx
    have hvu := hx.1.1.1.2.1
    have hu : 0 < u := by omega
    have hdiv : (d * u + v) / u = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hu, Nat.div_eq_of_lt hvu, zero_add]
    have hmod : (d * u + v) % u = v := by
      rw [Nat.mul_comm d u, Nat.mul_add_mod, Nat.mod_eq_of_lt hvu]
    exact Prod.ext (Prod.ext rfl hmod) hdiv
  · rintro ⟨u, v⟩ _
    simp [Nat.mod_add_div, Nat.add_comm, Nat.mul_comm]
  · intros
    rfl

private lemma cost_boundary (N : ℕ) :
    (∑ p ∈ primitive N, areaCount N p.1 p.2) =
      ∑ d ∈ Icc 2 N, cost N d 1 := by
  have hs : (∑ p ∈ primitive N, cost N p.1 p.2) =
      (∑ p ∈ primitive N, areaCount N p.1 p.2) +
      ∑ p ∈ (primitive N).filter (fun p => 1 < p.2), cost N p.1 p.2 := by
    rw [← cost_children, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have h := (mem_primitive.mp hp).1
    exact cost_step (by omega)
  rw [← Nat.add_right_cancel_iff, ← hs, add_comm, sum_filter, ← sum_filter]
  calc
    _ = (∑ p ∈ (primitive N).filter (fun p => 1 < p.2), cost N p.1 p.2) +
          ∑ p ∈ (primitive N).filter (fun p => ¬1 < p.2), cost N p.1 p.2 := by
      rw [sum_filter_add_sum_filter_not]
    _ = _ := by
      congr 1
      refine sum_bij' (fun p _ => p.1) (fun d _ => (d, 1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_primitive] at hp
        exact mem_Icc.mpr ⟨by omega, hp.1.1.2.2⟩
      · intro d hd
        rw [mem_Icc] at hd
        simp [mem_primitive, hd.2, show 1 < d by omega]
      · intro p hp
        simp only [mem_filter, mem_primitive] at hp
        exact Prod.ext rfl (by omega)
      · intros; rfl
      · intro p hp
        simp only [mem_filter, mem_primitive] at hp
        rw [show p.2 = 1 by omega]

/-- First moment of the Euclidean algorithm, in terms of primitive continuant states. -/
private lemma length_count (N : ℕ) (hN : 1 ≤ N) :
    (L (N - 1)).length = areaCount N 1 0 + areaCount N 1 1 +
      2 * ∑ p ∈ primitive N, areaCount N p.1 p.2 := by
  rw [L_length_eq, cost_boundary]
  have h₀ : cost N 1 0 = ∑ p ∈ tri N, (cfList p.2 p.1).length := by
    unfold cost region
    rw [filter_true_of_mem]
    intro p hp
    simpa using (mem_tri.mp hp).2.2
  have h₁ := cost_step (N := N) (u := 1) (v := 0) Nat.one_pos
  have h₂ := cost_step (N := N) (u := 1) (v := 1) Nat.one_pos
  simp only [mul_one, add_zero] at h₁ h₂
  have hsplit : (∑ d ∈ Icc 1 N, cost N d 1) = cost N 1 1 + ∑ d ∈ Icc 2 N, cost N d 1 := by
    have hh : Icc 1 N = Ico 1 (N + 1) := by ext d; simp
    rw [hh, sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
  have hshift : (∑ d ∈ Icc 1 N, cost N (d + 1) 1) = ∑ d ∈ Icc 2 N, cost N d 1 := by
    have hh : Icc 1 N = Ico 1 (N + 1) := by ext d; simp
    rw [hh, show (fun d => cost N (d + 1) 1) = (fun d => cost N (1 + d) 1) by
      ext d; rw [Nat.add_comm d 1], sum_Ico_add (fun d => cost N d 1) 1 (N + 1) 1]
    have hh' : Ico (1 + 1) (N + 1 + 1) = Icc 2 (N + 1) := by ext d; simp
    rw [hh', sum_Icc_succ_top (by omega : 2 ≤ N + 1), cost_zero (Nat.lt_succ_self N), add_zero]
  rw [hsplit] at h₁
  rw [hshift] at h₂
  rw [← h₀, h₁, h₂]
  omega


private lemma areaCount_eq {N u v : ℕ} (hu : 0 < u) :
    areaCount N u v = ∑ a ∈ Icc 1 (N / (u + v)), (N - (u + v) * a) / u := by
  let m := N / (u + v)
  let t (a : ℕ) := (N - (u + v) * a) / u
  let s := (Icc 1 m ×ˢ Icc 1 N).filter (fun p => p.2 ≤ t p.1)
  have hcard : (region N u v).card = s.card := by
    refine card_bij' (fun p _ => (p.2, p.1 - p.2))
      (fun p _ => (p.1 + p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨b, a⟩ hp
      obtain ⟨ha, hab, h⟩ := (mem_region hu).mp hp
      have hb := (mem_tri.mp (mem_filter.mp hp).1).2.2
      have hd : (u + v) * a + (b - a) * u ≤ N := by
        calc
          _ = u * ((b - a) + a) + v * a := by ring
          _ ≤ N := by rwa [Nat.sub_add_cancel hab.le]
      simp only [s, mem_filter, mem_product, mem_Icc, m, t]
      refine ⟨⟨⟨ha, ?_⟩, by omega, by omega⟩, ?_⟩
      · exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
      · exact (Nat.le_div_iff_mul_le hu).2 (by omega)
    · rintro ⟨a, k⟩ hp
      simp only [s, mem_filter, mem_product, mem_Icc, m, t] at hp
      obtain ⟨⟨⟨ha, hma⟩, hk, _⟩, h⟩ := hp
      have hma' := (Nat.le_div_iff_mul_le (show 0 < u + v by omega)).1 hma
      have hk' := (Nat.le_div_iff_mul_le hu).1 h
      refine (mem_region hu).mpr ⟨ha, by omega, ?_⟩
      calc
        _ = (u + v) * a + k * u := by ring
        _ ≤ N := by rw [Nat.mul_comm a] at hma'; omega
    · rintro ⟨b, a⟩ hp
      have := (mem_region hu).mp hp
      exact Prod.ext (by dsimp; omega) rfl
    · rintro ⟨a, k⟩ _
      simp
  rw [areaCount, hcard, card_eq_sum_ones]
  dsimp only [s]
  rw [sum_filter, sum_product]
  change (∑ a ∈ Icc 1 m, ∑ k ∈ Icc 1 N, if k ≤ t a then (1 : ℕ) else 0) = ∑ a ∈ Icc 1 m, t a
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  have ht : t a ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  have he : (Icc 1 N).filter (fun k => k ≤ t a) = Icc 1 (t a) := by
    apply Finset.ext
    intro k
    simp only [mem_filter, mem_Icc]
    omega
  rw [he]
  simp

private lemma sum_Icc_cast (m : ℕ) :
    ∑ a ∈ Icc 1 m, (a : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega) (fun a : ℕ => (a : ℝ)), ih]
    push_cast
    ring

private lemma cast_div_bounds (n d : ℕ) (hd : 0 < d) :
    (n / d : ℕ) * (d : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ ((n / d : ℕ) + 1 : ℝ) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · have h := (Nat.lt_mul_div_succ n hd).le
    rw [Nat.mul_comm d] at h
    exact_mod_cast h

private noncomputable def weight (u v : ℕ) : ℝ := 1 / ((u : ℝ) * ((u : ℝ) + v))

/-- The area estimate for a right triangle with intercepts `N/u` and `N/(u+v)`. -/
private lemma area_error {N u v : ℕ} (hu : 0 < u) (huN : u ≤ N) (hv : v ≤ u) :
    0 ≤ (N : ℝ) ^ 2 / 2 * weight u v - areaCount N u v ∧
    (N : ℝ) ^ 2 / 2 * weight u v - areaCount N u v ≤ 3 * ((N : ℝ) / u) := by
  let A := u + v
  let m := N / A
  let t : ℝ := (N : ℝ) / A
  let y : ℝ := (A : ℝ) / u
  let z (a : ℕ) : ℝ := (N : ℝ) / u - y * a
  have hA : 0 < A := by dsimp [A]; omega
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy₂ : y ≤ 2 := by
    apply (div_le_iff₀ huR).2
    have hh : A ≤ 2 * u := by dsimp [A]; omega
    exact_mod_cast hh
  have hm : (m : ℝ) ≤ t ∧ t ≤ (m : ℝ) + 1 := by
    simpa only [m, t, le_div_iff₀ hAR, div_le_iff₀ hAR] using cast_div_bounds N A hA
  have hm₁ : (m : ℝ) ≤ (N : ℝ) / u := by
    apply hm.1.trans
    exact div_le_div_of_nonneg_left (by positivity) huR (by exact_mod_cast Nat.le_add_right u v)
  have hNu : 1 ≤ (N : ℝ) / u := (le_div_iff₀ huR).2 (by simpa using (show (u : ℝ) ≤ N by exact_mod_cast huN))
  have hz (a : ℕ) (ha : a ∈ Icc 1 m) :
      ((N - A * a) / u : ℕ) ≤ z a ∧ z a ≤ ((N - A * a) / u : ℕ) + 1 := by
    have ha' := (Nat.le_div_iff_mul_le hA).1 (mem_Icc.mp ha).2
    have hd := cast_div_bounds (N - A * a) u hu
    rw [Nat.cast_sub (by simpa [Nat.mul_comm] using ha'), Nat.cast_mul] at hd
    have ht : z a * (u : ℝ) = (N : ℝ) - (A : ℝ) * a := by
      dsimp [z, y]
      field_simp
    constructor
    · apply (mul_le_mul_iff_left₀ huR).1
      simpa only [ht] using hd.1
    · apply (mul_le_mul_iff_left₀ huR).1
      simpa only [ht] using hd.2
  have hsum : (∑ a ∈ Icc 1 m, z a) =
      (m : ℝ) * ((N : ℝ) / u) - y * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    simp only [z, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, sum_Icc_cast]
    ring
  have hlow : (areaCount N u v : ℝ) ≤ ∑ a ∈ Icc 1 m, z a := by
    rw [areaCount_eq hu, Nat.cast_sum]
    exact sum_le_sum fun a ha => (hz a ha).1
  have hhigh : (∑ a ∈ Icc 1 m, z a) ≤ (areaCount N u v : ℝ) + m := by
    calc
      _ ≤ ∑ a ∈ Icc 1 m, (((N - A * a) / u : ℕ) + (1 : ℝ)) :=
        sum_le_sum fun a ha => (hz a ha).2
      _ = _ := by
        rw [sum_add_distrib, ← Nat.cast_sum, ← areaCount_eq hu]
        simp
  have hdiff : (N : ℝ) ^ 2 / 2 * weight u v - (∑ a ∈ Icc 1 m, z a) =
      y / 2 * ((t - (m : ℝ)) ^ 2 + m) := by
    rw [hsum]
    unfold weight
    have hcast : (A : ℝ) = (u : ℝ) + v := by simp [A]
    rw [← hcast]
    dsimp [t, y]
    field_simp
    ring
  have hsq : (t - (m : ℝ)) ^ 2 ≤ 1 := by
    have hh : 0 ≤ t - (m : ℝ) ∧ t - (m : ℝ) ≤ 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
    nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
  have he₁ : 0 ≤ y / 2 * ((t - (m : ℝ)) ^ 2 + m) := by positivity
  have he₂ : y / 2 * ((t - (m : ℝ)) ^ 2 + m) ≤ 1 + m :=
    calc
      _ ≤ 1 * (1 + (m : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      _ = _ := one_mul _
  constructor <;> linarith


private lemma sum_multiples {M : Type*} [AddCommMonoid M] (N d : ℕ) (hd : 0 < d)
    (f : ℕ × ℕ → M) :
    (∑ p ∈ (tri N).filter (fun p => d ∣ p.1 ∧ d ∣ p.2), f p) =
      ∑ p ∈ tri (N / d), f (d * p.1, d * p.2) := by
  refine sum_bij' (fun p _ => (p.1 / d, p.2 / d))
    (fun p _ => (d * p.1, d * p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, hd₁, hd₂⟩ := mem_filter.mp hp
    obtain ⟨hp₂, hlt, hN⟩ := mem_tri.mp hp
    have he₁ := Nat.mul_div_cancel' hd₁
    have he₂ := Nat.mul_div_cancel' hd₂
    apply mem_tri.mpr
    refine ⟨?_, ?_, Nat.div_le_div_right hN⟩
    · change 0 < p.2 / d
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, mul_zero] at he₂
      omega
    · apply (Nat.mul_lt_mul_left hd).1
      rwa [he₂, he₁]
  · intro p hp
    obtain ⟨hp₂, hlt, hN⟩ := mem_tri.mp hp
    apply mem_filter.mpr
    refine ⟨mem_tri.mpr ⟨Nat.mul_pos hd hp₂, (Nat.mul_lt_mul_left hd).2 hlt, ?_⟩,
      dvd_mul_right _ _, dvd_mul_right _ _⟩
    simpa only [Nat.mul_comm d] using (Nat.le_div_iff_mul_le hd).1 hN
  · intro p hp
    obtain ⟨_, hd₁, hd₂⟩ := mem_filter.mp hp
    exact Prod.ext (Nat.mul_div_cancel' hd₁) (Nat.mul_div_cancel' hd₂)
  · intro p _
    exact Prod.ext (Nat.mul_div_cancel_left _ hd) (Nat.mul_div_cancel_left _ hd)
  · intro p hp
    obtain ⟨_, hd₁, hd₂⟩ := mem_filter.mp hp
    rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]

private lemma sum_divisors_tri {M : Type*} [AddCommMonoid M] (N : ℕ)
    (g : ℕ → (ℕ × ℕ) → M) :
    (∑ p ∈ tri N, ∑ d ∈ (p.1.gcd p.2).divisors, g d p) =
      ∑ d ∈ Icc 1 N, ∑ p ∈ tri (N / d), g d (d * p.1, d * p.2) := by
  have he (p : ℕ × ℕ) (hp : p ∈ tri N) :
      (p.1.gcd p.2).divisors = (Icc 1 N).filter (fun d => d ∣ p.1 ∧ d ∣ p.2) := by
    have ⟨hp₂, hl, hN⟩ := mem_tri.mp hp
    have hpg : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_right _ hp₂
    apply Finset.ext
    intro d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.2 hp₂, (Nat.le_of_dvd (by omega) hd.1).trans hN⟩, hd⟩
    · exact fun h => ⟨h.2, hpg.ne'⟩
  calc
    _ = ∑ p ∈ tri N, ∑ d ∈ Icc 1 N, if d ∣ p.1 ∧ d ∣ p.2 then g d p else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [he p hp, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      exact sum_multiples N d (mem_Icc.mp hd).1 (g d)

private noncomputable def fullWeight (N : ℕ) : ℝ := ∑ p ∈ tri N, weight p.1 p.2

private noncomputable def coprimeWeight (N : ℕ) : ℝ := ∑ p ∈ primitive N, weight p.1 p.2

private noncomputable def muWeight (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2

private lemma weight_scale (d u v : ℕ) :
    weight (d * u) (d * v) = ((d : ℝ) ^ 2)⁻¹ * weight u v := by
  unfold weight
  push_cast
  rw [show ((d : ℝ) * u) * ((d : ℝ) * u + (d : ℝ) * v) =
    (d : ℝ) ^ 2 * ((u : ℝ) * ((u : ℝ) + v)) by ring]
  simp [mul_inv_rev, mul_comm]

private lemma coprimeWeight_eq (N : ℕ) :
    coprimeWeight N = ∑ d ∈ Icc 1 N, muWeight d * fullWeight (N / d) := by
  have hmu (m : ℕ) : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if m = 1 then 1 else 0 := by
    have he := congrArg (fun (f : ArithmeticFunction ℤ) => f m)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at he
    exact_mod_cast he
  unfold coprimeWeight primitive
  rw [sum_filter]
  calc
    _ = ∑ p ∈ tri N, ∑ d ∈ (p.1.gcd p.2).divisors,
        (ArithmeticFunction.moebius d : ℝ) * weight p.1 p.2 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_mul, hmu]
      simp only [Nat.coprime_iff_gcd_eq_one]
      split_ifs <;> simp
    _ = _ := by
      rw [sum_divisors_tri]
      apply sum_congr rfl
      intro d _
      unfold fullWeight muWeight
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [weight_scale]
      ring


private lemma log_steps {j : ℕ} (hj : 0 < j) :
    1 / ((j : ℝ) + 1) ≤ Real.log (j + 1 : ℝ) - Real.log j ∧
    Real.log (j + 1 : ℝ) - Real.log j ≤ 1 / (j : ℝ) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hj₁ : 0 < (j : ℝ) + 1 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hjR hj₁)
  have hu := Real.log_le_sub_one_of_pos (div_pos hj₁ hjR)
  rw [Real.log_div hjR.ne' hj₁.ne',
    show (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) by field_simp; ring] at hl
  rw [Real.log_div hj₁.ne' hjR.ne',
    show ((j : ℝ) + 1) / j - 1 = 1 / (j : ℝ) by field_simp; ring] at hu
  exact ⟨by linarith, hu⟩

private lemma row_weight {u : ℕ} (hu : 0 < u) :
    Real.log 2 / (u : ℝ) - 1 / (u : ℝ) ^ 2 ≤ ∑ v ∈ Ico 1 u, weight u v ∧
    (∑ v ∈ Ico 1 u, weight u v) ≤ Real.log 2 / (u : ℝ) := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have he : (∑ v ∈ Ico 1 u, weight u v) =
      (∑ j ∈ Ico (u + 1) (2 * u), 1 / (j : ℝ)) / (u : ℝ) := by
    unfold weight
    rw [Nat.add_comm u 1, two_mul,
      ← sum_Ico_add (fun j : ℕ => 1 / (j : ℝ)) 1 u u, sum_div]
    apply sum_congr rfl
    intro v _
    push_cast
    simp [div_eq_mul_inv, mul_inv_rev]
  have htel : (∑ j ∈ Ico u (2 * u), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))) =
      Real.log 2 := by
    rw [sum_Ico_sub (fun j : ℕ => Real.log (j : ℝ)) (by omega : u ≤ 2 * u)]
    push_cast
    rw [Real.log_mul (by norm_num) huR.ne', add_sub_cancel_right]
  have hlow : Real.log 2 ≤ 1 / (u : ℝ) + ∑ j ∈ Ico (u + 1) (2 * u), 1 / (j : ℝ) := by
    rw [← sum_eq_sum_Ico_succ_bot (by omega : u < 2 * u) (fun j : ℕ => 1 / (j : ℝ)), ← htel]
    apply sum_le_sum
    intro j hj
    have h := (mem_Ico.mp hj).1
    push_cast
    exact (log_steps (by omega)).2
  have hupp : (∑ j ∈ Ico (u + 1) (2 * u), 1 / (j : ℝ)) ≤ Real.log 2 := by
    calc
      _ ≤ ∑ j ∈ Ico (u + 1) (2 * u + 1), 1 / (j : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [mem_Ico] at *
          omega
        · intros
          positivity
      _ = ∑ j ∈ Ico u (2 * u), 1 / ((j : ℝ) + 1) := by
        rw [← sum_Ico_add (fun j : ℕ => 1 / (j : ℝ)) u (2 * u) 1]
        apply sum_congr rfl
        intro j _
        push_cast
        rw [add_comm]
      _ ≤ Real.log 2 := by
        rw [← htel]
        apply sum_le_sum
        intro j hj
        have h := (mem_Ico.mp hj).1
        push_cast
        exact (log_steps (by omega)).1
  rw [he]
  refine ⟨?_, div_le_div_of_nonneg_right hupp huR.le⟩
  have h := div_le_div_of_nonneg_right hlow huR.le
  rw [add_div, div_div, ← pow_two] at h
  linarith

private lemma harmonic_eq (N : ℕ) : (harmonic N : ℝ) = ∑ b ∈ Icc 1 N, 1 / (b : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonic_succ, Rat.cast_add, ih, sum_Icc_succ_top (by omega)]
    simp [one_div]

private lemma fullWeight_bounds (N : ℕ) :
    -(Real.pi ^ 2 / 6) ≤ fullWeight N - Real.log 2 * (harmonic N : ℝ) ∧
    fullWeight N - Real.log 2 * (harmonic N : ℝ) ≤ 0 := by
  have hu (b : ℕ) (hb : b ∈ Icc 1 N) := row_weight (mem_Icc.mp hb).1
  have hl := sum_le_sum (fun b hb => (hu b hb).1)
  have hhi := sum_le_sum (fun b hb => (hu b hb).2)
  have hz : (∑ b ∈ Icc 1 N, 1 / (b : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (by intros; positivity)
  rw [sum_sub_distrib] at hl
  simp_rw [div_eq_mul_inv, ← mul_sum, ← one_div, ← harmonic_eq] at hl hhi
  rw [fullWeight, sum_tri]
  constructor <;> linarith

private lemma log_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) :=
  log_atTop.eventually_gt_atTop 0

private lemma fullWeight_tendsto :
    Tendsto (fun N : ℕ => fullWeight N / Real.log N) atTop (𝓝 (Real.log 2)) := by
  have h0 := Real.tendsto_harmonic_sub_log.div_atTop log_atTop
  have h1 : Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
    simpa using ((h0.const_add 1).congr' (log_eventually_pos.mono fun N h => by
      field_simp [h.ne']
      ring))
  have he := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun N => (fullWeight_bounds N).1)
    (Eventually.of_forall fun N => (fullWeight_bounds N).2) log_atTop
  simpa using ((h1.const_mul (Real.log 2)).add he).congr (fun N => by
    ring)

private lemma fullWeight_mono : Monotone fullWeight := by
  intro m n h
  unfold fullWeight
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => by
    rw [mem_tri] at hp ⊢
    omega) (by intro p _ _; unfold weight; positivity)

private lemma fullWeight_nonneg (N : ℕ) : 0 ≤ fullWeight N :=
  sum_nonneg (fun p _ => by unfold weight; positivity)

private lemma fullWeight_zero : fullWeight 0 = 0 := by simp [fullWeight, tri]

private lemma fullWeight_div_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => fullWeight (N / d) / Real.log N) atTop (𝓝 (Real.log 2)) := by
  have hdiv : Tendsto (fun N : ℕ => N / d) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop (b * d)).mono (fun N hN => (Nat.le_div_iff_mul_le hd).2 hN)
  have hlogs : ∀ᶠ N : ℕ in atTop,
      -Real.log ((2 * d : ℕ) : ℝ) ≤ Real.log ((N / d : ℕ) : ℝ) - Real.log N ∧
        Real.log ((N / d : ℕ) : ℝ) - Real.log N ≤ 0 := by
    filter_upwards [hdiv.eventually_ge_atTop 1] with N hN
    have hN' : 0 < (N / d : ℕ) := by omega
    have h_upper := Nat.div_le_self N d
    have h_lower : N ≤ (2 * d) * (N / d) := by
      have ha := Nat.lt_mul_div_succ N hd
      have hb : N / d + 1 ≤ 2 * (N / d) := by omega
      exact ha.le.trans (by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d hb)
    have h_upper' := Real.log_le_log
      (by exact_mod_cast hN' : (0 : ℝ) < ((N / d : ℕ) : ℝ))
      (by exact_mod_cast h_upper : ((N / d : ℕ) : ℝ) ≤ (N : ℝ))
    have h_lower' := Real.log_le_log
      (by exact_mod_cast hN'.trans_le h_upper : 0 < (N : ℝ))
      (show (N : ℝ) ≤ (((2 * d) * (N / d) : ℕ) : ℝ) by exact_mod_cast h_lower)
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (show 0 < 2 * d by omega).ne')
      (by exact_mod_cast hN'.ne')] at h_lower'
    constructor <;> linarith
  have hratio : Tendsto (fun N : ℕ => Real.log ((N / d : ℕ) : ℝ) / Real.log N) atTop (𝓝 1) := by
    have hz := tendsto_bdd_div_atTop_nhds_zero (hlogs.mono fun _ h => h.1)
      (hlogs.mono fun _ h => h.2) log_atTop
    simpa using (hz.const_add 1).congr' (log_eventually_pos.mono fun n hn => by
      field_simp [hn.ne']
      ring)
  simpa using ((fullWeight_tendsto.comp hdiv).mul hratio).congr'
    (((log_atTop.comp hdiv).eventually_gt_atTop 0).mono fun n hn => by
      change 0 < Real.log ((n / d : ℕ) : ℝ) at hn
      simp only [Function.comp_apply]
      field_simp [hn.ne'])

private lemma abs_muWeight (d : ℕ) : |muWeight d| ≤ 1 / (d : ℝ) ^ 2 := by
  rw [muWeight, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private lemma tsum_muWeight : (∑' d, muWeight d) = 6 / Real.pi ^ 2 := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_one_mul_Lseries_moebius hre
  rw [LSeries_one_eq_riemannZeta hre, riemannZeta_two] at h
  have he : LSeries (fun d => (ArithmeticFunction.moebius d : ℂ)) 2 =
      ((∑' d, muWeight d) : ℂ) := by
    simp only [LSeries]
    apply tsum_congr
    intro d
    by_cases hd : d = 0
    · simp [hd, LSeries.term, muWeight]
    · simp [LSeries.term, hd, muWeight]
  rw [he] at h
  have hr : Real.pi ^ 2 / 6 * (∑' d, muWeight d) = 1 := by exact_mod_cast h
  calc
    _ = 1 / (Real.pi ^ 2 / 6) := by
      apply (eq_div_iff (by positivity : Real.pi ^ 2 / 6 ≠ 0)).2
      linarith only [hr]
    _ = _ := by ring

/-- Möbius inversion removes the common divisor of the two continuants. -/
private lemma coprimeWeight_tendsto :
    Tendsto (fun N : ℕ => coprimeWeight N / Real.log N) atTop
      (𝓝 (6 * Real.log 2 / Real.pi ^ 2)) := by
  have hs : Summable (fun d : ℕ => 2 * (1 / (d : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.mul_left _
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N d => muWeight d * (fullWeight (N / d) / Real.log N))
    (g := fun d => muWeight d * Real.log 2) hs
    (fun d => by
      by_cases hd : d = 0
      · subst d; simp [muWeight]
      · exact (fullWeight_div_tendsto (Nat.pos_of_ne_zero hd)).const_mul _) ?_
  · rw [tsum_mul_right, tsum_muWeight,
      show 6 / Real.pi ^ 2 * Real.log 2 = 6 * Real.log 2 / Real.pi ^ 2 by ring] at ht
    apply ht.congr
    intro N
    rw [coprimeWeight_eq, sum_div]
    rw [tsum_eq_sum (s := Icc 1 N)]
    · apply sum_congr rfl
      intro d _
      ring
    · intro d hd
      rw [mem_Icc] at hd
      by_cases hd₀ : d = 0
      · simp [hd₀, muWeight]
      · rw [Nat.div_eq_of_lt (by omega), fullWeight_zero, zero_div, mul_zero]
  · filter_upwards [log_eventually_pos, fullWeight_tendsto.eventually_lt_const
      (show Real.log 2 < 2 by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith)] with N hN hb d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (fullWeight_nonneg _) hN.le)]
    have hb' : fullWeight (N / d) / Real.log N ≤ 2 :=
      (div_le_div_of_nonneg_right (fullWeight_mono (Nat.div_le_self N d)) hN.le).trans hb.le
    calc
      _ ≤ (1 / (d : ℝ) ^ 2) * 2 :=
        mul_le_mul (abs_muWeight d) hb' (div_nonneg (fullWeight_nonneg _) hN.le) (by positivity)
      _ = _ := mul_comm _ _


private lemma card_tri_le (N : ℕ) : (tri N).card ≤ N ^ 2 := by
  calc
    (tri N).card ≤ ((Icc 1 N) ×ˢ (Icc 1 N)).card := card_le_card (filter_subset _ _)
    _ = _ := by simp [pow_two]

private lemma areaCount_le (N u v : ℕ) : areaCount N u v ≤ N ^ 2 :=
  (card_le_card (filter_subset _ _)).trans (card_tri_le N)

private lemma sum_div_le (N : ℕ) :
    ∑ p ∈ tri N, (N : ℝ) / p.1 ≤ (N : ℝ) ^ 2 := by
  rw [sum_tri]
  calc
    _ ≤ ∑ _u ∈ Icc 1 N, (N : ℝ) := by
      apply sum_le_sum
      intro u hu
      have huR : 0 < (u : ℝ) := by exact_mod_cast (mem_Icc.mp hu).1
      change (∑ _k ∈ Ico 1 u, (N : ℝ) / u) ≤ _
      rw [sum_const, nsmul_eq_mul]
      have hcard : (Ico 1 u).card ≤ u := by simp
      calc
        _ ≤ (u : ℝ) * ((N : ℝ) / u) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp [pow_two, nsmul_eq_mul]

private lemma scaled_congr {f g : ℕ → ℝ} {a B C : ℝ}
    (h : Tendsto (fun n => g n / Real.log n) atTop (𝓝 a))
    (hb : ∀ᶠ n in atTop, B ≤ f n - g n ∧ f n - g n ≤ C) :
    Tendsto (fun n => f n / Real.log n) atTop (𝓝 a) := by
  have he := tendsto_bdd_div_atTop_nhds_zero (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2) log_atTop
  simpa using (h.add he).congr (fun n => by ring)

private def digits (N : ℕ) : ℕ := (L (N - 1)).length

private noncomputable def logEndpoint (N : ℕ) : ℝ := Real.log (q (digits N) : ℝ)

private noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) ^ 2 * Real.log N

private lemma scale_pos {N : ℕ} (h : 0 < Real.log (N : ℝ)) : 0 < scale N := by
  have hN : 0 < (N : ℝ) := by
    by_contra! hN
    have hh : (N : ℝ) = 0 := le_antisymm hN (by positivity)
    rw [hh, Real.log_zero] at h
    exact (lt_irrefl 0 h)
  exact mul_pos (pow_pos hN _) h

private lemma digits_tendsto :
    Tendsto (fun N => (digits N : ℝ) / scale N) atTop (𝓝 (6 * Real.log 2 / Real.pi ^ 2)) := by
  simp only [scale, ← div_div]
  refine scaled_congr (B := -6) (C := 2) coprimeWeight_tendsto ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : 0 < (N : ℝ) ^ 2 := by positivity
  have herr (p : ℕ × ℕ) (hp : p ∈ primitive N) :=
    area_error (by have := (mem_primitive.mp hp).1; omega : 0 < p.1)
      (mem_primitive.mp hp).1.2.2 (mem_primitive.mp hp).1.2.1.le
  let e (p : ℕ × ℕ) := (N : ℝ) ^ 2 / 2 * weight p.1 p.2 - (areaCount N p.1 p.2 : ℝ)
  have hlo : 0 ≤ ∑ p ∈ primitive N, e p := sum_nonneg fun p hp => (herr p hp).1
  have hhi : (∑ p ∈ primitive N, e p) ≤ 3 * (N : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ p ∈ primitive N, 3 * ((N : ℝ) / p.1) :=
        sum_le_sum fun p hp => (herr p hp).2
      _ ≤ ∑ p ∈ tri N, 3 * ((N : ℝ) / p.1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := by rw [← mul_sum]; linarith [sum_div_le N]
  dsimp only [e] at hlo hhi
  rw [sum_sub_distrib, ← mul_sum, ← coprimeWeight] at hlo hhi
  have he : (digits N : ℝ) = (areaCount N 1 0 : ℝ) + (areaCount N 1 1 : ℝ) +
      2 * ∑ p ∈ primitive N, (areaCount N p.1 p.2 : ℝ) := by
    exact_mod_cast length_count N hN
  have ha₀ : (areaCount N 1 0 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast areaCount_le N 1 0
  have ha₁ : (areaCount N 1 1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast areaCount_le N 1 1
  have ha₀' : 0 ≤ (areaCount N 1 0 : ℝ) := by positivity
  have ha₁' : 0 ≤ (areaCount N 1 1 : ℝ) := by positivity
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hN2]
    linarith only [he, hhi, ha₀', ha₁']
  · rw [sub_le_iff_le_add, div_le_iff₀ hN2]
    linarith only [he, hlo, ha₀, ha₁]

private lemma summable_log_div_sq :
    Summable (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ) ^ 2) := by
  have hs : Summable (fun d : ℕ => 2 * (1 / (d : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  apply hs.of_nonneg_of_le (fun d => div_nonneg (Real.log_natCast_nonneg d) (by positivity))
  intro d
  by_cases hd : d = 0
  · simp [hd]
  · have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have h := Real.log_le_rpow_div (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) < 1 / 2)
    calc
      _ ≤ ((d : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [show (d : ℝ) ^ (2 : ℕ) = (d : ℝ) ^ (2 : ℝ) by norm_num,
          div_right_comm, ← Real.rpow_sub hdR, show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num,
          Real.rpow_neg hdR.le]
        ring

private noncomputable def gcdConstant : ℝ := ∑' d : ℕ, Real.log (d : ℝ) / (d : ℝ) ^ 2

private lemma sum_log_gcd_le (N : ℕ) :
    ∑ p ∈ tri N, Real.log (p.1.gcd p.2 : ℝ) ≤ gcdConstant * (N : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ p ∈ tri N, ∑ d ∈ (p.1.gcd p.2).divisors, Real.log (d : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hg := Nat.gcd_pos_of_pos_right p.1 (mem_tri.mp hp).1
      exact single_le_sum (f := fun d : ℕ => Real.log d)
        (fun d _ => Real.log_natCast_nonneg d) (Nat.mem_divisors.mpr ⟨dvd_rfl, hg.ne'⟩)
    _ = ∑ d ∈ Icc 1 N, ((tri (N / d)).card : ℝ) * Real.log (d : ℝ) := by
      rw [sum_divisors_tri]
      simp [nsmul_eq_mul]
    _ ≤ ∑ d ∈ Icc 1 N, (Real.log (d : ℝ) / (d : ℝ) ^ 2) * (N : ℝ) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have h₁ : ((tri (N / d)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast card_tri_le (N / d)
      have h₂ : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
        apply (le_div_iff₀ hd').2
        exact_mod_cast Nat.div_mul_le_self N d
      calc
        _ ≤ ((N : ℝ) / d) ^ 2 * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_right (h₁.trans (pow_le_pow_left₀ (by positivity) h₂ _))
            (Real.log_natCast_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (summable_log_div_sq.sum_le_tsum _ (by intro d _; exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
        (by positivity)

private lemma sum_log_gap (N : ℕ) :
    ∑ p ∈ tri N, (Real.log (N : ℝ) - Real.log (p.1 : ℝ)) ≤ (N : ℝ) ^ 2 := by
  refine (sum_le_sum ?_).trans (sum_div_le N)
  intro p hp
  have h := mem_tri.mp hp
  have hpR : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he := Real.log_le_sub_one_of_pos (div_pos hNR hpR)
  rw [Real.log_div hNR.ne' hpR.ne'] at he
  linarith

private lemma log_count_error (N : ℕ) :
    -((1 + gcdConstant) * (N : ℝ) ^ 2) ≤
      logEndpoint N - ((tri N).card : ℝ) * Real.log N ∧
    logEndpoint N - ((tri N).card : ℝ) * Real.log N ≤ Real.log 2 * (N : ℝ) ^ 2 := by
  have he := endpoint_log_bounds N
  change _ ≤ logEndpoint N ∧ logEndpoint N ≤ _ at he
  have hlow := sum_log_gap N
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hlow
  have hg := sum_log_gcd_le N
  have hg' : ∑ p ∈ tri N, Real.log (p.2.gcd p.1 : ℝ) ≤ gcdConstant * (N : ℝ) ^ 2 := by
    simpa only [Nat.gcd_comm] using hg
  have hu : (∑ p ∈ tri N, (Real.log (p.1 : ℝ) + Real.log 2)) ≤
      ((tri N).card : ℝ) * (Real.log N + Real.log 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have ⟨h₂, hlt, hN⟩ := mem_tri.mp hp
    have h₁ : 0 < p.1 := by omega
    have hl := Real.log_le_log
      (show 0 < (p.1 : ℝ) by exact_mod_cast h₁)
      (show (p.1 : ℝ) ≤ N by exact_mod_cast hN)
    linarith only [hl]
  have hcard : ((tri N).card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast card_tri_le N
  have hc := mul_le_mul_of_nonneg_left hcard (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [sum_sub_distrib] at he
  constructor <;> linarith only [he.1, he.2, hlow, hg', hu, hc]

private lemma card_tri_tendsto :
    Tendsto (fun N => ((tri N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).const_sub 1).div_const 2
  simpa using ht.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN => by
    have hc : 2 * ((tri N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have he := congrArg (fun n : ℕ => (n : ℝ)) (card_tri N)
      push_cast [Nat.cast_sub hN] at he
      simpa using he
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
    field_simp [hNR]
    linarith [hc])

private lemma logEndpoint_tendsto :
    Tendsto (fun N => logEndpoint N / scale N) atTop (𝓝 (1 / 2)) := by
  simp only [scale, ← div_div]
  refine scaled_congr (B := -(1 + gcdConstant)) (C := Real.log 2)
    (g := fun N => (((tri N).card : ℝ) * Real.log N) / (N : ℝ) ^ 2) ?_ ?_
  · apply card_tri_tendsto.congr'
    filter_upwards [log_eventually_pos] with N hN
    field_simp [hN.ne']
  · filter_upwards [log_eventually_pos] with N hN
    have hh := scale_pos hN
    have hh' : 0 < (N : ℝ) ^ 2 := pos_of_mul_pos_left (by exact hh) hN.le
    rw [← sub_div, le_div_iff₀ hh', div_le_iff₀ hh']
    simpa only [neg_mul] using log_count_error N


private lemma scale_shift :
    Tendsto (fun n : ℕ => scale (n + 1) / scale n) atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).const_add 1
    simpa using ht.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
      field_simp [hn'])
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / Real.log n) atTop (𝓝 1) := by
    have hb : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ∧
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have h := log_steps (show 0 < n by omega)
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      exact ⟨(by positivity : 0 ≤ 1 / ((n : ℝ) + 1)).trans h.1,
        h.2.trans ((div_le_iff₀ (by positivity : 0 < (n : ℝ))).2 (by simpa using hnR))⟩
    have ht := tendsto_bdd_div_atTop_nhds_zero (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
      log_atTop
    simpa using (ht.const_add 1).congr' (log_eventually_pos.mono fun n hn => by
      push_cast
      field_simp [hn.ne']
      ring)
  simpa using ((hcast.pow 2).mul hlog).congr (fun n => by simp [scale, div_pow, mul_div_mul_comm])

private lemma tendsto_succ : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop b).mono (by omega)

private lemma scaled_shift {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => f n / scale n) atTop (𝓝 a)) :
    Tendsto (fun n => f (n + 1) / scale n) atTop (𝓝 a) := by
  have ht := (h.comp tendsto_succ).mul scale_shift
  simpa using ht.congr' (((log_atTop.comp tendsto_succ).eventually_gt_atTop 0).mono fun n hn => by
    have hn' : scale (n + 1) ≠ 0 := (scale_pos hn).ne'
    simp only [Function.comp_apply]
    field_simp [hn'])

private lemma ratio_tendsto {f g : ℕ → ℝ} {A B : ℝ} (hB : B ≠ 0)
    (hf : Tendsto (fun n => f n / scale n) atTop (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) atTop (𝓝 B)) :
    Tendsto (fun n => f n / g n) atTop (𝓝 (A / B)) := by
  apply (hf.div hg hB).congr'
  filter_upwards [log_eventually_pos] with n hn
  have hs : scale n ≠ 0 := (scale_pos hn).ne'
  change (f n / scale n) / (g n / scale n) = f n / g n
  by_cases hg' : g n = 0
  · simp [hg']
  · field_simp [hs, hg']

private lemma digits_mono : Monotone digits := by
  intro a b hab
  exact (L_prefix (Nat.sub_le_sub_right hab 1)).length_le

private lemma bracket_exists (n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ digits B ≤ n ∧ n < digits (B + 1) := by
  have h : ∃ b : ℕ, n < (L b).length := ⟨n + 1, (Nat.lt_succ_self n).trans_le (length_L_ge _)⟩
  let B := Nat.find h
  have hB : n < (L B).length := Nat.find_spec h
  have hB₀ : 0 < B := by
    by_contra! hh
    have he : B = 0 := by omega
    rw [he] at hB
    simp [L] at hB
  refine ⟨B, hB₀, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min h (show B - 1 < B by omega))
  · simpa [digits] using hB

private lemma logGrowth :
    Tendsto (fun n : ℕ => Real.log (q n : ℝ) / (n : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  choose B hB using bracket_exists
  have hBinf : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (digits b)] with n hn
    by_contra! h
    exact (not_lt_of_ge ((digits_mono (show B n + 1 ≤ b by omega)).trans hn)) (hB n).2.2
  have hconst : 6 * Real.log 2 / Real.pi ^ 2 ≠ 0 := by
    have hh := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have he : (1 / 2 : ℝ) / (6 * Real.log 2 / Real.pi ^ 2) =
      Real.pi ^ 2 / (12 * Real.log 2) := by
    have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hpi := Real.pi_pos.ne'
    field_simp
    norm_num
  have hlo := ratio_tendsto hconst logEndpoint_tendsto (scaled_shift digits_tendsto)
  have hhi := ratio_tendsto hconst (scaled_shift logEndpoint_tendsto) digits_tendsto
  rw [he] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hBinf) (hhi.comp hBinf) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hm := (hB n).2.1
    have hm' : (n : ℝ) ≤ digits (B n + 1) := by exact_mod_cast (hB n).2.2.le
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_le_log
      (show 0 < (q (digits (B n)) : ℝ) by exact_mod_cast q_pos (digits (B n)))
      (show (q (digits (B n)) : ℝ) ≤ q n by exact_mod_cast q_mono hm)
    exact (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hn' hm').trans
      (div_le_div_of_nonneg_right hl hn'.le)
  · filter_upwards [hBinf.eventually_ge_atTop 2] with n hn
    have hm : (digits (B n) : ℝ) ≤ n := by exact_mod_cast (hB n).2.1
    have hm' : 0 < (digits (B n) : ℝ) := by
      exact_mod_cast (show 0 < digits (B n) from (show 0 < B n - 1 by omega).trans_le
        (length_L_ge (B n - 1)))
    have hn' : 0 ≤ (n : ℝ) := by positivity
    have hl := Real.log_le_log
      (show 0 < (q n : ℝ) by exact_mod_cast q_pos n)
      (show (q n : ℝ) ≤ q (digits (B n + 1)) by exact_mod_cast q_mono (hB n).2.2.le)
    exact (div_le_div_of_nonneg_right hl hn').trans
      (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hm' hm)

private lemma solution_aux :
    Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) atTop
      (𝓝 (Real.exp (Real.pi ^ 2 / (12 * Real.log 2)))) := by
  apply ((Real.continuous_exp.tendsto _).comp logGrowth).congr
  intro n
  rw [a, Real.rpow_def_of_pos (by exact_mod_cast q_pos n)]
  simp only [Function.comp_apply]
  congr 1
  ring

end OMA.OeisA391715

theorem OMA.solution : type_of% @OMA.S_oeis_a391715.main := by
  exact OMA.OeisA391715.solution_aux
