import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2

/-! Uses the sweep counting argument of @b-ionut-r (#95356) and the
separating-shear reduction of @bennybuoy (#88460). The distinct-secant
injection uses the five-point cap and uniqueness on a pair of vertices. -/
namespace SecantSweep
open EuclideanGeometry
open scoped Classical

/-- In an ordered directed graph, some cut crosses quadratically many edges
in the ratio of the edge count to the vertex count. Each gap of length d
has at most twice the vertex count many directed edges of that length. -/
def H1 : Prop :=
  ∀ (α : Type) (V : Finset ℝ) (E : Finset α) (a b : α → ℝ) (η : ℝ), 0 < η →
    (∀ e ∈ E, a e ∈ V ∧ b e ∈ V ∧ a e ≠ b e) →
    Set.InjOn (fun e => (a e, b e)) (E : Set α) →
    η * (V.card : ℝ)^2 ≤ E.card →
    ∃ t : ℝ, η^2 / 16 * (V.card : ℝ)^2 ≤
      ((E.filter (fun e => min (a e) (b e) < t ∧ t < max (a e) (b e))).card : ℝ)

/-- For a fixed cut, each straddling middle pair yields a distinct line in
both secant families. Five-freeness bounds each supporting line to four points. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      ∀ (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
        (Q.filter (fun q => min (f q.2.1) (f q.2.2.1) < t ∧
          t < max (f q.2.1) (f q.2.2.1))).card ≤
        (sec (S.filter (fun p => f p < t)) ∩ sec (S.filter (fun p => t < f p))).card

-- Finite forbidden-slope argument adapted from DPS0340.

open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma few_small (V : Finset ℝ) (k : ℕ) (y : ℝ) :
    (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card ≤ k := by
  have key : ∀ z z' : ℝ, z ∈ V → y < z → z < z' →
      (V.filter (fun v => y < v ∧ v < z)).card < (V.filter (fun v => y < v ∧ v < z')).card := by
    intro z z' hzV hyz hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨z, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1, lt_trans hw.2.2 hlt⟩
    · simp only [Finset.mem_filter]; exact ⟨hzV, hyz, hlt⟩
    · simp
  have h := Finset.card_le_card_of_injOn
    (s := V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k))
    (t := Finset.range k) (fun z => (V.filter (fun v => y < v ∧ v < z)).card) ?_ ?_
  · simpa using h
  · intro z hz
    have := (Finset.mem_filter.mp hz).2.2
    simpa using this
  · intro z hz z' hz' he
    have hz1 := Finset.mem_filter.mp hz
    have hz1' := Finset.mem_filter.mp hz'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd he (ne_of_lt (key z z' hz1.1 hz1.2.1 hlt))
    · exact absurd he (ne_of_gt (key z' z hz1'.1 hz1'.2.1 hlt))

lemma pair_small {ι : Type*} (Q : Finset ι) (V : Finset ℝ) (lo hi : ι → ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Q, lo q ∈ V ∧ hi q ∈ V ∧ lo q < hi q)
    (hinj : Set.InjOn (fun q => (lo q, hi q)) (Q : Set ι)) :
    (Q.filter (fun q => (V.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card ≤ V.card * k := by
  calc _ ≤ ((V ×ˢ V).filter (fun yz : ℝ × ℝ => yz.1 < yz.2 ∧
          (V.filter (fun v => yz.1 < v ∧ v < yz.2)).card < k)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (lo q, hi q))
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, b, c⟩ := hmem q hq1
          show (lo q, hi q) ∈ (V ×ˢ V).filter _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a, b⟩, c, hq2⟩
        · exact hinj.mono (fun q hq => (Finset.mem_filter.mp hq).1)
    _ = ∑ y ∈ V, (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_filter]
    _ ≤ ∑ y ∈ V, k := Finset.sum_le_sum (fun y _ => few_small V k y)
    _ = V.card * k := by rw [Finset.sum_const, smul_eq_mul]

lemma sweep {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 12 ≤ ρ * n)
    (Q : Finset ι) (V : Finset ℝ) (hV : V.card ≤ n) (x0 x1 x2 x3 : ι → ℝ)
    (hmem : ∀ q ∈ Q, x0 q ∈ V ∧ x1 q ∈ V ∧ x2 q ∈ V ∧ x3 q ∈ V ∧
      x0 q < x1 q ∧ x1 q < x2 q ∧ x2 q < x3 q)
    (h01 : Set.InjOn (fun q => (x0 q, x1 q)) (Q : Set ι))
    (h12 : Set.InjOn (fun q => (x1 q, x2 q)) (Q : Set ι))
    (h23 : Set.InjOn (fun q => (x2 q, x3 q)) (Q : Set ι))
    (hQ : ρ * (n : ℝ) ^ 2 ≤ Q.card) :
    ∃ a b c : ℝ, ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤
      ((Q.filter (fun q => x0 q < a ∧ a < x1 q ∧ x1 q < b ∧ b < x2 q ∧
        x2 q < c ∧ c < x3 q)).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < n := by
    by_contra h; push Not at h; nlinarith
  set k := ⌊ρ * n / 6⌋₊ with hk
  have hk1 : ρ * n / 12 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * n / 6)
    rw [← hk] at this; linarith
  have hk2 : (k : ℝ) ≤ ρ * n / 6 := Nat.floor_le (by positivity)
  let g0 := fun q => (V.filter (fun v => x0 q < v ∧ v < x1 q)).card
  let g1 := fun q => (V.filter (fun v => x1 q < v ∧ v < x2 q)).card
  let g2 := fun q => (V.filter (fun v => x2 q < v ∧ v < x3 q)).card
  let Qg := Q.filter (fun q => k ≤ g0 q ∧ k ≤ g1 q ∧ k ≤ g2 q)
  have hB0 : (Q.filter (fun q => g0 q < k)).card ≤ V.card * k :=
    pair_small Q V x0 x1 k (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.2.2.1⟩) h01
  have hB1 : (Q.filter (fun q => g1 q < k)).card ≤ V.card * k :=
    pair_small Q V x1 x2 k (fun q hq => ⟨(hmem q hq).2.1, (hmem q hq).2.2.1,
      (hmem q hq).2.2.2.2.2.1⟩) h12
  have hB2 : (Q.filter (fun q => g2 q < k)).card ≤ V.card * k :=
    pair_small Q V x2 x3 k (fun q hq => ⟨(hmem q hq).2.2.1, (hmem q hq).2.2.2.1,
      (hmem q hq).2.2.2.2.2.2⟩) h23
  have hcov : Q ⊆ Qg ∪ (Q.filter (fun q => g0 q < k)) ∪ (Q.filter (fun q => g1 q < k)) ∪
      (Q.filter (fun q => g2 q < k)) := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_filter, Qg]
    by_cases a : k ≤ g0 q
    · by_cases b : k ≤ g1 q
      · by_cases c : k ≤ g2 q
        · exact Or.inl (Or.inl (Or.inl ⟨hq, a, b, c⟩))
        · exact Or.inr ⟨hq, by omega⟩
      · exact Or.inl (Or.inr ⟨hq, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hq, by omega⟩))
  have hcard : Q.card ≤ Qg.card + 3 * (V.card * k) := by
    have h := Finset.card_le_card hcov
    have u1 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k) ∪
      Q.filter (fun q => g1 q < k)) (Q.filter (fun q => g2 q < k))
    have u2 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k))
      (Q.filter (fun q => g1 q < k))
    have u3 := Finset.card_union_le Qg (Q.filter (fun q => g0 q < k))
    omega
  have hQg : ρ * (n : ℝ) ^ 2 / 2 ≤ (Qg.card : ℝ) := by
    have hc : (Q.card : ℝ) ≤ Qg.card + 3 * (V.card * k) := by exact_mod_cast hcard
    have hVk : (V.card : ℝ) * k ≤ n * (ρ * n / 6) :=
      mul_le_mul (by exact_mod_cast hV) hk2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  let P : ι → ℝ × ℝ × ℝ → Prop := fun q t => x0 q < t.1 ∧ t.1 < x1 q ∧ x1 q < t.2.1 ∧
    t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q
  have hsum : ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card =
      ∑ q ∈ Qg, ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∀ q ∈ Qg, k ^ 3 ≤ ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    intro q hq
    obtain ⟨-, a, b, c⟩ := Finset.mem_filter.mp hq
    have e : (V ×ˢ V ×ˢ V).filter (fun t => P q t) =
        (V.filter (fun v => x0 q < v ∧ v < x1 q)) ×ˢ (V.filter (fun v => x1 q < v ∧ v < x2 q)) ×ˢ
          (V.filter (fun v => x2 q < v ∧ v < x3 q)) := by
      ext ⟨t1, t2, t3⟩
      simp only [Finset.mem_filter, Finset.mem_product, P]
      tauto
    rw [e, Finset.card_product, Finset.card_product]
    calc k ^ 3 = k * (k * k) := by ring
      _ ≤ _ := Nat.mul_le_mul a (Nat.mul_le_mul b c)
  have hS : Qg.card * k ^ 3 ≤ ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card := by
    rw [hsum]
    calc Qg.card * k ^ 3 = ∑ q ∈ Qg, k ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hQpos : 0 < Q.card := by
    have : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQpos
  have hVne : (V ×ˢ V ×ˢ V).Nonempty := ⟨(x0 q0, x0 q0, x0 q0), by
    simp only [Finset.mem_product]; exact ⟨(hmem q0 hq0).1, (hmem q0 hq0).1, (hmem q0 hq0).1⟩⟩
  have hVpos : (0 : ℝ) < V.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (hmem q0 hq0).1⟩
  have hV3 : (V.card : ℝ) ^ 3 ≠ 0 := by positivity
  obtain ⟨t, -, hge⟩ := Finset.exists_le_of_sum_le hVne
    (f := fun _ => ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3)
    (g := fun t => ((Qg.filter (fun q => P q t)).card : ℝ)) (by
      rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]
      have e : ((V.card * (V.card * V.card) : ℕ) : ℝ) *
          (((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3) = (Qg.card : ℝ) * (k : ℝ) ^ 3 := by
        push_cast
        rw [mul_div_assoc', div_eq_iff hV3]; ring
      rw [e]
      exact_mod_cast hS)
  refine ⟨t.1, t.2.1, t.2.2, ?_⟩
  have hsub : (Qg.filter (fun q => P q t)).card ≤ (Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Qg, P] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  have h1 : ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 ≤
      ((Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card : ℝ) :=
    le_trans hge (by exact_mod_cast hsub)
  have h2 : ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤ ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hVn : (V.card : ℝ) ≤ n := by exact_mod_cast hV
    have hV3' : (V.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVn 3
    have hk3 : (ρ * n / 12) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk1 3
    calc ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (V.card : ℝ) ^ 3
        ≤ ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
      _ = (ρ * n ^ 2 / 2) * (ρ * n / 12) ^ 3 := by ring
      _ ≤ Qg.card * k ^ 3 := mul_le_mul hQg hk3 (by positivity) (Nat.cast_nonneg _)
  linarith

private theorem quantitative_sweep : H1 := by
  intro α V E a b η hη hmem hinj hE
  classical
  set n := V.card with hn
  let lo : α → ℝ := fun e => min (a e) (b e)
  let hi : α → ℝ := fun e => max (a e) (b e)
  have hlohi : ∀ e ∈ E, lo e ∈ V ∧ hi e ∈ V ∧ lo e < hi e := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hmem e he
    refine ⟨?_, ?_, ?_⟩
    · simp only [lo]; rcases min_choice (a e) (b e) with h | h <;> rw [h] <;> assumption
    · simp only [hi]; rcases max_choice (a e) (b e) with h | h <;> rw [h] <;> assumption
    · simp only [lo, hi]; exact min_lt_max.mpr h3
  set Q1 := E.filter (fun e => a e < b e) with hQ1
  set Q2 := E.filter (fun e => ¬ a e < b e) with hQ2
  have hinj1 : Set.InjOn (fun e => (lo e, hi e)) (Q1 : Set α) := by
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    simp only [lo, hi, min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le,
      max_eq_right h2.le] at h
    exact hinj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1 h
  have hinj2 : Set.InjOn (fun e => (lo e, hi e)) (Q2 : Set α) := by
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    have h1' : b e < a e := lt_of_le_of_ne (not_lt.mp h1)
      (fun h => (hmem e (Finset.mem_filter.mp he).1).2.2 h.symm)
    have h2' : b e' < a e' := lt_of_le_of_ne (not_lt.mp h2)
      (fun h => (hmem e' (Finset.mem_filter.mp he').1).2.2 h.symm)
    simp only [lo, hi, min_eq_right h1'.le, max_eq_left h1'.le, min_eq_right h2'.le,
      max_eq_left h2'.le, Prod.mk.injEq] at h
    exact hinj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1
      (Prod.ext h.2 h.1)
  have hcross : ∀ t, (E.filter (fun e => lo e < t ∧ t < hi e)) =
      E.filter (fun e => min (a e) (b e) < t ∧ t < max (a e) (b e)) := fun t => rfl
  by_cases hk0 : η * (n : ℝ) < 4
  · -- small case: a single edge suffices
    rcases E.eq_empty_or_nonempty with hE0 | ⟨e, he⟩
    · refine ⟨0, ?_⟩
      have : (E.card : ℝ) = 0 := by rw [hE0]; simp
      have hn0 : η * (n : ℝ) ^ 2 ≤ 0 := by linarith
      have : (n : ℝ) ^ 2 ≤ 0 := by
        by_contra hh; push Not at hh; nlinarith
      have : η ^ 2 / 16 * (n : ℝ) ^ 2 ≤ 0 := by
        have : (0 : ℝ) ≤ η ^ 2 / 16 := by positivity
        nlinarith
      exact this.trans (Nat.cast_nonneg _)
    · set t0 := (lo e + hi e) / 2 with ht0
      refine ⟨t0, ?_⟩
      have hlt := (hlohi e he).2.2
      have h1 : 1 ≤ (E.filter (fun x => min (a x) (b x) < t0 ∧ t0 < max (a x) (b x))).card := by
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
        refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_, ?_⟩⟩
        · show lo e < t0; rw [ht0]; linarith
        · show t0 < hi e; rw [ht0]; linarith
      have h2 : η ^ 2 / 16 * (n : ℝ) ^ 2 ≤ 1 := by
        have hn0 : (0 : ℝ) ≤ η * n := by positivity
        have : (η * n) ^ 2 ≤ 16 := by nlinarith
        nlinarith
      exact h2.trans (by exact_mod_cast h1)
  push Not at hk0
  have hnpos : (0 : ℝ) < n := by
    by_contra hh; push Not at hh; nlinarith
  set k := ⌊η * (n : ℝ) / 4⌋₊ with hk
  have hk1 : (k : ℝ) ≤ η * n / 4 := Nat.floor_le (by positivity)
  have hk2 : η * n / 4 - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (η * (n : ℝ) / 4); linarith
  have hkpos : 1 ≤ (k : ℝ) := by
    have : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast this
  have hk8 : η * n / 8 ≤ (k : ℝ) := by
    by_cases h8 : 8 ≤ η * (n : ℝ)
    · linarith
    · push Not at h8; linarith
  have hs1 := pair_small Q1 V lo hi k (fun e he => hlohi e (Finset.mem_filter.mp he).1) hinj1
  have hs2 := pair_small Q2 V lo hi k (fun e he => hlohi e (Finset.mem_filter.mp he).1) hinj2
  have hsmall : (E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card
      ≤ n * k + n * k := by
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs1 hs2))
    intro e he
    obtain ⟨heE, hg⟩ := Finset.mem_filter.mp he
    by_cases hab : a e < b e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hab⟩, hg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hab⟩, hg⟩)
  set G := E.filter (fun e => ¬ (V.filter (fun v => lo e < v ∧ v < hi e)).card < k) with hG
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)
  have hGcard : η * (n : ℝ) ^ 2 / 2 ≤ G.card := by
    have h1 : ((E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card : ℝ)
        ≤ n * k + n * k := by exact_mod_cast hsmall
    have h2 : ((E.filter (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card < k)).card : ℝ)
        + G.card = E.card := by exact_mod_cast hsplit
    have h3 : (n : ℝ) * k ≤ n * (η * n / 4) := mul_le_mul_of_nonneg_left hk1 hnpos.le
    nlinarith
  have hswap : ∑ e ∈ G, (V.filter (fun v => lo e < v ∧ v < hi e)).card =
      ∑ v ∈ V, (G.filter (fun e => lo e < v ∧ v < hi e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : G.card * k ≤ ∑ e ∈ G, (V.filter (fun v => lo e < v ∧ v < hi e)).card := by
    have := Finset.card_nsmul_le_sum G (fun e => (V.filter (fun v => lo e < v ∧ v < hi e)).card) k
      (fun e he => not_lt.mp (Finset.mem_filter.mp he).2)
    simpa [smul_eq_mul] using this
  rw [hswap] at hlow
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hnpos
  have hsumle : ∑ v ∈ V, ((G.card : ℝ) * k / n) ≤
      ∑ v ∈ V, ((G.filter (fun e => lo e < v ∧ v < hi e)).card : ℝ) := by
    rw [Finset.sum_const, ← hn, nsmul_eq_mul]
    have : ((G.card * k : ℕ) : ℝ) ≤
        ((∑ v ∈ V, (G.filter (fun e => lo e < v ∧ v < hi e)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlow
    push_cast at this
    rw [mul_div_cancel₀ _ hnpos.ne']
    exact this
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le hVne hsumle
  refine ⟨v, ?_⟩
  have e1 : (η * n ^ 2 / 2) * (η * n / 8) ≤ (G.card : ℝ) * k :=
    mul_le_mul hGcard hk8 (by positivity) (by positivity)
  have e2 : η ^ 2 / 16 * (n : ℝ) ^ 2 = (η * n ^ 2 / 2) * (η * n / 8) / n := by
    field_simp; ring
  have hsubG : G.filter (fun e => lo e < v ∧ v < hi e) ⊆
      E.filter (fun e => min (a e) (b e) < v ∧ v < max (a e) (b e)) :=
    fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
      (Finset.mem_filter.mp he).2⟩
  have hcard : ((G.filter (fun e => lo e < v ∧ v < hi e)).card : ℝ) ≤
      (E.filter (fun e => min (a e) (b e) < v ∧ v < max (a e) (b e))).card := by
    exact_mod_cast Finset.card_le_card hsubG
  rw [e2]
  calc (η * n ^ 2 / 2) * (η * n / 8) / n ≤ (G.card : ℝ) * k / n :=
        div_le_div_of_nonneg_right e1 hnpos.le
    _ ≤ _ := hv
    _ ≤ _ := hcard

private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

private theorem assemble : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2.H1 := by
  intro sweep lines η hη S Q _sec _χ five ordered unique dense
  obtain ⟨k, hk⟩ := exists_good_shear S
  let f : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + k • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  have inj : Set.InjOn f (S : Set ℝ²) := by
    intro p hp q hq he
    exact Classical.byContradiction (fun hn => hk p hp q hq hn he)
  let V := S.image f
  have hV : V.card = S.card := Finset.card_image_of_injOn inj
  let a := fun q : ℝ² × ℝ² × ℝ² × ℝ² => f q.2.1
  let b := fun q : ℝ² × ℝ² × ℝ² × ℝ² => f q.2.2.1
  have ends : ∀ q ∈ Q, a q ∈ V ∧ b q ∈ V ∧ a q ≠ b q := by
    intro q hq
    obtain ⟨_, hu, hv, _, _, _, _, huv, _⟩ := ordered q hq
    exact ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv,
      fun h => huv (inj hu hv h)⟩
  have pairs : Set.InjOn (fun q => (a q, b q)) (Q : Set _) := by
    intro q hq r hr he
    obtain ⟨_, hu, hv, _, _, _, _, huv, _⟩ := ordered q hq
    obtain ⟨_, hx, hy, _⟩ := ordered r hr
    have ex : q.2.1 = r.2.1 := inj hu hx (congrArg Prod.fst he)
    have ey : q.2.2.1 = r.2.2.1 := inj hv hy (congrArg Prod.snd he)
    apply unique q hq r hr
    have sub : ({q.2.1, q.2.2.1} : Finset ℝ²) ⊆
        {q.1, q.2.1, q.2.2.1, q.2.2.2} ∩ {r.1, r.2.1, r.2.2.1, r.2.2.2} := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h <;> subst p <;> simp [ex, ey]
    simpa [huv] using Finset.card_le_card sub
  obtain ⟨t, ht⟩ := sweep _ V Q a b η hη ends pairs (hV.symm ▸ dense)
  refine ⟨f, t, ?_⟩
  rw [hV] at ht
  exact ht.trans (by exact_mod_cast lines S Q five ordered unique f t)


private lemma det_on_line {a d x y z : ℝ²}
    (hx : x ∈ line[ℝ,a,d]) (hy : y ∈ line[ℝ,a,d]) (hz : z ∈ line[ℝ,a,d]) :
    (y 0 - x 0)*(z 1 - x 1) - (y 1 - x 1)*(z 0 - x 0) = 0 := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨u,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

private abbrev Quad := ℝ² × ℝ² × ℝ² × ℝ²

private lemma crossing : H2 := by
  classical
  intro S Q sec χ five ordered unique f t
  let F (q : Quad) : Finset ℝ² := {q.1,q.2.1,q.2.2.1,q.2.2.2}
  let lineOf (q : Quad) := line[ℝ,q.1,q.2.2.2]
  have cap (q : Quad) : (S.filter (fun p => p ∈ lineOf q)).card ≤ 4 := by
    by_contra! large
    obtain ⟨G, hG, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ lineOf q)).card by omega)
    apply five G (hG.trans (Finset.filter_subset ..)) hcard
    intro x hx y hy z hz
    exact det_on_line (Finset.mem_filter.mp (hG hx)).2 (Finset.mem_filter.mp (hG hy)).2
      (Finset.mem_filter.mp (hG hz)).2
  have trace (q : Quad) (hq : q ∈ Q) : F q = S.filter (fun p => p ∈ lineOf q) := by
    obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,s,u,_,_,_,hs,hu⟩ := ordered q hq
    have hs' : q.2.1 ∈ lineOf q := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨s, by rw [AffineMap.lineMap_apply_module,hs]⟩
    have hu' : q.2.2.1 ∈ lineOf q := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨u, by rw [AffineMap.lineMap_apply_module,hu]⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩
      · exact Finset.mem_filter.mpr ⟨hb,hs'⟩
      · exact Finset.mem_filter.mpr ⟨hc,hu'⟩
      · exact Finset.mem_filter.mpr ⟨hd,right_mem_affineSpan_pair ..⟩
    · simpa [F,hab,hac,had,hbc,hbd,hcd] using cap q
  let E := Q.filter (fun q => min (f q.2.1) (f q.2.2.1) < t ∧ t < max (f q.2.1) (f q.2.2.1))
  let Z := sec (S.filter (fun p => f p < t)) ∩ sec (S.filter (fun p => t < f p))
  have fit (q : Quad) (hq : q ∈ E) : lineOf q ∈ Z := by
    obtain ⟨hqQ,lo,hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,s,u,hs,hsu,hu,es,eu⟩ := ordered q hqQ
    have hline (x : ℝ²) (hx : x ∈ F q) := (Finset.mem_filter.mp (trace q hqQ ▸ hx)).2
    have pair {X : Finset ℝ²} {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
        (hxl : x ∈ F q) (hyl : y ∈ F q) : lineOf q ∈ sec X :=
      Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne (hline x hxl) (hline y hyl) hxy⟩
    let g (r : ℝ) := f q.1 + r * (f q.2.2.2 - f q.1)
    have gs : g s = f q.2.1 := by
      rw [es, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      dsimp [g]; ring
    have gu : g u = f q.2.2.1 := by
      rw [eu, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      dsimp [g]; ring
    have g0 : g 0 = f q.1 := by simp [g]
    have g1 : g 1 = f q.2.2.2 := by simp [g]
    rcases lt_trichotomy (f q.1) (f q.2.2.2) with h | h | h
    · have mono : StrictMono g := fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_right h' (sub_pos.mpr h)) _
      have ab := mono hs
      have bc := mono hsu
      have cd := mono hu
      rw [g0,gs] at ab
      rw [gs,gu] at bc
      rw [gu,g1] at cd
      rw [min_eq_left bc.le] at lo
      rw [max_eq_right bc.le] at hi
      exact Finset.mem_inter.mpr ⟨pair (Finset.mem_filter.mpr ⟨ha,ab.trans lo⟩)
        (Finset.mem_filter.mpr ⟨hb,lo⟩) hab (by simp [F]) (by simp [F]),
        pair (Finset.mem_filter.mpr ⟨hc,hi⟩) (Finset.mem_filter.mpr ⟨hd,hi.trans cd⟩) hcd
          (by simp [F]) (by simp [F])⟩
    · have eq : f q.2.1 = f q.2.2.1 := gs.symm.trans (by simpa [g,h] using gu)
      rw [eq,min_self] at lo
      rw [eq,max_self] at hi
      exact (lt_asymm lo hi).elim
    · have anti : StrictAnti g := fun _ _ h' => add_lt_add_right (mul_lt_mul_of_neg_right h' (sub_neg.mpr h)) _
      have ab := anti hs
      have bc := anti hsu
      have cd := anti hu
      rw [g0,gs] at ab
      rw [gs,gu] at bc
      rw [gu,g1] at cd
      rw [min_eq_right bc.le] at lo
      rw [max_eq_left bc.le] at hi
      exact Finset.mem_inter.mpr ⟨pair (Finset.mem_filter.mpr ⟨hc,lo⟩)
        (Finset.mem_filter.mpr ⟨hd,cd.trans lo⟩) hcd (by simp [F]) (by simp [F]),
        pair (Finset.mem_filter.mpr ⟨ha,hi.trans ab⟩) (Finset.mem_filter.mpr ⟨hb,hi⟩) hab
          (by simp [F]) (by simp [F])⟩
  apply Finset.card_le_card_of_injOn lineOf fit
  intro q hq r hr eq
  have hqQ := (Finset.mem_filter.mp hq).1
  have hrQ := (Finset.mem_filter.mp hr).1
  have same : F q = F r := by rw [trace q hqQ,trace r hrQ,eq]
  apply unique q hqQ r hrQ
  change 2 ≤ (F q ∩ F r).card
  rw [← same,Finset.inter_self]
  obtain ⟨_,_,_,_,h1,h2,h3,h4,h5,h6,_⟩ := ordered q hqQ
  simp [F,h1,h2,h3,h4,h5,h6]

end SecantSweep

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2.H1 :=
  SecantSweep.assemble SecantSweep.quantitative_sweep SecantSweep.crossing
