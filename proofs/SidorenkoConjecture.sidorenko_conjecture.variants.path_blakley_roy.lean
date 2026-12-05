import FormalConjectures.Wikipedia.SidorenkoConjecture

open Finset SimpleGraph

private def wkS {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] : ℕ → W → ℕ
  | 0, _ => 1
  | k + 1, x => ∑ y ∈ G.neighborFinset x, wkS G k y

theorem OMA.solution : type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy := by
  intro n _ W _ _ _ G _
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases n with _ | k
  · have h0 : (pathGraph 0).edgeFinset.card = 0 := card_eq_zero.mpr <|
      eq_empty_of_forall_notMem fun e _ => Sym2.ind (fun u _ => u.elim0) e
    have h1 : homCount (pathGraph 0) G = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun _ => RelHom.ext fun i => i.elim0⟩
    rw [h0, pow_zero, homDensity, h1]; simp
  · have hpe : (pathGraph (k + 1)).edgeFinset.card = k := by
      have he : (pathGraph (k + 1)).edgeFinset = univ.image fun i : Fin k => s(i.castSucc, i.succ) := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, mem_image, mem_univ, true_and, Sym2.eq_iff]
          refine ⟨fun h => h.elim (fun h => ⟨⟨u.1, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩⟩)
              (fun h => ⟨⟨v.1, by omega⟩, Or.inr ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩⟩),
            fun ⟨i, h⟩ => h.elim (fun ⟨h1, h2⟩ => Or.inl (by rw [← h1, ← h2]; simp))
              (fun ⟨h1, h2⟩ => Or.inr (by rw [← h1, ← h2]; simp))⟩
      rw [he, card_image_of_injective _ fun a b h => by
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact Fin.castSucc_injective _ h1
        · rw [Fin.ext_iff] at h1 h2; simp at h1 h2; omega, card_univ, Fintype.card_fin]
    let P (m : ℕ) (f : Fin (m + 1) → W) : Prop := ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)
    have hfib : ∀ m x, (univ.filter fun f : Fin (m + 1) → W => P m f ∧ f 0 = x).card = wkS G m x := by
      intro m; induction m with
      | zero =>
        intro x; refine card_eq_one.mpr ⟨fun _ => x, ?_⟩; ext f
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨_, h⟩ => funext fun i => by fin_cases i; exact h,
          fun h => h ▸ ⟨fun i => i.elim0, rfl⟩⟩
      | succ m ih =>
        intro x
        rw [card_eq_sum_card_fiberwise (f := fun f => f (Fin.succ 0)) (t := G.neighborFinset x) fun f hf => by
          simp only [mem_coe, mem_filter, mem_univ, true_and, mem_neighborFinset] at hf ⊢
          rw [← hf.2]; exact hf.1 0]
        refine sum_congr rfl fun y hy => ?_
        rw [← ih y]; rw [mem_neighborFinset] at hy
        refine card_nbij' Fin.tail (Fin.cons (α := fun _ => W) x) ?_ ?_ ?_ ?_
        · intro f hf; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
          exact ⟨fun i => by simpa only [Fin.tail, ← Fin.succ_castSucc] using hf.1.1 i.succ, hf.2⟩
        · intro g hg; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
          refine ⟨⟨Fin.cases (by simp [hg.2, hy]) fun j => by simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hg.1 j, rfl⟩,
            by simp [hg.2]⟩
        · intro f hf; simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf
          rw [← hf.1.2]; exact Fin.cons_self_tail f
        · intro g _; funext i; simp [Fin.tail]
    have hhc : homCount (pathGraph (k + 1)) G = ∑ x, wkS G k x := by
      have e : (pathGraph (k + 1) →g G) ≃ {f : Fin (k + 1) → W // P k f} :=
        ⟨fun φ => ⟨φ, fun i => φ.map_adj (by rw [pathGraph_adj]; left; simp)⟩,
         fun f => ⟨f.1, fun {u v} h => by
          rw [pathGraph_adj] at h; rcases h with h | h
          · let i : Fin k := ⟨u.1, by omega⟩; convert f.2 i using 2 <;> exact Fin.ext (by simp [i, h])
          · let i : Fin k := ⟨v.1, by omega⟩; convert (f.2 i).symm using 2 <;> exact Fin.ext (by simp [i, h])⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [homCount, Fintype.card_congr e, Fintype.card_subtype,
        card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      exact sum_congr rfl fun x _ => by rw [← hfib k x, filter_filter]
    have hL : homDensity (completeGraph (Fin 2)) G = (∑ c : W, (G.degree c : ℝ)) / (N : ℝ) ^ 2 := by
      rw [homDensity, SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
        ← G.sum_degrees_eq_twice_card_edges]; simp only [Fintype.card_fin, ← hN]; push_cast; ring
    have hR : homDensity (pathGraph (k + 1)) G = (∑ x, (wkS G k x : ℝ)) / (N : ℝ) ^ (k + 1) := by
      rw [homDensity, hhc, Fintype.card_fin, ← hN]; push_cast; rfl
    rw [hpe, hL, hR]
    set D : ℝ := ∑ c : W, (G.degree c : ℝ) with hD
    have hD0 : 0 ≤ D := sum_nonneg fun _ _ => Nat.cast_nonneg _
    clear_value N D
    rcases k with _ | m
    · simp [wkS, ← hN, div_self hNpos.ne']
    have hdc (F : W → ℝ) : ∑ x, ∑ y ∈ G.neighborFinset x, F y = ∑ y, (G.degree y : ℝ) * F y := by
      rw [sum_comm' (t' := univ) (s' := fun y => G.neighborFinset y)]
      · exact sum_congr rfl fun y _ => by rw [sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      · intro x y; simp [mem_neighborFinset, G.adj_comm]
    rw [show (∑ x, (wkS G (m + 1) x : ℝ)) = ∑ y, (G.degree y : ℝ) * wkS G m y by
      rw [← hdc fun y => (wkS G m y : ℝ)]; exact sum_congr rfl fun x _ => by simp [wkS]]
    rcases hD0.eq_or_lt with hz | hDpos
    · rw [← hz, zero_div, zero_pow (by omega)]
      exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have hkey (w p q : ℝ) (hw : 0 ≤ w) (hp : 0 < p) (hq : 0 < q) :
        w * (Real.log p - Real.log q) ≤ w * (p / q - 1) :=
      mul_le_mul_of_nonneg_left (by rw [← Real.log_div hp.ne' hq.ne']; exact Real.log_le_sub_one_of_pos (div_pos hp hq)) hw
    have hwpos : ∀ j y, 0 < G.degree y → 0 < wkS G j y := fun j => by
      induction j with
      | zero => intro _ _; simp [wkS]
      | succ j ih =>
        intro y hy
        obtain ⟨z, hz⟩ : (G.neighborFinset y).Nonempty := by rw [← card_pos, G.card_neighborFinset_eq_degree]; exact hy
        have hz' : 0 < G.degree z := by
          rw [← G.card_neighborFinset_eq_degree, card_pos]; exact ⟨y, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hz).symm⟩
        exact (ih z hz').trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hz)
    have hA : (m : ℝ) * ∑ x, (G.degree x : ℝ) * Real.log (G.degree x) ≤
        ∑ x, (G.degree x : ℝ) * Real.log (wkS G m x) := by
      suffices ∀ k : ℕ, (k : ℝ) * ∑ x, (G.degree x : ℝ) * Real.log (G.degree x) ≤
          ∑ x, (G.degree x : ℝ) * Real.log (wkS G k x) from this m
      intro k; induction k with
      | zero => simp [wkS]
      | succ j ih =>
        have hstep (x : W) : (G.degree x : ℝ) * Real.log (G.degree x) +
            ∑ y ∈ G.neighborFinset x, Real.log (wkS G j y) ≤ (G.degree x : ℝ) * Real.log (wkS G (j + 1) x) := by
          rcases Nat.eq_zero_or_pos (G.degree x) with h0 | hpos
          · have : G.neighborFinset x = ∅ := by rw [← card_eq_zero, G.card_neighborFinset_eq_degree]; exact h0
            simp [this, h0]
          set d : ℝ := (G.degree x : ℝ) with hd; have hdpos : 0 < d := by rw [hd]; exact_mod_cast hpos
          have hm (y) (hy : y ∈ G.neighborFinset x) : 0 < G.degree y := by
            rw [← G.card_neighborFinset_eq_degree, card_pos]; exact ⟨x, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm⟩
          set A : ℝ := ∑ y ∈ G.neighborFinset x, (wkS G j y : ℝ) with hA'
          have hAeq : (wkS G (j + 1) x : ℝ) = A := by rw [hA']; simp [wkS]
          have hApos : 0 < A := by
            obtain ⟨z, hz⟩ : (G.neighborFinset x).Nonempty := by rw [← card_pos, G.card_neighborFinset_eq_degree]; exact hpos
            exact sum_pos' (fun _ _ => by positivity) ⟨z, hz, by exact_mod_cast hwpos j z (hm z hz)⟩
          have hs := sum_le_sum fun y hy => by
            simpa only [one_mul] using hkey 1 (wkS G j y) (A / d) zero_le_one (by exact_mod_cast hwpos j y (hm y hy)) (div_pos hApos hdpos)
          rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, G.card_neighborFinset_eq_degree,
            ← sum_div, ← hA'] at hs
          simp only [nsmul_eq_mul, ← hd] at hs
          rw [show A / (A / d) = d by field_simp, Real.log_div hApos.ne' hdpos.ne'] at hs
          rw [hAeq]; linarith
        have h := sum_le_sum fun x (_ : x ∈ univ) => hstep x
        rw [sum_add_distrib, hdc fun y => Real.log (wkS G j y)] at h; push_cast; linarith
    have hB : D * Real.log (D / N) ≤ ∑ x, (G.degree x : ℝ) * Real.log (G.degree x) := by
      have hs := sum_le_sum fun x (_ : x ∈ univ) => show (G.degree x : ℝ) * (Real.log (D / N) - Real.log (G.degree x)) ≤
          D / N - G.degree x by
        rcases Nat.eq_zero_or_pos (G.degree x) with h0 | hpos
        · simp [h0]; positivity
        · have hp : (0 : ℝ) < G.degree x := by exact_mod_cast hpos
          exact (hkey _ (D / N) _ hp.le (div_pos hDpos hNpos) hp).trans_eq (by field_simp)
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, ← hN, ← hD] at hs
      have : (N : ℝ) * (D / N) = D := by field_simp
      linarith
    set s := ∑ y, (G.degree y : ℝ) * wkS G m y with hs_def
    have hspos : 0 < s := by
      obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Finset W), (0 : ℝ) < G.degree z := by
        by_contra! hc; linarith [show D ≤ 0 by rw [hD]; exact sum_nonpos hc]
      rw [hs_def]; refine sum_pos' (fun _ _ => by positivity) ⟨z, mem_univ _, ?_⟩
      have : (0 : ℝ) < wkS G m z := by exact_mod_cast hwpos m z (by exact_mod_cast hz)
      positivity
    have hC : D * Real.log D + ∑ y, (G.degree y : ℝ) * Real.log (wkS G m y) ≤ D * Real.log s := by
      have hsum := sum_le_sum fun y (_ : y ∈ univ) =>
          show (G.degree y : ℝ) * (Real.log (wkS G m y) - Real.log (s / D)) ≤
            (G.degree y : ℝ) * wkS G m y * (D / s) - G.degree y by
        rcases Nat.eq_zero_or_pos (G.degree y) with h0 | hpos
        · simp [h0]
        · have hp : (0 : ℝ) < G.degree y := by exact_mod_cast hpos
          have hg : (0 : ℝ) < wkS G m y := by exact_mod_cast hwpos m y hpos
          exact (hkey _ _ (s / D) hp.le hg (div_pos hspos hDpos)).trans_eq (by field_simp)
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← hs_def, ← hD] at hsum
      rw [Real.log_div hspos.ne' hDpos.ne'] at hsum
      have : s * (D / s) = D := by field_simp
      nlinarith
    have h1 : D * (Real.log D + m * Real.log (D / N)) ≤ D * Real.log s := by
      nlinarith [mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg m)]
    have hwb : D * (D / N) ^ m ≤ s := by
      rw [← Real.log_le_log_iff (by positivity) hspos, Real.log_mul hDpos.ne' (by positivity), Real.log_pow]
      exact le_of_mul_le_mul_left h1 hDpos
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at hwb
    have hb' : D ^ (m + 1) ≤ s * (N : ℝ) ^ m := by linarith [show D ^ (m + 1) = D * D ^ m by ring]
    calc D ^ (m + 1) * (N : ℝ) ^ (m + 1 + 1)
        ≤ (s * (N : ℝ) ^ m) * (N : ℝ) ^ (m + 1 + 1) := mul_le_mul_of_nonneg_right hb' (by positivity)
      _ = s * ((N : ℝ) ^ 2) ^ (m + 1) := by ring
