import FormalConjectures.ErdosProblems.«785»

/-!
Erdős Problem 785, Narkiewicz variant.  Shortened from the incumbent proof credited to @Goidelg.

With `a x = A(x)`, `b x = B(x)`, `u = a(2x)/a(x)`, `v = b(2x)/b(x)`:
* `E`: `A(x + k) = A(x) + |A ∩ (x, x + k]|`; gives monotonicity and `A(x + 1) ≤ A(x) + 1`.
* Covering: every `n < 2x` is below `N` or lies in `(A ∩ [1,x]) + (B ∩ [1,2x])` or
  `(A ∩ (x,2x]) + (B ∩ [1,x])`, so by the sumset bound `2x ≤ N + a(x)b(2x) + (a(2x) - a(x))b(x)`.
* Hence `uv → 2` and `0 ≤ (u - 1)(v - 1) → 0`.  Eventually `u` avoids `[4/3, 5/3]` and moves by
  less than `1/4` per step, so the side of `4/3` that `u` is on never changes; lemma `K` then gives the
  limits, applied with the roles of `A` and `B` swapped in the second case.

Reused from the incumbent (@Goidelg): the overall argument (the double-counting inequality with the
inclusion-exclusion term, `uv → 2`, `(u - 1)(v - 1) → 0` by squeezing, the gap `[4/3, 5/3]` with the
constants `19/10`, `1/30`, the step bound `|u(x+1) - u(x)| < 1/4` from `a(x) > 12` and `u ≤ 3`, the
induction showing `u` stays on one side, and the final squeeze of `u - 1` or `v - 1` followed by
dividing `uv` by the other ratio), and the counting tendsto proof via `exists_subset_card_eq`.
New here: the single splitting identity `E`, the covering bound through `natCard_add_le` and a union
instead of an explicit inclusion-exclusion on products, the analysis isolated in a lemma `R` on real
sequences, and one symmetric lemma `K` for both cases.
-/

open Filter Topology Erdos785 Set Pointwise

theorem E (A : Set ℕ) (x k) : counting A (x + k) = counting A x + (A ∩ Ioc x (x + k)).ncard := by
  rw [counting, counting, ← ncard_union_eq]
  · congr 1; ext; simp; grind
  · exact Set.disjoint_left.2 fun n h l => by simp at h l; omega

theorem T {A : Set ℕ} (h : A.Infinite) (h0 : 0 ∉ A) : Tendsto (fun x => (counting A x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.2 fun M => by
    obtain ⟨s, hs, rfl⟩ := h.exists_subset_card_eq M
    exact ⟨s.sup id, fun x hx => (ncard_coe_finset s).symm.trans_le (ncard_le_ncard fun a h =>
      ⟨hs h, Nat.pos_of_ne_zero (ne_of_mem_of_not_mem (hs h) h0), (Finset.le_sup (f := id) h).trans hx⟩)⟩

theorem K {u v : ℕ → ℝ} (hu : ∀ᶠ x in atTop, 1 ≤ u x) (hv : ∀ᶠ x in atTop, 4 / 3 ≤ v x)
    (hp : Tendsto (fun x => u x * v x) atTop (𝓝 2)) (hq : Tendsto (fun x => (u x - 1) * (v x - 1)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 1) ∧ Tendsto v atTop (𝓝 2) := by
  have h : Tendsto u atTop (𝓝 1) := by
    simpa using (squeeze_zero' (hu.mono fun x h => sub_nonneg.2 h) ((hu.and hv).mono fun x h =>
      (by nlinarith : u x - 1 ≤ 3 * ((u x - 1) * (v x - 1)))) (by simpa using hq.const_mul 3)).add_const 1
  exact ⟨h, by simpa using (hp.div h one_ne_zero).congr' (hu.mono fun x k => mul_div_cancel_left₀ _ (one_pos.trans_le k).ne')⟩

theorem R (a b : ℕ → ℝ) (N : ℝ) (h1 : ∀ x, a x ≤ a (x + 1) ∧ a (x + 1) ≤ a x + 1)
    (h2 : ∀ x, b x ≤ b (x + 1) ∧ b (x + 1) ≤ b x + 1) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hf : Tendsto (fun x : ℕ => a x * b x / x) atTop (𝓝 1))
    (hS : ∀ x : ℕ, 2 * x ≤ N + a x * b (2 * x) + (a (2 * x) - a x) * b x) :
    (Tendsto (fun x => a (2 * x) / a x) atTop (𝓝 1) ∧ Tendsto (fun x => b (2 * x) / b x) atTop (𝓝 2)) ∨
    (Tendsto (fun x => b (2 * x) / b x) atTop (𝓝 1) ∧ Tendsto (fun x => a (2 * x) / a x) atTop (𝓝 2)) := by
  have Ma := monotone_nat_of_le_succ fun x => (h1 x).1
  have Mb := monotone_nat_of_le_succ fun x => (h2 x).1
  have P := (ha.eventually_gt_atTop 0).and ((hb.eventually_gt_atTop 0).and (eventually_gt_atTop 0))
  have U : ∀ᶠ x in atTop, 1 ≤ a (2 * x) / a x ∧ 1 ≤ b (2 * x) / b x :=
    P.mono fun x ⟨h, k, _⟩ => ⟨(one_le_div h).2 (Ma (by omega)), (one_le_div k).2 (Mb (by omega))⟩
  have hp : Tendsto (fun x => a (2 * x) / a x * (b (2 * x) / b x)) atTop (𝓝 (2 * 1 / 1)) :=
    (((hf.comp (tendsto_atTop_mono (fun x => le_mul_of_one_le_left x.zero_le one_le_two) tendsto_id)).const_mul 2).div
      hf one_ne_zero).congr' (P.mono fun x ⟨h, k, l⟩ => by
        have : (x : ℝ) ≠ 0 := by positivity
        simp
        field_simp)
  rw [mul_one, div_one] at hp
  have hg : Tendsto (fun x : ℕ => (2 * x - N) / (a x * b x)) atTop (𝓝 ((2 - 0) / 1)) :=
    ((tendsto_const_nhds.sub ((tendsto_const_nhds (x := N)).div_atTop tendsto_natCast_atTop_atTop)).div
      hf one_ne_zero).congr' (P.mono fun x ⟨h, k, l⟩ => by
        have : (x : ℝ) ≠ 0 := by positivity
        simp
        field_simp)
  rw [sub_zero, div_one] at hg
  have hq := hp.sub hg
  rw [sub_self] at hq
  replace hq : Tendsto (fun x => (a (2 * x) / a x - 1) * (b (2 * x) / b x - 1)) atTop (𝓝 0) :=
    squeeze_zero' (U.mono fun x h => mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)) (P.mono fun x ⟨h, k, l⟩ => by
      rw [← sub_nonneg]
      have e : a (2 * x) / a x * (b (2 * x) / b x) - (2 * x - N) / (a x * b x) -
          (a (2 * x) / a x - 1) * (b (2 * x) / b x - 1) =
          (N + a x * b (2 * x) + (a (2 * x) - a x) * b x - 2 * x) / (a x * b x) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (by linarith [hS x]) (mul_pos h k).le) hq
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((U.and (ha.eventually_gt_atTop 12)).and ((hp.eventually
    (Ioo_mem_nhds (by norm_num : (19 / 10 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))).and
    (hq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)))))
  have G : ∀ x ≥ X, a (2 * x) / a x < 4 / 3 ∨ 5 / 3 < a (2 * x) / a x := fun x hx => by
    obtain ⟨⟨⟨-, k⟩, -⟩, ⟨l, -⟩, m⟩ := hX x hx
    refine or_iff_not_imp_left.2 fun h => ?_
    nlinarith
  have S : ∀ x ≥ X, |a (2 * (x + 1)) / a (x + 1) - a (2 * x) / a x| < 1 / 4 := fun x hx => by
    obtain ⟨⟨⟨j, k⟩, h⟩, ⟨-, l⟩, -⟩ := hX x hx
    have := Ma (by omega : x ≤ 2 * x)
    obtain ⟨h3, h4⟩ := h1 x
    obtain ⟨h5, h6⟩ := h1 (2 * x)
    obtain ⟨h7, h8⟩ := h1 (2 * x + 1)
    have : a (2 * x) / a x ≤ 3 := by nlinarith
    rw [div_le_iff₀ (by linarith)] at this
    have h0 : 0 < a (x + 1) := by linarith
    rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, abs_lt, div_sub_div _ _ h0.ne' (by linarith : 0 < a x).ne',
      lt_div_iff₀ (mul_pos h0 (by linarith)), div_lt_iff₀ (mul_pos h0 (by linarith))]
    constructor <;> nlinarith
  have I : ∀ x ≥ X, (a (2 * x) / a x < 4 / 3 ↔ a (2 * X) / a X < 4 / 3) := fun x hx => by
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      have := abs_lt.1 (S n hn)
      rcases G n hn with h | h <;> rcases G (n + 1) (by omega) with k | k <;> constructor <;> intro <;> linarith
  by_cases h : a (2 * X) / a X < 4 / 3
  · exact .inl (K (U.mono fun x h => h.1) (eventually_atTop.2 ⟨X, fun x hx => by
      have := (I x hx).2 h
      have := hX x hx
      nlinarith [this.2.1.1, this.1.1.2]⟩) hp hq)
  · exact .inr (K (U.mono fun x h => h.2) (eventually_atTop.2 ⟨X, fun x hx => le_of_not_gt ((I x hx).not.2 h)⟩)
      (by simpa only [mul_comm] using hp) (by simpa only [mul_comm] using hq))

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.narkiewicz := by
  intro A B hA hB hA₀ hB₀ ⟨hN, hf⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  have L (A : Set ℕ) (x) : (counting A x : ℝ) ≤ counting A (x + 1) ∧ (counting A (x + 1) : ℝ) ≤ counting A x + 1 := by
    have := E A x 1
    have := (ncard_le_ncard (inter_subset_right (s := A) (t := Ioc x (x + 1)))).trans_eq (ncard_Ioc_nat _ _)
    constructor <;> norm_cast <;> omega
  refine R _ _ N (L A) (L B) (T hA hA₀) (T hB hB₀) hf fun x => ?_
  have C : x + x ≤ N + counting A x * counting B (x + x) + (A ∩ Ioc x (x + x)).ncard * counting B x := by
    have := ncard_le_ncard (show Iio (x + x) ⊆ Iio N ∪ ((A ∩ Icc 1 x + B ∩ Icc 1 (x + x)) ∪ (A ∩ Ioc x (x + x) + B ∩ Icc 1 x))
      from fun n (h : n < x + x) => ?_) ((finite_Iio N).union (((toFinite _).add (toFinite _)).union ((toFinite _).add (toFinite _))))
    · grw [ncard_union_le, ncard_union_le] at this
      have := this.trans (Nat.add_le_add_left (add_le_add natCard_add_le natCard_add_le) _)
      simpa [counting, add_assoc] using this
    · by_cases l : n < N
      · exact Or.inl l
      obtain ⟨a, ha, b, hb, rfl⟩ := hN n (by omega)
      simp at h
      have := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem ha hA₀)
      have := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hb hB₀)
      by_cases k : a ≤ x
      · exact Or.inr (Or.inl ⟨a, ⟨ha, by omega, k⟩, b, ⟨hb, by omega, by omega⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ⟨ha, by omega, by omega⟩, b, ⟨hb, by omega, by omega⟩, rfl⟩)
  rw [two_mul, two_mul, E A x x]
  have := (Nat.cast_le (α := ℝ)).2 C
  push_cast at this ⊢
  linarith
