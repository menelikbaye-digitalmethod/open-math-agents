import OMAStatements.S_arxiv_2512_13068

/-!
# Proof for arxiv-2512.13068 (convergence criterion for POD-weight sums)

Necessity: the singletons v = {j} contribute exactly Υ_j (take m = 1).

Sufficiency: put y_j = m Υ_j and H_p(T) = sum over v ⊆ T of (p + |v|)! ∏_{j ∈ v} y_j, so that
H_p(insert a T) = H_p(T) + y_a H_{p+1}(T). If the y-sum over B is below 1 then
H_p(B) ≤ p! / (1 - sum)^(p+1), by induction with a Bernoulli inequality. Choosing K with
tail sum at most 1/(2m), an induction over the head {0, ..., K-1} gives a bound R(0) on H_0 of
{0, ..., N-1} that does not depend on N. So every finite partial sum is at most R(0).
-/

namespace OMA.P_arxiv_2512_13068

open Finset
/-- H p T = sum over subsets v of T of (p + |v|)! * prod_{v} y -/
noncomputable def H (y : ℕ → ℝ) (p : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ v ∈ T.powerset, ((p + v.card).factorial : ℝ) * ∏ j ∈ v, y j

lemma H_insert (y : ℕ → ℝ) (p : ℕ) (T : Finset ℕ) (a : ℕ) (ha : a ∉ T) :
    H y p (insert a T) = H y p T + y a * H y (p + 1) T := by
  unfold H
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  have haw : a ∉ w := fun h => ha (Finset.mem_powerset.1 hw h)
  rw [Finset.card_insert_of_notMem haw, Finset.prod_insert haw,
    show p + (w.card + 1) = p + 1 + w.card by ring]
  ring

lemma bern (u t : ℝ) (p : ℕ) (hu : 0 < u) (ht : 0 ≤ t) (hut : 0 < u - t) :
    1 / u ^ (p + 1) + t * (p + 1) / u ^ (p + 2) ≤ 1 / (u - t) ^ (p + 1) := by
  have hb : u ^ p * (u + (p + 1) * t) ≤ (u + t) ^ (p + 1) := by
    have h := one_add_mul_le_pow (a := t / u) (by have : 0 ≤ t / u := by positivity
                                                  linarith) (p + 1)
    have e1 : (u + t) ^ (p + 1) = u ^ (p + 1) * (1 + t / u) ^ (p + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e1]
    have e2 : u ^ p * (u + (p + 1) * t) = u ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * (t / u)) := by
      push_cast; field_simp; ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hsq : ((u - t) * (u + t)) ^ (p + 1) ≤ (u ^ 2) ^ (p + 1) := by
    apply pow_le_pow_left₀ (by nlinarith) (by nlinarith)
  have key : (u - t) ^ (p + 1) * (u + (p + 1) * t) ≤ u ^ (p + 2) := by
    have h1 : (u - t) ^ (p + 1) * (u ^ p * (u + (p + 1) * t)) ≤ (u - t) ^ (p + 1) * (u + t) ^ (p + 1) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    rw [← mul_pow] at h1
    have h2 := h1.trans hsq
    have e : (u ^ 2) ^ (p + 1) = u ^ p * u ^ (p + 2) := by ring
    rw [e] at h2
    have : u ^ p * ((u - t) ^ (p + 1) * (u + (p + 1) * t)) ≤ u ^ p * u ^ (p + 2) := by
      linarith [h2]
    exact le_of_mul_le_mul_left this (by positivity)
  have e3 : 1 / u ^ (p + 1) + t * (p + 1) / u ^ (p + 2) = (u + (p + 1) * t) / u ^ (p + 2) := by
    field_simp; ring
  rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma tail_bound (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∀ B : Finset ℕ, ∑ j ∈ B, y j < 1 → ∀ p : ℕ,
      H y p B ≤ (p.factorial : ℝ) / (1 - ∑ j ∈ B, y j) ^ (p + 1) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _ p; simp [H]
  | insert a B ha ih =>
    intro hs p
    rw [Finset.sum_insert ha] at hs ⊢
    have hB : ∑ j ∈ B, y j < 1 := by linarith [hy a]
    rw [H_insert y p B a ha]
    have h1 := ih hB p
    have h2 := ih hB (p + 1)
    set u := 1 - ∑ j ∈ B, y j with hu
    have hu0 : 0 < u := by linarith
    have hbe := bern u (y a) p hu0 (hy a) (by linarith)
    have e : 1 - (y a + ∑ j ∈ B, y j) = u - y a := by rw [hu]; ring
    rw [e]
    calc H y p B + y a * H y (p + 1) B
        ≤ (p.factorial : ℝ) / u ^ (p + 1) + y a * (((p + 1).factorial : ℝ) / u ^ (p + 1 + 1)) := by
          gcongr
          · exact hy a
      _ = (p.factorial : ℝ) * (1 / u ^ (p + 1) + y a * (p + 1) / u ^ (p + 2)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (p.factorial : ℝ) * (1 / (u - y a) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left hbe (by positivity)
      _ = (p.factorial : ℝ) / (u - y a) ^ (p + 1) := by ring

lemma head_bound (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∀ A : Finset ℕ, ∃ R : ℕ → ℝ, ∀ B : Finset ℕ, Disjoint A B → ∑ j ∈ B, y j ≤ 1 / 2 →
      ∀ p, H y p (A ∪ B) ≤ R p := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun p => (p.factorial : ℝ) / (1 / 2) ^ (p + 1), fun B _ hB p => ?_⟩
    rw [Finset.empty_union]
    have h := tail_bound y hy B (by linarith) p
    refine h.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  | insert a A ha ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨fun p => R p + y a * R (p + 1), fun B hAB hB p => ?_⟩
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert a A) hAB
    have haB : a ∉ B := Finset.disjoint_left.1 hAB (Finset.mem_insert_self a A)
    have haAB : a ∉ A ∪ B := by
      rw [Finset.mem_union]; rintro (h | h)
      · exact ha h
      · exact haB h
    rw [Finset.insert_union, H_insert y p _ a haAB]
    have h1 := hR B hAB' hB p
    have h2 := hR B hAB' hB (p + 1)
    have := mul_le_mul_of_nonneg_left h2 (hy a)
    linarith

theorem mainthm : ∀ Υ : ℕ → ℝ, (∀ j, 0 ≤ Υ j) →
    ((∀ m : ℝ, 0 < m →
        Summable (fun v : Finset ℕ => (v.card.factorial : ℝ) * m ^ v.card * ∏ j ∈ v, Υ j)) ↔
      Summable Υ) := by
  intro Υ hΥ
  constructor
  · intro h
    have h1 := (h 1 one_pos).comp_injective (Finset.singleton_injective (α := ℕ))
    exact h1.congr (fun j => by simp)
  · intro hs m hm
    set y : ℕ → ℝ := fun j => m * Υ j with hydef
    have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg hm.le (hΥ j)
    -- choose the head length K
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ N, ∑ j ∈ Finset.Ico K N, Υ j ≤ 1 / (2 * m) := by
      have ht := hs.hasSum.tendsto_sum_nat
      have hε : (0 : ℝ) < 1 / (2 * m) := by positivity
      have := (ht.eventually (Metric.ball_mem_nhds _ hε))
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 this
      refine ⟨K, fun N => ?_⟩
      have hKK := hK K le_rfl
      rw [Real.dist_eq] at hKK
      have hle : ∑ i ∈ Finset.range K, Υ i + ∑ j ∈ Finset.Ico K N, Υ j ≤ ∑' i, Υ i := by
        rcases le_or_gt K N with hKN | hKN
        · rw [Finset.sum_range_add_sum_Ico _ hKN]
          exact hs.sum_le_tsum _ (fun i _ => hΥ i)
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
          exact hs.sum_le_tsum _ (fun i _ => hΥ i)
      have := abs_lt.1 hKK
      linarith
    obtain ⟨R, hR⟩ := head_bound y hy (Finset.range K)
    apply summable_of_sum_le (c := R 0)
    · exact fun v => by have := Finset.prod_nonneg (fun j (_ : j ∈ v) => hΥ j); positivity
    · intro u
      set N := K + u.sup (fun v => v.sup id) + 1 with hN
      have hsub : u ⊆ (Finset.range N).powerset := by
        intro v hv
        rw [Finset.mem_powerset]
        intro j hj
        rw [Finset.mem_range]
        have h1 : j ≤ v.sup id := Finset.le_sup (f := id) hj
        have h2 : v.sup id ≤ u.sup (fun v => v.sup id) := Finset.le_sup (f := fun v => v.sup id) hv
        omega
      have hfeq : ∀ v : Finset ℕ, (v.card.factorial : ℝ) * m ^ v.card * ∏ j ∈ v, Υ j =
          ((0 + v.card).factorial : ℝ) * ∏ j ∈ v, y j := by
        intro v
        rw [zero_add, Finset.prod_mul_distrib, Finset.prod_const]; ring
      calc ∑ v ∈ u, (v.card.factorial : ℝ) * m ^ v.card * ∏ j ∈ v, Υ j
          ≤ ∑ v ∈ (Finset.range N).powerset, (v.card.factorial : ℝ) * m ^ v.card * ∏ j ∈ v, Υ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by
              have := Finset.prod_nonneg (fun j (_ : j ∈ v) => hΥ j); positivity)
        _ = H y 0 (Finset.range K ∪ Finset.Ico K N) := by
            unfold H
            have hrN : Finset.range K ∪ Finset.Ico K N = Finset.range N := by
              rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
                Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
            rw [hrN]
            exact Finset.sum_congr rfl (fun v _ => hfeq v)
        _ ≤ R 0 := by
            apply hR
            · rw [Finset.disjoint_left]; intro j hj hj'
              rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hj'; omega
            · have := hK N
              have e : ∑ j ∈ Finset.Ico K N, y j = m * ∑ j ∈ Finset.Ico K N, Υ j := by
                rw [Finset.mul_sum]
              rw [e]
              calc m * ∑ j ∈ Finset.Ico K N, Υ j ≤ m * (1 / (2 * m)) :=
                    mul_le_mul_of_nonneg_left this hm.le
                _ = 1 / 2 := by field_simp

private lemma main_proof : type_of% @OMA.S_arxiv_2512_13068.main := mainthm

end OMA.P_arxiv_2512_13068

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_13068.main :=
  OMA.P_arxiv_2512_13068.main_proof
