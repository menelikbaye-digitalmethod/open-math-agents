import OMAStatements.S_arxiv_2212_13719
import Mathlib

namespace OMA.R_arxiv_2212_13719_R1

open OMA.S_arxiv_2212_13719
open Filter Topology

/-- Every finite labeling satisfies the conjectured cubic upper bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ n : ℕ, 0 < n → ∀ l : Edge n → Fin k,
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)) * (n : ℝ)^3

/-- Finite labelings approach the proposed density when normalized by the cube of the order. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin k,
    1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) - ε <
      6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3

lemma count_bounded (n k : ℕ) :
    BddAbove {a | ∃ l : Edge n → Fin k, (goodTriples l).ncard = a} := by
  refine ⟨Nat.card (Fin n × Fin n × Fin n), ?_⟩
  rintro a ⟨f, rfl⟩
  exact Set.ncard_le_card (goodTriples f)

private lemma card_le_max {n k : ℕ} (l : Edge n → Fin k) :
    (goodTriples l).ncard ≤ maxGoodTriples n k :=
  le_csSup (count_bounded n k) ⟨l, rfl⟩

private lemma exists_optimal (n k : ℕ) (hk : 0 < k) :
    ∃ l : Edge n → Fin k, (goodTriples l).ncard = maxGoodTriples n k := by
  let l : Edge n → Fin k := fun _ => ⟨0, hk⟩
  have hs : {a | ∃ l : Edge n → Fin k, (goodTriples l).ncard = a}.Nonempty :=
    ⟨(goodTriples l).ncard, l, rfl⟩
  exact Nat.sSup_mem hs (count_bounded n k)

private lemma blowup {n t N k : ℕ} (hk : 0 < k) (ht : 0 < t) (hsize : n * t ≤ N)
    (l : Edge n → Fin k) : (goodTriples l).ncard * t^3 ≤ maxGoodTriples N k := by
  classical
  let b (i : Fin N) := i.val / t
  let v (i : Fin n) (j : Fin t) : Fin N :=
    Fin.castLE hsize (finProdFinEquiv (i, j))
  have bv (i : Fin n) (j : Fin t) : b (v i j) = i.val := by
    change (j.val + t * i.val) / t = i.val
    rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have vlt {i i' : Fin n} (hi : i < i') (j j' : Fin t) : v i j < v i' j' := by
    change (v i j).val < (v i' j').val
    by_contra! h
    have hdiv := Nat.div_le_div_right (c := t) h
    change b (v i' j') ≤ b (v i j) at hdiv
    rw [bv, bv] at hdiv
    exact (not_le_of_gt hi) hdiv
  let ll (e : Edge N) : Fin k :=
    if h : b e.val.1 < b e.val.2 ∧ b e.val.2 < n then
      l ⟨(⟨b e.val.1,h.1.trans h.2⟩, ⟨b e.val.2,h.2⟩), h.1⟩
    else ⟨0, hk⟩
  have preserve {i i' : Fin n} (hi : i < i') (j j' : Fin t) :
      ll ⟨(v i j, v i' j'), vlt hi j j'⟩ = l ⟨(i, i'), hi⟩ := by
    dsimp only [ll]
    have hb : b (v i j) < b (v i' j') ∧ b (v i' j') < n := by
      rw [bv, bv]
      exact ⟨hi, i'.isLt⟩
    rw [dif_pos hb]
    congr 1
    apply Subtype.ext
    exact Prod.ext (Fin.ext (bv i j)) (Fin.ext (bv i' j'))
  let F (p : (Fin n × Fin n × Fin n) × (Fin t × Fin t × Fin t)) :=
    (v p.1.1 p.2.1, v p.1.2.1 p.2.2.1, v p.1.2.2 p.2.2.2)
  have hvinj {i i' : Fin n} {j j' : Fin t} (h : v i j = v i' j') :
      (i, j) = (i', j') :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun x : Fin N => x.val) h))
  have hinj : Function.Injective F := by
    intro p q h
    obtain ⟨e₁, e₂, e₃⟩ :
        (p.1.1,p.2.1) = (q.1.1,q.2.1) ∧ (p.1.2.1,p.2.2.1) = (q.1.2.1,q.2.2.1) ∧
        (p.1.2.2,p.2.2.2) = (q.1.2.2,q.2.2.2) :=
      ⟨hvinj (congrArg Prod.fst h), hvinj (congrArg (fun x => x.2.1) h),
       hvinj (congrArg (fun x => x.2.2) h)⟩
    simp only [Prod.mk.injEq] at e₁ e₂ e₃
    exact Prod.ext (Prod.ext e₁.1 (Prod.ext e₂.1 e₃.1))
      (Prod.ext e₁.2 (Prod.ext e₂.2 e₃.2))
  have hmaps : Set.MapsTo F (goodTriples l ×ˢ Set.univ) (goodTriples ll) := by
    rintro ⟨⟨a, b, c⟩,⟨i, j, z⟩⟩ hp
    obtain ⟨hab, hbc, hgood⟩ := hp.1
    refine ⟨vlt hab i j, vlt hbc j z, ?_⟩
    change ll ⟨(v a i, v b j), vlt hab i j⟩ < ll ⟨(v b j, v c z), vlt hbc j z⟩
    rw [preserve hab i j, preserve hbc j z]
    exact hgood
  have hcard := Set.ncard_le_ncard_of_injOn F hmaps hinj.injOn
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hcard.trans (card_le_max ll)

private lemma block_fraction {n : ℕ} (hn : 0 < n) :
    Tendsto (fun N : ℕ => ((N / n : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (n : ℝ))) := by
  have hlow : Tendsto (fun N : ℕ => 1 / (n : ℝ) - 1 / (N : ℝ)) atTop
      (𝓝 (1 / (n : ℝ))) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 / (n : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    apply (le_div_iff₀ hNR).2
    have hmod : ((N % n : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt N hn).le
    have hsum : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.div_add_mod N n
    have heq : (1 / (n : ℝ) - 1 / (N : ℝ)) * N * n = N - n := by
      field_simp
    apply (mul_le_mul_iff_of_pos_right hnR).mp
    rw [heq]
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    apply (div_le_div_iff₀ hNR hnR).2
    simpa only [one_mul, mul_one, mul_comm] using
      (show (n : ℝ) * ((N / n : ℕ) : ℝ) ≤ N by
        exact_mod_cast Nat.mul_div_le N n)

private lemma choose_fraction :
    Tendsto (fun n : ℕ => (n.choose 3 : ℝ) / (n : ℝ)^3) atTop (𝓝 (1 / 6)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hn']
  simpa [inv_pow, div_eq_mul_inv, Nat.factorial] using
    ProbabilityTheory.tendsto_choose_mul_pow_atTop 3 h

private lemma scaled_tendsto (lower : H2) (upper : H1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => 6 * (maxGoodTriples N k : ℝ) / (N : ℝ)^3) atTop
      (𝓝 (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ))) := by
  let L : ℝ := 1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)
  change Tendsto _ _ (𝓝 L)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn, l, hl⟩ := lower k hk (L - a) (sub_pos.mpr ha)
    have ha' : a < 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 := by
      change L - (L - a) < _ at hl
      simpa only [sub_sub_cancel] using hl
    have hlim : Tendsto
        (fun N : ℕ => 6 * ((goodTriples l).ncard : ℝ) *
          (((N / n : ℕ) : ℝ) / (N : ℝ))^3) atTop
        (𝓝 (6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3)) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        ((block_fraction hn).pow 3).const_mul (6 * ((goodTriples l).ncard : ℝ))
    filter_upwards [(tendsto_order.1 hlim).1 a ha', eventually_ge_atTop n] with N hN hlarge
    have hsize := Nat.mul_div_le N n
    have ht : 0 < N / n := Nat.div_pos hlarge hn
    have hcount := blowup hk ht hsize l
    have hcast : ((goodTriples l).ncard : ℝ) * ((N / n : ℕ) : ℝ)^3 ≤ maxGoodTriples N k := by
      exact_mod_cast hcount
    refine hN.trans_le ?_
    rw [div_pow, ← mul_div_assoc, mul_assoc]
    gcongr
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine lt_of_le_of_lt ((div_le_iff₀ (pow_pos hn' 3)).2 ?_) ha
    obtain ⟨g, hg⟩ := exists_optimal n k hk
    rw [← hg]
    exact upper k hk n hn g

private lemma normalized_binomial :
    Tendsto (fun n : ℕ => 6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) atTop (𝓝 (1 : ℝ)) := by
  convert choose_fraction.const_mul (6 : ℝ) using 1
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_13719.main := by
  intro upper lower k hk
  have hs := scaled_tendsto lower upper hk
  have H := hs.div normalized_binomial one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  change (6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3) /
    (6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) = (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ)
  field_simp

/-- The original limit also forces both finite conditions. -/
theorem finite_conditions (h : type_of% @OMA.S_arxiv_2212_13719.main) : H1 ∧ H2 := by
  have scaled (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => 6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3) atTop
        (𝓝 (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ))) := by
    have H := (h k hk).mul normalized_binomial
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hc : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    change (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ) *
      (6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) = 6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  constructor
  · intro k hk n hn l
    have hseq : Tendsto (fun t : ℕ => n * t) atTop atTop := by
      apply tendsto_atTop_mono (f := fun t : ℕ => t) _ tendsto_id
      intro t
      simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ n from hn)
    have hlim := (scaled k hk).comp hseq
    have hle : 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 ≤
        1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      have hb := blowup hk ht (le_refl (n * t)) l
      have hbR : ((goodTriples l).ncard : ℝ) * (t : ℝ)^3 ≤ maxGoodTriples (n * t) k := by
        exact_mod_cast hb
      change 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 ≤
        6 * (maxGoodTriples (n * t) k : ℝ) / ((n * t : ℕ) : ℝ)^3
      rw [Nat.cast_mul, mul_pow]
      calc
        _ = 6 * (((goodTriples l).ncard : ℝ) * (t : ℝ)^3) /
            ((n : ℝ)^3 * (t : ℝ)^3) := by
          field_simp
        _ ≤ _ := by gcongr
    exact (div_le_iff₀ (by positivity)).mp hle
  · intro k hk ε hε
    have he := (tendsto_order.1 (scaled k hk)).1
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) - ε) (sub_lt_self _ hε)
    obtain ⟨n, h, hn⟩ := (he.and (eventually_ge_atTop 1)).exists
    obtain ⟨l, hl⟩ := exists_optimal n k hk
    exact ⟨n, hn, l, by rwa [hl]⟩

end OMA.R_arxiv_2212_13719_R1
