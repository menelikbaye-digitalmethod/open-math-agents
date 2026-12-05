import FormalConjectures.OEIS.«38107»
import Mathlib

/-! A reduction of Sun’s fractional-parts conjecture for reciprocals of prime counts. -/

namespace OMA.R_OeisA38107_conjecture_R2

open OeisA38107

/-- Uniform tail bounds and the finite estimates at the three crossings of one. -/
def H1 : Prop :=
  (∀ K : ℕ, (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / a i) < 1 ∧
    (∑ i ∈ Finset.Icc 262144 K, (1 : ℝ) / a i) < 1/3000) ∧
  (∑ i ∈ Finset.Icc 3 17, (1 : ℝ) / a i) ≤ 1 ∧
  1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 3 18, (1 : ℝ) / a i) ∧
  (∑ i ∈ Finset.Icc 4 73, (1 : ℝ) / a i) ≤ 1 ∧
  1 + 1/3000 ≤ (∑ i ∈ Finset.Icc 4 74, (1 : ℝ) / a i)

/-- Legendre's prime-between-squares input. The endpoints are composite
when m ≥ 2, so including the lower square has no effect. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m →
    ∃ p : ℕ, p.Prime ∧ m^2 ≤ p ∧ p < (m+1)^2

/-- An arithmetic witness on disjoint blocks with strictly fewer indices
in the earlier one. Equal or longer earlier blocks are settled by order. -/
def H3 : Prop := ∀ l r u v : ℕ, 2 ≤ l → l ≤ r → r < u → u ≤ v →
    (Finset.Icc l r).card < (Finset.Icc u v).card →
    let T := Finset.Icc l r ∪ Finset.Icc u v
    ∃ p : ℕ, p.Prime ∧ ∃ i ∈ T, 0 < padicValNat p (a i) ∧
      ∀ t ∈ T, t ≠ i → padicValNat p (a t) < padicValNat p (a i)

/-- Only a lift by one with the larger sum starting at 2, 3, or 4 and
with a bounded initial index for the other interval remains. -/
def H4 : Prop :=
  ∀ j k u v : ℕ, 2 ≤ j → j ≤ 4 → j ≤ k → 2 ≤ u → u < 262144 → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) ≠ 1 + ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i

open scoped BigOperators

lemma sum_high {ι : Type*} (p : ℕ) [Fact p.Prime] (c : ℤ) (hc : c < 0)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, c < padicValRat p (f i)) :
    c < padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    by_cases hz : f i + ∑ j ∈ s, f j = 0
    · simpa [hz] using hc
    · exact lt_of_lt_of_le (lt_min (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj]))))
        (padicValRat.min_le_padicValRat_add hz)

lemma unique_low_not_integer {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (i : ι) (hi : i ∈ s) (f : ι → ℚ) (hl : padicValRat p (f i) < 0)
    (h : ∀ j ∈ s, j ≠ i → padicValRat p (f i) < padicValRat p (f j)) :
    ¬ ∃ z : ℤ, ∑ j ∈ s, f j = (z : ℚ) := by
  rintro ⟨z,hz⟩
  have ht := sum_high p _ hl (s.erase i) f (by
    intro j hj
    exact h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have hs := Finset.sum_erase_add _ f hi
  have he : (z : ℚ) + -(∑ j ∈ s.erase i, f j) = f i := by linarith
  by_cases hzero : f i = 0
  · simp [hzero] at hl
  have hnon : (z : ℚ) + -(∑ j ∈ s.erase i, f j) ≠ 0 := he ▸ hzero
  have hval : padicValRat p (f i) < padicValRat p (z : ℚ) := by
    rw [padicValRat.of_int]; omega
  have hv := padicValRat.min_le_padicValRat_add (p := p) hnon
  rw [he, padicValRat.neg] at hv
  omega

lemma signed_denom_not_integer {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (i : ι) (hi : i ∈ s) (d : ι → ℕ) (positive : ι → Bool)
    (hl : 0 < padicValNat p (d i))
    (h : ∀ j ∈ s, j ≠ i → padicValNat p (d j) < padicValNat p (d i)) :
    ¬ ∃ z : ℤ, (∑ j ∈ s, if positive j then (1 : ℚ) / d j else -(1 / (d j : ℚ))) = z := by
  let f (j : ι) : ℚ := if positive j then 1 / (d j : ℚ) else -(1 / (d j : ℚ))
  have hv (j : ι) : padicValRat p (f j) = -(padicValNat p (d j) : ℤ) := by
    rcases he : positive j with _ | _ <;> simp [f,he,one_div,padicValRat.inv,padicValRat.of_nat]
  apply unique_low_not_integer p s i hi f
  · rw [hv]; omega
  · intro j hj hji
    rw [hv,hv]
    have := h j hj hji
    omega


lemma fract_ne_of_unique_prime {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (I J : Finset ι) (d : ι → ℕ) (i : ι) (hi : i ∈ (I \ J) ∪ (J \ I))
    (hpos : 0 < padicValNat p (d i))
    (hmax : ∀ j ∈ (I \ J) ∪ (J \ I), j ≠ i → padicValNat p (d j) < padicValNat p (d i)) :
    Int.fract (∑ j ∈ I, (1 : ℝ)/d j) ≠ Int.fract (∑ j ∈ J, (1 : ℝ)/d j) := by
  intro he
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp he
  let f (j : ι) : ℚ := 1 / d j
  have hzq : (∑ j ∈ I, f j) - (∑ j ∈ J, f j) = (z : ℚ) := by
    change (∑ j ∈ I, (1:ℚ)/d j) - (∑ j ∈ J, (1:ℚ)/d j) = _
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hz
  apply signed_denom_not_integer p _ i hi d (fun j => decide (j ∈ I)) hpos hmax
  refine ⟨z, ?_⟩
  change (∑ j ∈ (I \ J) ∪ (J \ I), if decide (j ∈ I) then f j else -f j) = _
  have hd : Disjoint (I \ J) (J \ I) := Finset.disjoint_left.mpr (by
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).1)
  have hleft : (∑ j ∈ I \ J, if decide (j ∈ I) then f j else -f j) =
      ∑ j ∈ I \ J, f j := Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_sdiff.mp hj).1])
  have hright : (∑ j ∈ J \ I, if decide (j ∈ I) then f j else -f j) =
      ∑ j ∈ J \ I, -f j := Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_sdiff.mp hj).2])
  rw [Finset.sum_union hd, hleft, hright, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    Finset.sum_sdiff_sub_sum_sdiff]
  exact hzq

lemma earlier_card_lt_of_equal (f : ℕ → ℝ) (hpos : ∀ i, 2 ≤ i → 0 < f i)
    (hanti : StrictAntiOn f (Set.Ici 2)) {l r u v : ℕ} (hl : 2 ≤ l) (hlr : l ≤ r)
    (hru : r < u) (huv : u ≤ v)
    (he : ∑ i ∈ Finset.Icc l r, f i = ∑ i ∈ Finset.Icc u v, f i) :
    (Finset.Icc l r).card < (Finset.Icc u v).card := by
  have hr : 2 ≤ r := by omega
  have hu : 2 ≤ u := by omega
  have hlt : f u < f r := hanti hr hu hru
  have hL : ((Finset.Icc l r).card : ℝ) * f r ≤ ∑ i ∈ Finset.Icc l r, f i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.Icc l r) (f := fun _ => f r) (g := f) (fun i hi =>
        hanti.antitoneOn (le_trans hl (Finset.mem_Icc.mp hi).1) hr (Finset.mem_Icc.mp hi).2))
  have hR : (∑ i ∈ Finset.Icc u v, f i) ≤ ((Finset.Icc u v).card : ℝ) * f u := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.Icc u v) (f := f) (g := fun _ => f u) (fun i hi =>
        hanti.antitoneOn hu (le_trans hu (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).1))
  have hne : 0 < (Finset.Icc u v).card := Finset.card_pos.mpr ⟨u, Finset.mem_Icc.mpr ⟨le_rfl, huv⟩⟩
  by_contra! hc
  have hc' : ((Finset.Icc u v).card : ℝ) ≤ (Finset.Icc l r).card := by exact_mod_cast hc
  have hn' : (0 : ℝ) < (Finset.Icc u v).card := by exact_mod_cast hne
  have hbound := mul_le_mul_of_nonneg_right hc' (hpos r hr).le
  linarith [mul_lt_mul_of_pos_left hlt hn']

lemma ordered_equal_exclusion (f : ℕ → ℝ) (hpos : ∀ i, 2 ≤ i → 0 < f i)
    (hanti : StrictAntiOn f (Set.Ici 2))
    (hblocks : ∀ l r u v : ℕ, 2 ≤ l → l ≤ r → r < u → u ≤ v →
      (Finset.Icc l r).card < (Finset.Icc u v).card →
      (∑ i ∈ Finset.Icc l r, f i) ≠ ∑ i ∈ Finset.Icc u v, f i)
    {j k j' k' : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hj' : 2 ≤ j') (hjk' : j' ≤ k')
    (he : ∑ i ∈ Finset.Icc j k, f i = ∑ i ∈ Finset.Icc j' k', f i) :
    j = j' ∧ k = k' := by
  have contain {l r u v x : ℕ} (hl : 2 ≤ l) (hlu : l ≤ u) (hvr : v ≤ r)
      (hx : x ∈ Finset.Icc l r) (hx' : x ∉ Finset.Icc u v) :
      ∑ i ∈ Finset.Icc u v, f i < ∑ i ∈ Finset.Icc l r, f i := by
    apply Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc hlu hvr) hx hx'
    · exact hpos x (le_trans hl (Finset.mem_Icc.mp hx).1)
    · exact fun i hi _ => (hpos i (le_trans hl (Finset.mem_Icc.mp hi).1)).le
  have first {l r u v : ℕ} (hl : 2 ≤ l) (hlr : l ≤ r) (hlu : l < u) (huv : u ≤ v)
      (h : ∑ i ∈ Finset.Icc l r, f i = ∑ i ∈ Finset.Icc u v, f i) : False := by
    by_cases hvr : v ≤ r
    · exact (contain hl hlu.le hvr (x := l) (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩)
        (by simp only [Finset.mem_Icc]; omega)).ne h.symm
    have hL : Finset.Icc l r \ Finset.Icc u v = Finset.Icc l (min r (u - 1)) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc, le_min_iff]
      omega
    have hR : Finset.Icc u v \ Finset.Icc l r = Finset.Icc (max u (r + 1)) v := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_Icc, max_le_iff]
      omega
    have h' : ∑ i ∈ Finset.Icc l (min r (u - 1)), f i =
        ∑ i ∈ Finset.Icc (max u (r + 1)) v, f i := by
      apply sub_eq_zero.mp
      rw [← hL, ← hR, Finset.sum_sdiff_sub_sum_sdiff, h, sub_self]
    have h1 : l ≤ min r (u - 1) := by omega
    have h2 : min r (u - 1) < max u (r + 1) := by omega
    have h3 : max u (r + 1) ≤ v := by omega
    exact hblocks _ _ _ _ hl h1 h2 h3 (earlier_card_lt_of_equal f hpos hanti hl h1 h2 h3 h') h'
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with H | H | H
    · exact (first hj hjk H hjk' he).elim
    · exact H
    · exact (first hj' hjk' H hjk he.symm).elim
  subst j'
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k k' with H | H | H
  · exact ((contain hj le_rfl H.le (x := k') (Finset.mem_Icc.mpr ⟨hjk', le_rfl⟩)
      (by simp only [Finset.mem_Icc]; omega)).ne he).elim
  · exact H
  · exact ((contain hj le_rfl H.le (x := k) (Finset.mem_Icc.mpr ⟨hjk, le_rfl⟩)
      (by simp only [Finset.mem_Icc]; omega)).ne he.symm).elim

lemma primeCount_monotone : Monotone a := fun _ _ h =>
  Finset.card_le_card (Nat.primesBelow_mono (Nat.pow_le_pow_left h 2))

lemma primeCount_pos {i : ℕ} (hi : 2 ≤ i) : 0 < a i := by
  have h := primeCount_monotone hi
  rw [a_2] at h
  omega

lemma reciprocal_decreases (h : H2) {j u : ℕ} (hj : 2 ≤ j) (hju : j < u) :
    (1 : ℝ) / a u < 1 / a j := by
  obtain ⟨p,hp,hlo,hhi⟩ := h j hj
  have sub : Nat.primesBelow (j^2) ⊆ Nat.primesBelow ((j+1)^2) :=
    Nat.primesBelow_mono (Nat.pow_le_pow_left (by omega) 2)
  have hs : a j < a (j+1) := by
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩)
    intro he
    have hmem : p ∈ Nat.primesBelow ((j+1)^2) := Nat.mem_primesBelow.mpr ⟨hhi,hp⟩
    rw [← he] at hmem
    exact (Nat.mem_primesBelow.mp hmem).1.not_ge hlo
  have hlt : a j < a u := hs.trans_le (primeCount_monotone (by omega))
  exact one_div_lt_one_div_of_lt (by exact_mod_cast primeCount_pos hj) (by exact_mod_cast hlt)

lemma interval_sum_pos {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    0 < ∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i := by
  apply Finset.sum_pos' (fun _ _ => by positivity)
  exact ⟨j,Finset.mem_Icc.mpr ⟨le_rfl,hjk⟩,one_div_pos.mpr (by exact_mod_cast primeCount_pos hj)⟩

lemma sum_le_of_start_le {j u k : ℕ} (h : j ≤ u) :
    (∑ i ∈ Finset.Icc u k, (1 : ℝ)/a i) ≤ ∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc h le_rfl)
  intros
  positivity

lemma interval_sum_lt_two (ht : H1) {j k : ℕ} (hj : 2 ≤ j) :
    (∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i) < 2 := by
  let f := fun i : ℕ => (1 : ℝ)/a i
  have hset : Finset.Icc j k ⊆ Finset.Icc 2 4 ∪ Finset.Icc 5 k := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc 2 4) (Finset.Icc 5 k) := by
    apply Finset.disjoint_left.mpr
    intro i h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hset (fun _ _ _ => by dsimp [f]; positivity)
  rw [Finset.sum_union hd] at hle
  have hinit : (∑ i ∈ Finset.Icc 2 4, f i) = 11/12 := by
    rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
    norm_num [f,a_2,a_3,a_4]
  rw [hinit] at hle
  have htail : (∑ i ∈ Finset.Icc 5 k, f i) < 1 := (ht.1 k).1
  change (∑ i ∈ Finset.Icc j k, f i) < 2
  linarith

lemma short_block_sum_ne (hp : H3) (l r u v : ℕ) (hl : 2 ≤ l) (hlr : l ≤ r)
    (hru : r < u) (huv : u ≤ v) (hc : (Finset.Icc l r).card < (Finset.Icc u v).card) :
    (∑ i ∈ Finset.Icc l r, (1 : ℝ)/a i) ≠ ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i := by
  obtain ⟨p,hprime,i,hi,hs,hm⟩ := hp l r u v hl hlr hru huv hc
  let _ : Fact p.Prime := ⟨hprime⟩
  have hd : Disjoint (Finset.Icc l r) (Finset.Icc u v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'
    omega
  have hdiff : (Finset.Icc l r \ Finset.Icc u v) ∪ (Finset.Icc u v \ Finset.Icc l r)
      = Finset.Icc l r ∪ Finset.Icc u v := by simp [Finset.sdiff_eq_self_of_disjoint hd,
        Finset.sdiff_eq_self_of_disjoint hd.symm]
  apply fun he => fract_ne_of_unique_prime p _ _ a i (hdiff.symm ▸ hi) hs
    (hdiff.symm ▸ hm) (congrArg Int.fract he)

private lemma finite_crossing_gap (ht : H1) {j k : ℕ}
    (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (h : 1 < ∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) :
    1 + 1/3000 ≤ ∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i := by
  let total (l r : ℕ) := ∑ i ∈ Finset.Icc l r, (1 : ℝ) / a i
  have bridged {l last : ℕ} (hbefore : total l last ≤ 1)
      (hafter : 1 + 1/3000 ≤ total l (last + 1)) (hs : 1 < total l k) :
      1 + 1/3000 ≤ total l k := by
    have hm : Monotone (total l) := by
      intro u v huv
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right huv)
        (fun i _ _ => by positivity)
    by_cases hk : k ≤ last
    · exact (not_lt_of_ge ((hm hk).trans hbefore) hs).elim
    · exact hafter.trans (hm (by omega))
  obtain ⟨_, lower3, upper3, lower4, upper4⟩ := ht
  rcases hj with rfl | rfl | rfl
  · refine bridged (last := 4) ?_ ?_ h
    · dsimp [total]
      rw [show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide]
      norm_num [a_2, a_3, a_4]
    · dsimp [total]
      rw [show Finset.Icc 2 (4 + 1) = ({2, 3, 4, 5} : Finset ℕ) by decide]
      norm_num [a_2, a_3, a_4, a_5]
  · exact bridged lower3 upper3 h
  · exact bridged lower4 upper4 h

lemma integer_lift_ne (ht : H1) (hw : H4) {j k u v : ℕ}
    (hj : 2 ≤ j) (hjk : j ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) :
    (∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i) ≠ 1 + ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i := by
  intro he
  have hpos := interval_sum_pos hu huv
  have hgt : 1 < ∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i := by linarith
  have hsmall : j ≤ 4 := by
    by_contra! h
    exact ((sum_le_of_start_le (k := k) (show 5 ≤ j by omega)).trans_lt (ht.1 k).1).not_gt hgt
  have hcase : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  have hgap := finite_crossing_gap ht hcase hgt
  have hustart : u < 262144 := by
    by_contra! h
    have hlt := (sum_le_of_start_le (k := v) h).trans_lt (ht.1 v).2
    linarith
  exact hw j k u v hj hsmall hjk hu hustart huv he

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA38107.conjecture := by
  intro ht hleg hp hw j k u v hj hjk hu huv he
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp he
  have hposA := interval_sum_pos (by omega : 2 ≤ j) hjk
  have hposB := interval_sum_pos (by omega : 2 ≤ u) huv
  have hboundA := interval_sum_lt_two ht (k := k) (by omega : 2 ≤ j)
  have hboundB := interval_sum_lt_two ht (k := v) (by omega : 2 ≤ u)
  have hzl : (-2 : ℝ) < (z : ℝ) := by linarith
  have hzu : (z : ℝ) < 2 := by linarith
  have hzl' : -2 < z := by exact_mod_cast hzl
  have hzu' : z < 2 := by exact_mod_cast hzu
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl
  · exact False.elim (integer_lift_ne ht hw (by omega : 2 ≤ u) huv (by omega : 2 ≤ j) hjk (by norm_num only [Int.cast_neg, Int.cast_zero, Int.cast_one] at hz; linarith))
  · have hsum : (∑ i ∈ Finset.Icc j k, (1 : ℝ)/a i) = ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i := by
      norm_num only [Int.cast_neg, Int.cast_zero, Int.cast_one] at hz
      linarith
    exact ordered_equal_exclusion (fun i => (1 : ℝ)/a i)
      (fun i hi => one_div_pos.mpr (by exact_mod_cast primeCount_pos hi))
      (fun i hi j _ hij => reciprocal_decreases hleg hi hij)
      (short_block_sum_ne hp) (by omega) hjk (by omega) huv hsum
  · exact False.elim (integer_lift_ne ht hw (by omega : 2 ≤ j) hjk (by omega : 2 ≤ u) huv (by norm_num only [Int.cast_neg, Int.cast_zero, Int.cast_one] at hz; linarith))

end OMA.R_OeisA38107_conjecture_R2
