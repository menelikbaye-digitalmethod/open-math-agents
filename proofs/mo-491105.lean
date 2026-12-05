import OMAStatements.S_mo_491105

/- Source module BoxAveraging. -/
section
/-! Averaging a finite product correlation bound over translates of a set. -/
namespace BoxAveraging
open Finset

theorem average_tenth_power {Z : Type*} [Fintype Z] (w s hit : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (ht : ∑ z, w z = 1)
    (hs : ∀ z, 0 ≤ s z) (hh : ∀ z, s z ^ 10 ≤ hit z) :
    (∑ z, w z * s z) ^ 10 ≤ ∑ z, w z * hit z := by
  have hj := (convexOn_pow (𝕜 := ℝ) 10).map_sum_le
    (t := Finset.univ) (w := w) (p := s) (fun z _ => hw z) ht (fun z _ => hs z)
  exact (show (∑ z, w z * s z) ^ 10 ≤ ∑ z, w z * s z ^ 10 by
    simpa only [smul_eq_mul] using hj).trans
    (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hh z) (hw z))

end BoxAveraging
end

/- Source module CenterIdentity. -/
section
namespace BoxIntegration
open Finset

/-- Average the product inequality over centers after recording the exact
unweighted one-hit and two-hit counts. -/
theorem center_indicator {Z I : Type*} [Fintype Z] [Fintype I]
    (m : I → ℝ) (j : I → I → ℝ) (f : Z → I → ℝ) (c : ℝ) (pairs : I → I → ℝ)
    (hZ : 0 < (Fintype.card Z : ℝ)) (hm : ∀ u, 0 ≤ m u) (hmt : ∑ u, m u = 1)
    (hf : ∀ z u, 0 ≤ f z u) (hide : ∀ z u, f z u ^ 5 = f z u)
    (hcount : ∀ u, ∑ z, f z u = c) (hpair : ∀ u v, ∑ z, f z u * f z v = pairs u v)
    (hprod : ∀ (g : I → ℝ), (∀ i, 0 ≤ g i) →
      (∑ u, m u * g u)^5 * (∑ u, m u * g u)^5 ≤
        ∑ u, ∑ v, j u v * (g u ^5 * g v ^5)) :
    (c / Fintype.card Z)^10 ≤ (∑ u, ∑ v, j u v * pairs u v) / Fintype.card Z := by
  classical
  have hraw := BoxAveraging.average_tenth_power
    (fun _ : Z => 1/(Fintype.card Z : ℝ)) (fun z => ∑ u, m u * f z u)
    (fun z => ∑ u, ∑ v, j u v * (f z u * f z v))
    (fun _ => by positivity) (by simpa using mul_inv_cancel₀ hZ.ne')
    (fun z => sum_nonneg fun u _ => mul_nonneg (hm u) (hf z u))
    (fun z => by simpa only [hide, ← pow_add] using hprod (f z) (hf z))
  have havg : (∑ z : Z, (1/(Fintype.card Z : ℝ)) * ∑ u, m u * f z u) = c / Fintype.card Z := by
    rw [←mul_sum, sum_comm]
    simp_rw [←mul_sum, hcount, ←sum_mul, hmt]
    ring
  have hpairs : (∑ z : Z, (1/(Fintype.card Z : ℝ)) * ∑ u, ∑ v, j u v * (f z u * f z v)) =
      (∑ u, ∑ v, j u v * pairs u v) / Fintype.card Z := by
    have hinner : (∑ z, ∑ u, ∑ v, j u v * (f z u * f z v)) =
        ∑ u, ∑ v, j u v * pairs u v := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      simp_rw [←mul_sum, hpair]
    rw [← mul_sum, hinner]
    ring
  simpa only [havg, hpairs] using hraw

end BoxIntegration
end

/- Source module FiniteBridge. -/
section
namespace BoxFinite
open OMA.S_mo_491105

noncomputable section
open Classical

def centers (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-999 : ℤ) (L : ℤ))

def offsets : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (0 : ℤ) 1000)

private lemma coord_mem {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℤ} {a b : ℤ}
    (h : x ∈ Fintype.piFinset (fun _ => Finset.Icc a b)) (i : ι) :
    a ≤ x i ∧ x i ≤ b :=
  Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h i)

private lemma pad_coordinates {ι : Type} {L : ℕ} {a u : ι → ℤ}
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ L) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1000) :
    ∀ i, -999 ≤ a i-u i ∧ a i-u i ≤ L := by
  intro i
  have h₁ := ha i
  have h₂ := hu i
  omega

/-- The translated center stays in the padded cube. -/
lemma sub_mem_centers {L : ℕ} {a u : Fin d → ℤ}
    : a ∈ cube L → u ∈ offsets → a-u ∈ centers L := by
  simp only [cube, offsets, centers, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply]
  exact pad_coordinates

set_option maxRecDepth 2500 in
lemma centers_card (L : ℕ) : (centers L).card = (L+1000)^d := by
  unfold centers
  rw [Fintype.card_piFinset_const]
  congr 1
  rw [Int.card_Icc]
  omega

set_option maxRecDepth 2500 in
lemma box_card : F.card = (2001 : ℕ)^d := by
  unfold F
  rw [Fintype.card_piFinset_const]
  have h : (Finset.Icc (-1000 : ℤ) 1000).card = 2001 := by
    rw [Int.card_Icc]
    rfl
  rw [h]

lemma padded_density {L n : ℕ} (hL : 10^100 < L)
    (h : (1/10 : ℚ) < (n : ℚ) / (L : ℚ)^d) :
    (1/11 : ℚ) < (n : ℚ) / ((L+1000 : ℕ) : ℚ)^d := by
  have hLq : (10 : ℚ)^100 < (L : ℚ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℚ) := by positivity
  have hp0 : 0 < (L : ℚ) + 1000 := by positivity
  let z : ℚ := -(1000 : ℚ) / ((L : ℚ)+1000)
  have hz : -2 ≤ z := by
    dsimp [z]
    apply (le_div_iff₀ hp0).2
    linarith
  have hd : 0 < (d : ℚ) := by norm_num [d]
  have hb : (10/11 : ℚ) < 1 + (d : ℚ) * z := by
    have hratio : (1000 : ℚ) / ((L : ℚ)+1000) < 1/(11*(d : ℚ)) := by
      apply (div_lt_div_iff₀ hp0 (by positivity)).2
      have hsmall : (110000000000000 : ℚ) < (L : ℚ) :=
        (by norm_num : (110000000000000 : ℚ) < 10^100).trans hLq
      norm_num [d]
      linarith only [hsmall]
    have hm := mul_lt_mul_of_pos_left hratio hd
    have he : (d : ℚ)*(1/(11*(d : ℚ))) = 1/11 := by
      field_simp [ne_of_gt hd]
    rw [he] at hm
    dsimp [z]
    rw [neg_div, mul_neg]
    linarith
  have hpow := one_add_mul_le_pow hz d
  have hbase : 1 + z = (L : ℚ) / ((L : ℚ)+1000) := by
    dsimp [z]
    field_simp [ne_of_gt hp0]
    ring
  rw [hbase, div_pow] at hpow
  have hb' := hb.trans_le hpow
  have hp : 0 < (L : ℚ)^d / ((L : ℚ)+1000)^d := by positivity
  have hm := (mul_lt_mul_of_pos_left hb' (by norm_num : (0 : ℚ) < 1/10)).trans
    (mul_lt_mul_of_pos_right h hp)
  have he : ((n : ℚ) / (L : ℚ)^d) * ((L : ℚ)^d / ((L : ℚ)+1000)^d) =
      (n : ℚ) / ((L : ℚ)+1000)^d := by
    field_simp [ne_of_gt hl0]
  rw [he] at hm
  norm_num at hm
  exact_mod_cast hm

def localCount (A : Finset (Fin d → ℤ)) (a : Fin d → ℤ) : ℕ :=
  (A.filter (fun b => b-a ∈ F)).card

private lemma translate_card {G : Type} [AddCommGroup G] [DecidableEq G] (A E : Finset G) (a : G) :
    (E.filter (fun v => a+v ∈ A)).card = (A.filter (fun b => b-a ∈ E)).card := by
  have he : (E.filter (fun v => a+v ∈ A)).image (fun v => a+v) =
      A.filter (fun b => b-a ∈ E) := by
    ext b
    constructor
    · intro hb
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨h2, by simpa only [add_sub_cancel_left] using h1⟩
    · intro hb
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hb
      refine Finset.mem_image.2 ⟨b-a, Finset.mem_filter.2 ⟨h2, ?_⟩, ?_⟩
      · convert h1 using 1
        abel
      · abel
  rw [← he, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]

lemma count_swap {G : Type} [AddCommGroup G] [DecidableEq G] (A E : Finset G) :
    (∑ u ∈ E, ((A.filter (fun a => a+u ∈ A)).card : ℝ)) =
      ∑ a ∈ A, ((A.filter (fun b => b-a ∈ E)).card : ℝ) := by
  calc
    _ = ∑ u ∈ E, ∑ a ∈ A, if a+u ∈ A then (1 : ℝ) else 0 := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.natCast_card_filter _ _)
    _ = ∑ a ∈ A, ∑ u ∈ E, if a+u ∈ A then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_boole, translate_card]

set_option maxHeartbeats 800000 in
theorem reindex_local (A : Finset (Fin d → ℤ)) :
    (∑ u ∈ F, ((A.filter (fun a => a+u ∈ A)).card : ℝ)) =
      ∑ a ∈ A, (localCount A a : ℝ) := by
  unfold localCount
  exact @count_swap (Fin d → ℤ) inferInstance inferInstance A F

/-- The correlation lower bound with padded integer centers. Its numerator is
the exact count of ordered pairs of points in A with difference in F. -/
def FiniteCorrelation : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (A : Finset (Fin d → ℤ)), A ⊆ cube L →
    ((A.card : ℝ) / ((centers L).card : ℝ))^10 ≤
      (∑ a ∈ A, (localCount A a : ℝ)) / (((centers L).card : ℝ) * (F.card : ℝ))

private lemma cancel_factor (a b c e : ℝ) (hc : c ≠ 0) :
    a * (c * e) / (b*c) = (a/b)*e := by
  rw [← mul_assoc, mul_right_comm a c e, mul_div_mul_right _ _ hc, div_mul_eq_mul_div₀]

set_option maxRecDepth 2500 in
theorem local_density_gt (hcor : FiniteCorrelation) {L : ℕ} (hL : 10^100 < L)
    (A : Finset (Fin d → ℤ)) (hA : A ⊆ cube L)
    (hdensity : (1/10 : ℚ) < (A.card : ℚ) / (L : ℚ)^d) :
    ∃ a ∈ A, (1/10^10 : ℚ) < (localCount A a : ℚ) / (F.card : ℚ) := by
  by_contra hall
  have hL0 : 0 < L := by omega
  have hδq := padded_density hL hdensity
  let δ : ℝ := (A.card : ℝ) / ((centers L).card : ℝ)
  have hδ : (1/11 : ℝ) < δ := by
    dsimp [δ]
    rw [centers_card, Nat.cast_pow]
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_pow]
      using (Rat.cast_lt (K := ℝ)).2 hδq
  have hδ0 : 0 < δ := (by norm_num : (0 : ℝ) < 1/11).trans hδ
  have hbox : 0 < (F.card : ℝ) := by rw [box_card]; positivity
  have hpPow : 0 < ((centers L).card : ℝ) := by rw [centers_card]; positivity
  let ε : ℝ := 1/10^10
  have hlocal (a : Fin d → ℤ) (ha : a ∈ A) :
      (localCount A a : ℝ) ≤ (F.card : ℝ)*ε := by
    have hq : (localCount A a : ℚ) / (F.card : ℚ) ≤ 1/10^10 :=
      le_of_not_gt (fun h => hall ⟨a, ha, h⟩)
    have hr : (localCount A a : ℝ) / (F.card : ℝ) ≤ ε := by
      dsimp [ε]
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_pow]
        using (Rat.cast_le (K := ℝ)).2 hq
    have hm := (div_le_iff₀ hbox).1 hr
    exact hm.trans_eq (mul_comm _ _)
  have hsum : (∑ a ∈ A, (localCount A a : ℝ)) ≤ (A.card : ℝ) * ((F.card : ℝ)*ε) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hlocal
  have hcancel : (A.card : ℝ) * ((F.card : ℝ)*ε) /
      (((centers L).card : ℝ) * (F.card : ℝ)) = δ*ε := by
    exact cancel_factor _ _ _ _ (ne_of_gt hbox)
  have hbound : δ^10 ≤ δ*ε := by
    exact (hcor L hL0 A hA).trans
      ((div_le_div_of_nonneg_right hsum (mul_nonneg hpPow.le hbox.le)).trans_eq hcancel)
  have hh : (1/11 : ℝ)^9 < δ^9 := by
    exact pow_lt_pow_left₀ hδ (by norm_num) (by decide)
  have hε : ε < δ^9 := (by norm_num [ε] : ε < (1/11 : ℝ)^9).trans hh
  have hfinal := mul_lt_mul_of_pos_left hε hδ0
  rw [← pow_succ'] at hfinal
  exact hbound.not_gt hfinal

theorem box_disproof (hcor : FiniteCorrelation) : ¬ (type_of% @OMA.S_mo_491105.main) := by
  intro h
  obtain ⟨A, hA, hdensity, hsparse⟩ := h (10^100+1) (Nat.lt_succ_self _)
  obtain ⟨a, ha, hgt⟩ := local_density_gt hcor (Nat.lt_succ_self _) A hA hdensity
  exact (hsparse a ha).not_gt hgt

end
end BoxFinite
end

/- Source module Counts. -/
section
namespace BoxFinite

open OMA.S_mo_491105

noncomputable section
open Classical

/-- The real-valued indicator of the set of marked cube points. -/
def hit {n : ℕ} (A : Finset (Fin n → ℤ)) (x : Fin n → ℤ) : ℝ :=
  if x ∈ A then 1 else 0

/-- Translation identifies the contributing centers with all marked points,
preserving any weight evaluated at the translated point. -/
private theorem center_weight_aux {n : ℕ} (C A : Finset (Fin n → ℤ)) (u : Fin n → ℤ)
    (covered : ∀ a ∈ A, a-u ∈ C) (w : (Fin n → ℤ) → ℝ) :
    (∑ z ∈ C, hit A (z+u) * w (z+u)) = ∑ a ∈ A, w a := by
  classical
  calc
    _ = ∑ z ∈ C.filter (fun z => z+u ∈ A), w (z+u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z+u ∈ A <;> simp [hit, hz]
    _ = _ := by
      apply Finset.sum_nbij' (fun z => z+u) (fun a => a-u)
      · intro z hz
        exact (Finset.mem_filter.1 hz).2
      · intro a ha
        exact Finset.mem_filter.2 ⟨covered a ha, by simpa using ha⟩
      · intro z _
        exact add_sub_cancel_right z u
      · intro a _
        exact sub_add_cancel a u
      · intro z _
        rfl

private theorem center_hit_aux {n : ℕ} (C A : Finset (Fin n → ℤ)) (u : Fin n → ℤ)
    (covered : ∀ a ∈ A, a-u ∈ C) :
    (∑ z ∈ C, hit A (z+u)) = (A.card : ℝ) := by
  simpa using center_weight_aux C A u covered (fun _ => (1 : ℝ))

private theorem center_hits_aux {n : ℕ} (C A : Finset (Fin n → ℤ)) (u v : Fin n → ℤ)
    (covered : ∀ a ∈ A, a-u ∈ C) :
    (∑ z ∈ C, hit A (z+u) * hit A (z+v)) = ∑ a ∈ A, hit A (a+(v-u)) := by
  have h : ∀ z : Fin n → ℤ, z+u+(v-u) = z+v := fun z => by abel
  simpa only [h] using center_weight_aux C A u covered (fun a => hit A (a+(v-u)))

private theorem center_hit_of_subset {n : ℕ} (C A Q E : Finset (Fin n → ℤ))
    (u : Fin n → ℤ) (geom : ∀ a ∈ Q, u ∈ E → a-u ∈ C) :
    A ⊆ Q → u ∈ E → (∑ z ∈ C, hit A (z+u)) = (A.card : ℝ) :=
  fun hA hu => center_hit_aux C A u (fun a ha => geom a (hA ha) hu)

private theorem center_hits_of_subset {n : ℕ} (C A Q E : Finset (Fin n → ℤ))
    (u v : Fin n → ℤ) (geom : ∀ a ∈ Q, u ∈ E → a-u ∈ C) :
    A ⊆ Q → u ∈ E → (∑ z ∈ C, hit A (z+u) * hit A (z+v)) =
      ∑ a ∈ A, hit A (a+(v-u)) :=
  fun hA hu => center_hits_aux C A u v (fun a ha => geom a (hA ha) hu)

theorem center_hit {L : ℕ} {A : Finset (Fin d → ℤ)} {u : Fin d → ℤ} :
    A ⊆ cube L → u ∈ offsets → (∑ z ∈ centers L, hit A (z+u)) = (A.card : ℝ) :=
  @center_hit_of_subset d (centers L) A (cube L) offsets u
    (fun a => @sub_mem_centers L a u)

/-- The identity places no restriction on the second offset. -/
theorem center_hits {L : ℕ} {A : Finset (Fin d → ℤ)} {u v : Fin d → ℤ} :
    A ⊆ cube L → u ∈ offsets → (∑ z ∈ centers L, hit A (z+u) * hit A (z+v)) =
      ∑ a ∈ A, hit A (a+(v-u)) :=
  @center_hits_of_subset d (centers L) A (cube L) offsets u v
    (fun a => @sub_mem_centers L a u)

end
end BoxFinite
end

/- Source module FiniteProduct. -/
section
/-! Tensorization of a weighted two-function lower bound on finite spaces. -/

namespace BoxProduct
open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The one-coordinate inequality; no normalization of the weights is assumed. -/
def OneStep (μ : α → ℝ) (ν : β → ℝ) (J : α → β → ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    (∑ x, μ x * f x) ^ 5 * (∑ y, ν y * g y) ^ 5 ≤
      ∑ x, ∑ y, J x y * (f x ^ 5 * g y ^ 5)

/-- Iterated integration against the product of the coordinate weights. -/
noncomputable def mean (μ : α → ℝ) :
    (d : ℕ) → ((Fin d → α) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d + 1, f => ∑ x, μ x * mean μ d (fun xs => f (Fin.cons x xs))

/-- Iterated integration against independent copies of the same joint weight J. -/
noncomputable def joint (J : α → β → ℝ) :
    (d : ℕ) → ((Fin d → α) → (Fin d → β) → ℝ) → ℝ
  | 0, h => h Fin.elim0 Fin.elim0
  | d + 1, h => ∑ x, ∑ y, J x y *
      joint J d (fun xs ys => h (Fin.cons x xs) (Fin.cons y ys))

theorem mean_nonneg (μ : α → ℝ) (hμ : ∀ x, 0 ≤ μ x) (d : ℕ)
    (f : (Fin d → α) → ℝ) (hf : ∀ xs, 0 ≤ f xs) : 0 ≤ mean μ d f := by
  induction d with
  | zero => exact hf Fin.elim0
  | succ d ih =>
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (hμ x) (ih _ (fun xs => hf (Fin.cons x xs)))

/-- The one-coordinate inequality tensorizes for two arbitrary nonnegative functions. -/
theorem tensorize (μ : α → ℝ) (ν : β → ℝ) (J : α → β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hJ : ∀ x y, 0 ≤ J x y)
    (hstep : OneStep μ ν J) (d : ℕ)
    (f : (Fin d → α) → ℝ) (g : (Fin d → β) → ℝ)
    (hf : ∀ xs, 0 ≤ f xs) (hg : ∀ ys, 0 ≤ g ys) :
    mean μ d f ^ 5 * mean ν d g ^ 5 ≤ joint J d (fun xs ys => f xs ^ 5 * g ys ^ 5) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    let F := fun x => mean μ d (fun xs => f (Fin.cons x xs))
    let G := fun y => mean ν d (fun ys => g (Fin.cons y ys))
    have hF (x) : 0 ≤ F x := mean_nonneg μ hμ d _ (fun xs => hf (Fin.cons x xs))
    have hG (y) : 0 ≤ G y := mean_nonneg ν hν d _ (fun ys => hg (Fin.cons y ys))
    apply (hstep F G hF hG).trans
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (hJ x y)
    exact ih _ _ (fun xs => hf (Fin.cons x xs)) (fun ys => hg (Fin.cons y ys))

private lemma sum_cons {γ : Type*} [Fintype γ] (d : ℕ) (h : (Fin (d+1) → γ) → ℝ) :
    (∑ v, h v) = ∑ x, ∑ xs : Fin d → γ, h (Fin.cons x xs) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => γ)
  calc
    _ = ∑ z, h (e z) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type (fun z => h (e z))

theorem mean_eq_sum (μ : α → ℝ) (d : ℕ) (f : (Fin d → α) → ℝ) :
    mean μ d f = ∑ xs, (∏ i, μ (xs i)) * f xs := by
  classical
  induction d with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [mean, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ d ih =>
    rw [sum_cons]
    simp only [mean, ih, Finset.mul_sum, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]

theorem joint_eq_sum (J : α → β → ℝ) (d : ℕ)
    (h : (Fin d → α) → (Fin d → β) → ℝ) :
    joint J d h = ∑ xs, ∑ ys, (∏ i, J (xs i) (ys i)) * h xs ys := by
  classical
  induction d with
  | zero =>
    simp only [joint, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1
  | succ d ih =>
    conv_rhs => rw [sum_cons]
    apply Fintype.sum_congr
    intro x
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro xs
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- Explicit two-function bound for the actual product masses on finite vectors. -/
theorem tensorize_sum (μ : α → ℝ) (ν : β → ℝ) (J : α → β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hJ : ∀ x y, 0 ≤ J x y)
    (hstep : OneStep μ ν J) (d : ℕ)
    (f : (Fin d → α) → ℝ) (g : (Fin d → β) → ℝ)
    (hf : ∀ xs, 0 ≤ f xs) (hg : ∀ ys, 0 ≤ g ys) :
    (∑ xs, (∏ i, μ (xs i)) * f xs) ^ 5 * (∑ ys, (∏ i, ν (ys i)) * g ys) ^ 5 ≤
      ∑ xs, ∑ ys, (∏ i, J (xs i) (ys i)) * (f xs ^ 5 * g ys ^ 5) := by
  simpa only [mean_eq_sum, joint_eq_sum] using tensorize μ ν J hμ hν hJ hstep d f g hf hg

end BoxProduct
end

/- Source module ScalarNoise. -/
section
namespace BoxNoise

private noncomputable def gap (x : ℝ) : ℝ :=
  Real.log ((1 + 8 * x ^ 5) / 9) - 5 * (x - 1) + (x ^ 5 - 1) / 9

private def aux (x : ℝ) : ℝ :=
  8 * ((x ^ 4 - 1) ^ 2 + x * (x ^ 3 - 1) ^ 2 +
    x ^ 2 * (x ^ 2 - 1) ^ 2 + x ^ 3 * (x - 1) ^ 2) +
    (1 + x + x ^ 2 + x ^ 3)

private noncomputable def slope (x : ℝ) : ℝ :=
  5 * (x - 1) * aux x / (9 * (1 + 8 * x ^ 5))

private lemma gap_deriv (x : ℝ) (hx : 0 ≤ x) : HasDerivAt gap (slope x) x := by
  have hpos : 0 < 1 + 8 * x ^ 5 := by positivity
  have hp := hasDerivAt_pow 5 x
  have ht := (((hp.const_mul 8).const_add 1).div_const 9).log (by simpa using (ne_of_gt (div_pos hpos (by norm_num : (0:ℝ)<9))))
  have hu := ((hasDerivAt_id x).sub_const 1).const_mul 5
  have hv := (hp.sub_const 1).div_const 9
  have hd := (ht.sub hu).add hv
  apply hd.congr_deriv
  dsimp [slope, aux]
  field_simp [ne_of_gt hpos]
  ring

/-- Scalar estimate for the one-fifth reverse noise inequality. -/
theorem scalar (x : ℝ) (hx : 0 ≤ x) :
    5 * (x - 1) - (x ^ 5 - 1) / 9 ≤ Real.log ((1 + 8 * x ^ 5) / 9) := by
  have h₁ : gap 1 = 0 := by norm_num [gap]
  have cont {s : Set ℝ} (hs : s ⊆ Set.Ici 0) : ContinuousOn gap s :=
    fun t ht => (gap_deriv t (hs ht)).continuousAt.continuousWithinAt
  have ha (t : ℝ) (ht : 0 ≤ t) : 0 ≤ aux t := by unfold aux; positivity
  have hgap : 0 ≤ gap x := by
    rcases le_total x 1 with h | h
    · have hm : AntitoneOn gap (Set.Icc 0 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc 0 1)
        · exact cont fun _ ht => ht.1
        · intro t ht
          exact (gap_deriv t (interior_subset ht).1).hasDerivWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := (interior_subset ht).1
          have ht1 : t ≤ 1 := (interior_subset ht).2
          unfold slope
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (sub_nonpos.mpr ht1)) (ha t ht0)) (by positivity)
      simpa [h₁] using hm (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx,h⟩)
        (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) h
    · have hm : MonotoneOn gap (Set.Ici 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Ici 1)
        · exact cont (s := Set.Ici 1) fun _ ht => le_trans (zero_le_one : (0:ℝ) ≤ 1) ht
        · intro t ht
          exact (gap_deriv t (le_trans zero_le_one (interior_subset ht))).hasDerivWithinAt
        · intro t ht
          have ht1 : 1 ≤ t := interior_subset ht
          have ht0 : 0 ≤ t := le_trans zero_le_one ht1
          unfold slope
          exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1)) (ha t ht0))
            (by positivity)
      simpa [h₁] using hm (show (1:ℝ) ∈ Set.Ici (1:ℝ) by simp) h h
  unfold gap at hgap
  linarith

end BoxNoise
end

/- Source module MeanNoise. -/
section
namespace BoxNoise

open scoped BigOperators

/-- A weighted finite form of the scalar noise inequality at exponent one fifth. -/
theorem mean_log_smoothed {ι : Type*} [Fintype ι] (μ f : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (ht : ∑ i, μ i = 1) (hf : ∀ i, 0 ≤ f i)
    (hmean : 0 < ∑ i, μ i * f i) :
    5 * Real.log (∑ i, μ i * f i) ≤
      ∑ i, μ i * Real.log ((8 * f i ^ 5 + (∑ k, μ k * f k ^ 5)) / 9) := by
  classical
  let B : ℝ := ∑ i, μ i * f i ^ 5
  have hB : 0 < B := by
    obtain ⟨i, hi, hif⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun i _ => mul_nonneg (hμ i) (hf i))).mp hmean
    have him : 0 < μ i := lt_of_le_of_ne (hμ i) (by rintro h; simp [← h] at hif)
    have hif' : 0 < f i := lt_of_le_of_ne (hf i) (by rintro h; simp [← h] at hif)
    exact Finset.sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (hμ k) (pow_nonneg (hf k) 5)) |>.mpr
        ⟨i, hi, mul_pos him (pow_pos hif' 5)⟩
  let b : ℝ := B ^ (1 / 5 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hb5 : b ^ 5 = B := by
    change (B ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = B
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    norm_num
  have hpoint (i : ι) :
      5 * (f i / b - 1) - ((f i / b)^5 - 1) / 9 + 5 * Real.log b ≤
      Real.log ((8 * f i ^ 5 + B) / 9) := by
    have h0 : 0 < (1 + 8 * (f i / b)^5)/9 := by have := hf i; positivity
    calc
      _ ≤ Real.log ((1 + 8 * (f i / b)^5) / 9) + 5 * Real.log b :=
        add_le_add_left (scalar _ (div_nonneg (hf i) hb.le)) _
      _ = _ := by
        rw [← show  Real.log (b^5) = 5 * Real.log b by simp [Real.log_pow], ← Real.log_mul h0.ne' (pow_ne_zero 5 hb.ne'), ← hb5]
        congr 1
        field_simp
        ring
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hμ i))
  have hleft :
      (∑ i, μ i * (5 * (f i / b - 1) - ((f i / b)^5 - 1) / 9 + 5 * Real.log b)) =
      5 * (∑ i, μ i * f i) / b - 5 - B / (9 * b^5) + 1/9 + 5*Real.log b := by
    calc
      _ = ∑ i, (5 * (μ i * f i) / b - 5 * μ i - (μ i * f i^5) / (9 * b^5) +
          μ i / 9 + (5 * Real.log b) * μ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.mul_sum, ht, mul_one, B]
  rw [hleft, ← hb5, show b^5 / (9 * b^5) = 1/9 by field_simp] at hsum
  have hlog := Real.log_le_sub_one_of_pos (div_pos hmean hb)
  rw [Real.log_div hmean.ne' hb.ne'] at hlog
  calc
    _ ≤ 5 * (∑ i, μ i * f i) / b - 5 - 1/9 + 1/9 + 5 * Real.log b := by
      linarith [show 5 * (∑ i, μ i * f i) / b = 5 * ((∑ i, μ i * f i) / b) by ring]
    _ ≤ _ := by simpa [hb5, B] using hsum

end BoxNoise
end

/- Source module OneCoordinateCore. -/
section
open Finset

namespace BoxNoise

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def avg (μ f : ι → ℝ) : ℝ := ∑ x, μ x * f x

private def joint (R : ι → κ → ℝ) (h : ι → κ → ℝ) : ℝ :=
  ∑ x, ∑ y, R x y * h x y

private theorem joint_add (R : ι → κ → ℝ) (h k : ι → κ → ℝ) :
    joint R (fun x y ↦ h x y + k x y) = joint R h + joint R k := by
  simp [joint, mul_add, sum_add_distrib]

private theorem joint_mul (R : ι → κ → ℝ) (t : ℝ) (h : ι → κ → ℝ) :
    joint R (fun x y ↦ t * h x y) = t * joint R h := by
  simp [joint, mul_left_comm, mul_sum]

private theorem joint_left (R : ι → κ → ℝ) (μ f : ι → ℝ)
    (hr : ∀ x, ∑ y, R x y = μ x) :
    joint R (fun x _ ↦ f x) = avg μ f := by
  simp [joint, avg, ← sum_mul, hr]

private theorem joint_right (R : ι → κ → ℝ) (ν g : κ → ℝ)
    (hc : ∀ y, ∑ x, R x y = ν y) :
    joint R (fun _ y ↦ g y) = avg ν g := by
  unfold joint avg
  rw [sum_comm]
  simp only [← sum_mul, hc]

private theorem joint_const (R : ι → κ → ℝ) (μ : ι → ℝ) (t : ℝ)
    (hr : ∀ x, ∑ y, R x y = μ x) (hμ : ∑ x, μ x = 1) :
    joint R (fun _ _ ↦ t) = t := by
  rw [joint_left R μ (fun _ ↦ t) hr]
  simp [avg, ← sum_mul, hμ]

private theorem refresh_identity (R J : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (hr : ∀ x, ∑ y, R x y = μ x) (hc : ∀ y, ∑ x, R x y = ν y)
    (hμ : ∑ x, μ x = 1)
    (hdecomp : ∀ x y, J x y = (64 / 81) * R x y + (17 / 81) * (μ x * ν y))
    (u : ι → ℝ) (v : κ → ℝ) :
    joint R (fun x y ↦ ((8 * u x + avg μ u) / 9) * ((8 * v y + avg ν v) / 9)) =
      joint J (fun x y ↦ u x * v y) := by
  have hj : joint J (fun x y ↦ u x * v y) =
      (64 / 81) * joint R (fun x y ↦ u x * v y) +
      (17 / 81) * (avg μ u * avg ν v) := by
    unfold joint
    simp_rw [hdecomp]
    calc
      _ = ∑ x, ∑ y, ((64 / 81) * (R x y * (u x * v y)) +
          (17 / 81) * (μ x * u x * (ν y * v y))) := by
        apply sum_congr rfl; intro x _
        apply sum_congr rfl; intro y _
        ring
      _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul, avg]
  rw [hj]
  have hex (x : ι) (y : κ) :
      ((8 * u x + avg μ u) / 9) * ((8 * v y + avg ν v) / 9) =
      (64 / 81) * (u x * v y) + (8 * avg ν v / 81) * u x +
        (8 * avg μ u / 81) * v y + (avg μ u * avg ν v / 81) := by ring
  simp_rw [hex]
  rw [joint_add, joint_add, joint_add, joint_mul, joint_mul, joint_mul,
    joint_left R μ u hr, joint_right R ν v hc, joint_const R μ _ hr hμ]
  ring

private theorem avg_fifth_pos (μ f : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hf : ∀ i, 0 ≤ f i) (h : 0 < avg μ f) :
    0 < avg μ (fun i ↦ f i ^ 5) := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i (_ : i ∈ (univ : Finset ι)) ↦ mul_nonneg (hμ i) (hf i))).mp h
  have hparts := (mul_pos_iff.mp hi).resolve_right (fun h ↦ (not_lt_of_ge (hμ i)) h.1)
  exact (Finset.sum_pos_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset ι)) ↦
    mul_nonneg (hμ i) (pow_nonneg (hf i) 5))).mpr
    ⟨i, mem_univ i, mul_pos hparts.1 (pow_pos hparts.2 _)⟩

/-- One-coordinate inequality from the two scalar log-mean estimates. -/
theorem oneCoordinate_of_scalar (μ : ι → ℝ) (ν : κ → ℝ) (J : ι → κ → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hm : ∑ i, μ i = 1) (hn : ∑ j, ν j = 1)
    (hr : ∀ i, ∑ j, J i j = μ i) (hc : ∀ j, ∑ i, J i j = ν j)
    (hJ : ∀ i j, (17 / 81 : ℝ) * μ i * ν j ≤ J i j)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hsf : 0 < ∑ i, μ i * f i → 5 * Real.log (∑ i, μ i * f i) ≤
      ∑ i, μ i * Real.log ((8 * f i ^ 5 + ∑ k, μ k * f k ^ 5) / 9))
    (hsg : 0 < ∑ j, ν j * g j → 5 * Real.log (∑ j, ν j * g j) ≤
      ∑ j, ν j * Real.log ((8 * g j ^ 5 + ∑ k, ν k * g k ^ 5) / 9)) :
    (∑ i, μ i * f i) ^ 5 * (∑ j, ν j * g j) ^ 5 ≤
      ∑ i, ∑ j, J i j * (f i ^ 5 * g j ^ 5) := by
  let R (i : ι) (j : κ) := (81 * J i j - 17 * μ i * ν j) / 64
  have hR i j : 0 ≤ R i j := by dsimp [R]; linarith [hJ i j]
  have rr i : ∑ j, R i j = μ i := by
    simp only [R, ← sum_div, sum_sub_distrib, ← mul_sum, hr, hn]
    ring
  have rc j : ∑ i, R i j = ν j := by
    simp only [R, ← sum_div, sum_sub_distrib, ← sum_mul, ← mul_sum, hc, hm]
    ring
  have hdec i j : J i j = (64 / 81) * R i j + (17 / 81) * (μ i * ν j) := by
    dsimp [R]; ring
  have jpos i j : 0 ≤ J i j :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (hμ i)) (hν j)) (hJ i j)
  have rhs : 0 ≤ ∑ i, ∑ j, J i j * (f i ^ 5 * g j ^ 5) :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (jpos i j)
      (mul_nonneg (pow_nonneg (hf i) _) (pow_nonneg (hg j) _))
  rcases (sum_nonneg (fun i (_ : i ∈ (univ : Finset ι)) ↦ mul_nonneg (hμ i) (hf i))).eq_or_lt with h | fp
  · simpa [← h] using rhs
  rcases (sum_nonneg (fun j (_ : j ∈ (univ : Finset κ)) ↦ mul_nonneg (hν j) (hg j))).eq_or_lt with h | gp
  · simpa [← h] using rhs
  let U i := (8 * f i ^ 5 + avg μ (fun x ↦ f x ^ 5)) / 9
  let V j := (8 * g j ^ 5 + avg ν (fun x ↦ g x ^ 5)) / 9
  have Upos i : 0 < U i := by
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (pow_nonneg (hf i) _))
      (avg_fifth_pos μ f hμ hf fp)) (by norm_num)
  have Vpos j : 0 < V j := by
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (pow_nonneg (hg j) _))
      (avg_fifth_pos ν g hν hg gp)) (by norm_num)
  let w (z : ι × κ) := R z.1 z.2
  have hw : ∑ z, w z = 1 := by simp [w, Fintype.sum_prod_type, rr, hm]
  have hjensen := convexOn_exp.map_sum_le (t := (univ : Finset (ι × κ)))
    (w := w) (p := fun z ↦ Real.log (U z.1) + Real.log (V z.2))
    (fun z _ ↦ hR z.1 z.2) hw (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, Fintype.sum_prod_type, w, Real.exp_add, Real.exp_log (Upos _),
    Real.exp_log (Vpos _)] at hjensen
  change Real.exp (joint R (fun i j ↦ Real.log (U i) + Real.log (V j))) ≤
    joint R (fun i j ↦ U i * V j) at hjensen
  rw [joint_add, joint_left R μ _ rr, joint_right R ν _ rc] at hjensen
  have hf' : 5 * Real.log (avg μ f) ≤ avg μ (fun i ↦ Real.log (U i)) := hsf fp
  have hg' : 5 * Real.log (avg ν g) ≤ avg ν (fun j ↦ Real.log (V j)) := hsg gp
  have hlog := (Real.exp_le_exp.mpr (add_le_add hf' hg')).trans hjensen
  have e5 (a : ℝ) (ha : 0 < a) : Real.exp (5 * Real.log a) = a ^ 5 := by
    convert Real.exp_log (pow_pos ha 5) using 1
    norm_num [Real.log_pow]
  rw [Real.exp_add, e5 (avg μ f) fp, e5 (avg ν g) gp] at hlog
  exact hlog.trans_eq (refresh_identity R J μ ν rr rc hm hdec _ _)

end BoxNoise
end

/- Source module OneCoordinate. -/
section
open Finset

namespace BoxNoise

/-- One-coordinate reverse inequality for a joint law whose independent component is
at least 17/81 of the product of its marginals. Both measures may have zero atoms. -/
theorem oneCoordinate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → ℝ) (ν : κ → ℝ) (J : ι → κ → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hm : ∑ i, μ i = 1) (hn : ∑ j, ν j = 1)
    (hr : ∀ i, ∑ j, J i j = μ i) (hc : ∀ j, ∑ i, J i j = ν j)
    (hJ : ∀ i j, (17 / 81 : ℝ) * μ i * ν j ≤ J i j)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    (∑ i, μ i * f i) ^ 5 * (∑ j, ν j * g j) ^ 5 ≤
      ∑ i, ∑ j, J i j * (f i ^ 5 * g j ^ 5) :=
  oneCoordinate_of_scalar μ ν J hμ hν hm hn hr hc hJ f g hf hg
    (mean_log_smoothed μ f hμ hm hf) (mean_log_smoothed ν g hν hn hg)

end BoxNoise
end

/- Source module ProductNoise. -/
section
namespace BoxNoise
open Finset

/-- A finite joint distribution with this minorization has the two-function
reverse inequality in every dimension, with the actual product weights. -/
theorem product_reverse_fifth {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (J : α → β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hm : ∑ x, μ x = 1) (hn : ∑ y, ν y = 1)
    (hr : ∀ x, ∑ y, J x y = μ x) (hc : ∀ y, ∑ x, J x y = ν y)
    (hJ : ∀ x y, (17 / 81 : ℝ) * μ x * ν y ≤ J x y) (d : ℕ)
    (f : (Fin d → α) → ℝ) (g : (Fin d → β) → ℝ)
    (hf : ∀ xs, 0 ≤ f xs) (hg : ∀ ys, 0 ≤ g ys) :
    (∑ xs, (∏ i, μ (xs i)) * f xs) ^ 5 * (∑ ys, (∏ i, ν (ys i)) * g ys) ^ 5 ≤
      ∑ xs, ∑ ys, (∏ i, J (xs i) (ys i)) * (f xs ^ 5 * g ys ^ 5) := by
  have hnonneg (x y) : 0 ≤ J x y := le_trans
    (mul_nonneg (mul_nonneg (by norm_num) (hμ x)) (hν y)) (hJ x y)
  exact BoxProduct.tensorize_sum μ ν J hμ hν hnonneg
    (oneCoordinate μ ν J hμ hν hm hn hr hc hJ) d f g hf hg

end BoxNoise
end

/- Source module BoxShifts. -/
section
namespace BoxShifts
open OMA.S_mo_491105

set_option maxRecDepth 2500 in
def shift {n : ℕ} (xs : Fin n → Fin 2001) : Fin n → ℤ :=
  fun i => ((xs i).val : ℤ) - 1000

/- The displacement encoding used by the one-coordinate law is a
bijection onto the exact finite set F in the official statement. -/
set_option maxRecDepth 2500 in
private noncomputable def shiftBox (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-1000 : ℤ) 1000)

set_option maxRecDepth 2500 in
private noncomputable def indexEquivAux (n : ℕ) : (Fin n → Fin 2001) ≃ ↥(shiftBox n) where
  toFun xs := ⟨shift xs, Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (by
    have h := (xs i).isLt
    change -1000 ≤ ((xs i).val : ℤ) - 1000 ∧ ((xs i).val : ℤ) - 1000 ≤ 1000
    omega))⟩
  invFun x := fun i => ⟨(x.val i + 1000).toNat, by
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp x.property i)
    omega⟩
  left_inv xs := by
    funext i
    apply Fin.ext
    change (((xs i).val : ℤ) - 1000 + 1000).toNat = (xs i).val
    omega
  right_inv x := by
    apply Subtype.ext
    funext i
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp x.property i)
    change (((x.val i + 1000).toNat : ℤ) - 1000) = x.val i
    omega

set_option maxRecDepth 2500 in
private theorem sum_shift_aux (n : ℕ) {R : Type*} [AddCommMonoid R] (f : (Fin n → ℤ) → R) :
    (∑ xs : Fin n → Fin 2001, f (shift xs)) = ∑ h ∈ shiftBox n, f h := by
  classical
  calc
    _ = ∑ h : ↥(shiftBox n), f h := Fintype.sum_equiv (indexEquivAux n) _ _ (fun _ => rfl)
    _ = _ := Finset.sum_coe_sort (shiftBox n) f

set_option maxRecDepth 2500 in
theorem sum_shift {R : Type*} [AddCommMonoid R] (f : (Fin d → ℤ) → R) :
    (∑ xs : Fin d → Fin 2001, f (shift xs)) = ∑ h ∈ F, f h :=
  sum_shift_aux d f

end BoxShifts
end

/- Source module ProductPushforward. -/
section
namespace BoxProduct
open Finset

/-- Applying a coordinatewise map to independent draws from J gives the
product law of the one-coordinate image weights. -/
theorem pushforward {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : α → β → ℝ) (δ : α → β → γ) (μ : γ → ℝ)
    (himage : ∀ h : γ → ℝ, (∑ x, ∑ y, J x y * h (δ x y)) = ∑ z, μ z * h z)
    (d : ℕ) (h : (Fin d → γ) → ℝ) :
    joint J d (fun xs ys => h (fun i => δ (xs i) (ys i))) = mean μ d h := by
  induction d with
  | zero => exact congrArg h (Subsingleton.elim _ _)
  | succ d ih =>
    have prep (x : α) (y : β) (xs : Fin d → α) (ys : Fin d → β) :
        (fun i : Fin (d+1) => δ ((Fin.cons x xs : Fin (d+1) → α) i) ((Fin.cons y ys : Fin (d+1) → β) i)) =
          Fin.cons (δ x y) (fun i => δ (xs i) (ys i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [joint, mean, prep]
    change (∑ x, ∑ y, J x y * joint J d
      (fun xs ys => (fun zs => h (Fin.cons (δ x y) zs)) (fun i => δ (xs i) (ys i)))) = _
    refine Eq.trans ?_ (himage (fun z => mean μ d (fun zs => h (Fin.cons z zs))))
    apply Fintype.sum_congr
    intro x
    apply Fintype.sum_congr
    intro y
    exact congrArg (fun r => J x y * r) (ih (fun zs => h (Fin.cons (δ x y) zs)))

/-- Explicit finite sums expressing the pushforward identity. -/
theorem pushforward_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : α → β → ℝ) (δ : α → β → γ) (μ : γ → ℝ)
    (himage : ∀ h : γ → ℝ, (∑ x, ∑ y, J x y * h (δ x y)) = ∑ z, μ z * h z)
    (d : ℕ) (h : (Fin d → γ) → ℝ) :
    (∑ xs : Fin d → α, ∑ ys : Fin d → β, (∏ i, J (xs i) (ys i)) * h (fun i => δ (xs i) (ys i))) =
      ∑ zs, (∏ i, μ (zs i)) * h zs := by
  simpa only [joint_eq_sum, mean_eq_sum] using pushforward J δ μ himage d h

/-- The displacement of d independent pairs is uniform on all vectors if the
displacement of one pair has a constant mass c at every atom. -/
theorem uniform_pushforward_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : α → β → ℝ) (δ : α → β → γ) (c : ℝ)
    (himage : ∀ h : γ → ℝ, (∑ x, ∑ y, J x y * h (δ x y)) = c * ∑ z, h z)
    (d : ℕ) (h : (Fin d → γ) → ℝ) :
    (∑ xs : Fin d → α, ∑ ys : Fin d → β, (∏ i, J (xs i) (ys i)) *
      h (fun i => δ (xs i) (ys i))) = c ^ d * ∑ zs, h zs := by
  classical
  have hs (g : γ → ℝ) : (∑ x, ∑ y, J x y * g (δ x y)) = ∑ z, c * g z := by
    simpa only [Finset.mul_sum] using himage g
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum] using
    pushforward_sum J δ (fun _ => c) hs d h

end BoxProduct
end

/- Source module IntervalFibers. -/
section
namespace IntervalCoupling
open Finset

abbrev S := Fin 1001
abbrev D := Fin 2001
abbrev P := S × S

def disp (z : P) : D := ⟨z.2.val + (1000-z.1.val), by have := z.2.isLt; omega⟩
def leftPoint (d : D) : S := ⟨1000-d.val/2, by omega⟩
def rightPoint (d : D) : S := ⟨(d.val+1)/2, by have := d.isLt; omega⟩
def point (d : D) : P := (leftPoint d, rightPoint d)

theorem disp_point (d : D) : disp (point d)=d := by
  apply Fin.ext
  change (d.val+1)/2+(1000-(1000-d.val/2))=d.val
  have := d.isLt
  omega

def reverseIndex (d : D) : D := ⟨2000-d.val,by omega⟩
def reverseEquiv : D ≃ D where
  toFun := reverseIndex
  invFun := reverseIndex
  left_inv := by intro d; apply Fin.ext; change 2000-(2000-d.val)=d.val; have := d.isLt; omega
  right_inv := by intro d; apply Fin.ext; change 2000-(2000-d.val)=d.val; have := d.isLt; omega

theorem disp_swap (a b : S) : disp (b,a)=reverseIndex (disp (a,b)) := by
  apply Fin.ext
  change a.val+(1000-b.val)=2000-(b.val+(1000-a.val))
  have := a.isLt
  have := b.isLt
  omega

def fiber (d : D) : Finset P := univ.filter (fun z => disp z=d)
theorem fiber_pos (d : D) : 1 ≤ (fiber d).card := by
  unfold fiber
  apply Finset.card_pos.2
  refine ⟨point d,?_⟩
  simp only [mem_filter, mem_univ, true_and, disp_point]

private theorem card_fiber_bound {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : α → β) (y : γ)
    (inj : ∀ x z, f x=f z → g x=g z → x=z) :
    (univ.filter (fun x => f x=y)).card ≤ Fintype.card β := by
  rw [←card_univ]
  apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
  intro x hx z hz he
  simp only [mem_coe,mem_filter,mem_univ,true_and] at hx hz
  exact inj x z (hx.trans hz.symm) he

theorem fiber_le (d : D) : (fiber d).card ≤ 1001 := by
  have inj (z w : P) (hd : disp z=disp w) (he : z.1=w.1) : z=w := by
    have h := congrArg Fin.val hd
    change z.2.val+(1000-z.1.val)=w.2.val+(1000-w.1.val) at h
    have hf : z.1.val=w.1.val := congrArg Fin.val he
    exact Prod.ext he (Fin.ext (by omega))
  simpa only [fiber,S,Fintype.card_fin] using card_fiber_bound disp Prod.fst d inj

def parity (d : D) : Fin 2 := ⟨d.val%2,Nat.mod_lt _ (by decide)⟩

theorem left_preimages (a : S) : (univ.filter (fun d : D => leftPoint d=a)).card ≤ 2 := by
  change _ ≤ Fintype.card (Fin 2)
  rw [← card_univ]
  apply card_le_card_of_injOn parity (fun _ _ => mem_univ _)
  intro d hd e he hp
  have hxy := congrArg Fin.val ((mem_filter.1 hd).2.trans (mem_filter.1 he).2.symm)
  change 1000-d.val/2=1000-e.val/2 at hxy
  have hpar := congrArg Fin.val hp
  change d.val%2=e.val%2 at hpar
  have := d.isLt
  have := e.isLt
  apply Fin.ext
  omega

theorem right_preimages (a : S) : (univ.filter (fun d : D => rightPoint d=a)).card ≤ 2 := by
  change _ ≤ Fintype.card (Fin 2)
  rw [← card_univ]
  apply card_le_card_of_injOn parity (fun _ _ => mem_univ _)
  intro d hd e he hp
  have hxy := congrArg Fin.val ((mem_filter.1 hd).2.trans (mem_filter.1 he).2.symm)
  change (d.val+1)/2=(e.val+1)/2 at hxy
  have hpar := congrArg Fin.val hp
  change d.val%2=e.val%2 at hpar
  apply Fin.ext
  omega

end IntervalCoupling
end

/- Source module SparseLaw. -/
section
namespace IntervalCoupling
open Finset

noncomputable def base : ℝ := 1 / (2 * 1001^2)
noncomputable def target : ℝ := 1 / 2001
noncomputable def residual (d : D) : ℝ := target - (fiber d).card * base
noncomputable def pre (z : P) : ℝ := base + ∑ d : D, if point d=z then residual d else 0

theorem residual_nonneg (d : D) : 0 ≤ residual d := by
  have h : ((fiber d).card : ℝ) ≤ 1001 := by exact_mod_cast fiber_le d
  dsimp [residual,target,base]
  linarith

theorem residual_le (d : D) : residual d ≤ target-base := by
  have h : 1 ≤ ((fiber d).card : ℝ) := by exact_mod_cast fiber_pos d
  dsimp [residual,target,base]
  linarith

theorem pre_ge (z : P) : base ≤ pre z := by
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro d _
  split
  · exact residual_nonneg d
  · exact le_rfl

private theorem integrate_atoms {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (v : β → α) (r : β → ℝ) (c : ℝ) (g : α → ℝ) :
    ∑ z : α, (c + ∑ d : β, if v d=z then r d else 0)*g z =
      c*(∑ z : α, g z) + ∑ d : β, r d*g (v d) := by
  simp only [add_mul,sum_mul,sum_add_distrib,mul_sum,ite_mul,zero_mul]
  congr 1
  rw [sum_comm]
  simp

theorem integrate_pre (g : P → ℝ) :
    ∑ z : P, pre z*g z = base*(∑ z : P, g z) + ∑ d : D, residual d*g (point d) :=
  integrate_atoms point residual base g

theorem pre_uniform (f : D → ℝ) :
    ∑ z : P, pre z * f (disp z) = target * ∑ d : D, f d := by
  rw [integrate_pre]
  simp only [disp_point]
  have group : ∑ z : P, f (disp z) = ∑ d : D, ((fiber d).card : ℝ)*f d := by
    simpa only [fiber,sum_const,nsmul_eq_mul] using (sum_fiberwise' (univ : Finset P) disp f).symm
  rw [group,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro d _
  unfold residual
  ring

/-- A coordinate projection has at most two residual atoms incident at any
one state. Its incoming residual mass is bounded independently of the state. -/
theorem projection_residual_le (v : D → S) (a : S)
    (hc : (univ.filter (fun d : D => v d=a)).card ≤ 2) :
    (∑ d : D, if v d=a then residual d else 0) ≤ 2*(target-base) := by
  classical
  rw [←sum_filter]
  calc
    _ ≤ ∑ _d ∈ univ.filter (fun d : D => v d=a), (target-base) :=
      sum_le_sum (fun d _ => residual_le d)
    _ = ((univ.filter (fun d : D => v d=a)).card : ℝ)*(target-base) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ 2*(target-base) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      norm_num [target,base]

private theorem left_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (g : α × β → ℝ) (a : α) :
    ∑ z, g z * (if z.1=a then 1 else 0) = ∑ b : β, g (a,b) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp [mul_ite]

private theorem right_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α × β → ℝ) (a : β) :
    ∑ z, g z * (if z.2=a then 1 else 0) = ∑ b : α, g (b,a) := by
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

private theorem weighted_hit {α β : Type*} [DecidableEq α] [Fintype β] (v : β → α)
    (r : β → ℝ) (a : α) :
    (∑ d, r d * (if v d=a then (1:ℝ) else 0)) = ∑ d, if v d=a then r d else 0 := by
  apply sum_congr rfl
  intro d _
  by_cases h : v d=a <;> simp [h]

theorem pre_row_bound (a : S) : ∑ b : S, pre (a,b) ≤ 3/(2*1001:ℝ) := by
  have h := integrate_pre (fun z => if z.1=a then 1 else 0)
  rw [left_sum] at h
  have hcount := left_sum (β := S) (fun _ => (1:ℝ)) a
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,S] at hcount
  rw [hcount] at h
  change _ = base*((1001 : ℕ):ℝ) + ∑ d, residual d * (if leftPoint d=a then (1:ℝ) else 0) at h
  rw [weighted_hit] at h
  norm_num only [Nat.cast_ofNat] at h
  have bound := projection_residual_le leftPoint a (left_preimages a)
  linarith [show base*1001+2*(target-base) ≤ 3/(2*1001:ℝ) by norm_num [base,target]]

theorem pre_col_bound (a : S) : ∑ b : S, pre (b,a) ≤ 3/(2*1001:ℝ) := by
  have h := integrate_pre (fun z => if z.2=a then 1 else 0)
  rw [right_sum] at h
  have hcount := right_sum (α := S) (fun _ => (1:ℝ)) a
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,S] at hcount
  rw [hcount] at h
  change _ = base*((1001 : ℕ):ℝ) + ∑ d, residual d * (if rightPoint d=a then (1:ℝ) else 0) at h
  rw [weighted_hit] at h
  norm_num only [Nat.cast_ofNat] at h
  have bound := projection_residual_le rightPoint a (right_preimages a)
  linarith [show base*1001+2*(target-base) ≤ 3/(2*1001:ℝ) by norm_num [base,target]]

end IntervalCoupling
end

/- Source module SymmetricCoupling. -/
section
namespace IntervalCoupling
open Finset

noncomputable def J (a b : S) : ℝ := (pre (a,b)+pre (b,a))/2
noncomputable def mu (a : S) : ℝ := ∑ b, J a b

theorem symmetry (a b : S) : J a b=J b a := by simp [J,add_comm]
theorem row_sum (a : S) : ∑ b, J a b=mu a := rfl
theorem col_sum (b : S) : ∑ a, J a b=mu b := by
  apply sum_congr rfl
  intro a _
  exact symmetry a b

theorem J_ge_base (a b : S) : base ≤ J a b := by
  unfold J
  linarith [pre_ge (a,b),pre_ge (b,a)]

theorem J_nonneg (a b : S) : 0 ≤ J a b :=
  (by norm_num [base] : 0 ≤ base).trans (J_ge_base a b)
theorem mu_nonneg (a : S) : 0 ≤ mu a := sum_nonneg (fun b _ => J_nonneg a b)

theorem mu_cap (a : S) : mu a ≤ 3/(2*1001:ℝ) := by
  simp only [mu,J,←sum_div,sum_add_distrib]
  linarith [pre_row_bound a,pre_col_bound a]

theorem J_ge (a b : S) : (2/9:ℝ)*mu a*mu b ≤ J a b := by
  have hn := mul_le_mul (mu_cap a) (mu_cap b) (mu_nonneg b) (by norm_num)
  calc
    _ ≤ base := by unfold base; linarith
    _ ≤ _ := J_ge_base a b

theorem J_ge_noise (a b : S) : (17/81:ℝ)*mu a*mu b ≤ J a b := by
  calc
    _ ≤ (2/9:ℝ)*mu a*mu b := 
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (mu_nonneg a)) (mu_nonneg b)
    _ ≤ _ := J_ge a b

theorem uniform_index (f : D → ℝ) :
    ∑ a : S, ∑ b : S, J a b*f (disp (a,b)) = (1/2001:ℝ)*∑ d : D, f d := by
  have h := pre_uniform f
  have hr := pre_uniform (fun d => f (reverseIndex d))
  have re : (∑ d : D, f (reverseIndex d)) = ∑ d : D, f d := reverseEquiv.sum_comp f
  rw [re] at hr
  simp only [Fintype.sum_prod_type] at h hr
  have hr' : (∑ a : S, ∑ b : S, pre (b,a)*f (disp (a,b))) = target*∑ d : D, f d := by
    rw [sum_comm]
    simpa only [←disp_swap] using hr
  simp only [J, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
  rw [h,hr']
  unfold target
  ring

theorem mu_sum : ∑ a, mu a = 1 := by
  have h := uniform_index (fun _ => 1)
  simpa [mu,D] using h

theorem signed_disp (a b : S) : ((disp (a,b)).val : ℤ)-1000=(b.val:ℤ)-a.val := by
  change ((b.val+(1000-a.val):ℕ):ℤ)-1000=(b.val:ℤ)-a.val
  have := a.isLt
  omega

end IntervalCoupling
end

/- Source module UniformBox. -/
section
namespace BoxShifts
open OMA.S_mo_491105 IntervalCoupling Finset

private theorem displacement_indices (n : ℕ) (f : (Fin n → ℤ) → ℝ) :
    (∑ xs : Fin n → S, ∑ ys : Fin n → S, (∏ i, J (xs i) (ys i)) *
      f (fun i => ((ys i).val : ℤ) - (xs i).val)) =
        (1 / 2001 : ℝ) ^ n * ∑ zs : Fin n → D, f (shift zs) := by
  have hh := BoxProduct.uniform_pushforward_sum J (fun x y => disp (x,y))
    (1 / 2001 : ℝ) uniform_index n (fun zs => f (shift zs))
  have hshift (xs ys : Fin n → S) :
      shift (fun i => disp (xs i, ys i)) = (fun i => ((ys i).val : ℤ) - (xs i).val) := by
    funext i
    exact signed_disp (xs i) (ys i)
  simpa only [hshift] using hh

/-- Integration of a function of the signed displacement of d independent
coupled pairs gives the uniform sum on the official box F. -/
theorem joint_displacement_sum (f : (Fin d → ℤ) → ℝ) :
    (∑ xs : Fin d → S, ∑ ys : Fin d → S, (∏ i, J (xs i) (ys i)) *
      f (fun i => ((ys i).val : ℤ) - (xs i).val)) =
        (1 / 2001 : ℝ) ^ d * ∑ h ∈ F, f h := by
  exact (displacement_indices d f).trans (congrArg (fun r => (1 / 2001 : ℝ) ^ d * r) (sum_shift f))

end BoxShifts
end

/- Source module Disproof. -/
section
namespace BoxIntegration
open Finset OMA.S_mo_491105 BoxFinite IntervalCoupling

private def position {n : ℕ} (u : Fin n → S) : Fin n → ℤ := fun i => (u i).val

private lemma position_coord {n : ℕ} (u : Fin n → S) :
    ∀ i, 0 ≤ position u i ∧ position u i ≤ 1000 := by
  intro i
  change 0 ≤ ((u i).val : ℤ) ∧ ((u i).val : ℤ) ≤ 1000
  have hi := (u i).isLt
  omega

private lemma mass_one (n : ℕ) : ∑ u : Fin n → S, ∏ i, mu (u i) = 1 := by
  simpa only [mu_sum, one_pow] using (Fintype.sum_pow mu n).symm

private lemma hit_local (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    (∑ a ∈ A, hit A (a+v)) = ((A.filter (fun a => a+v ∈ A)).card : ℝ) := by
  classical
  simp only [hit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2400000 in
theorem exact_correlation : FiniteCorrelation := by
  intro L hL A hA
  classical
  let I := Fin d → S
  let Z := ↥(centers L)
  let m (u : I) := ∏ i, mu (u i)
  let j (u v : I) := ∏ i, J (u i) (v i)
  let f (z : Z) (u : I) := hit A (z.val + position u)
  let pairs (u v : I) := ∑ a ∈ A, hit A (a+(position v-position u))
  have hcZ : (Fintype.card Z : ℝ) = ((centers L).card : ℝ) := by
    exact_mod_cast Fintype.card_coe (centers L)
  have hZ : 0 < (Fintype.card Z : ℝ) := by
    rw [hcZ, centers_card]
    positivity
  have hcount (u : I) : ∑ z, f z u = (A.card : ℝ) := by
    exact (Finset.sum_coe_sort (centers L) (fun z => hit A (z + position u))).trans
      (by
        apply @BoxFinite.center_hit L A (position u) hA
        simp only [offsets, Fintype.mem_piFinset, Finset.mem_Icc]
        exact position_coord u)
  have hpair (u v : I) : ∑ z, f z u * f z v = pairs u v := by
    exact (Finset.sum_coe_sort (centers L) (fun z =>
      hit A (z + position u) * hit A (z + position v))).trans
      (by
        apply @BoxFinite.center_hits L A (position u) (position v) hA
        simp only [offsets, Fintype.mem_piFinset, Finset.mem_Icc]
        exact position_coord u)
  have h := center_indicator m j f A.card pairs hZ
    (fun u => prod_nonneg fun i _ => mu_nonneg (u i)) (mass_one d)
    (fun z u => by dsimp [f, hit]; split <;> norm_num)
    (fun z u => by dsimp [f, hit]; split <;> norm_num) hcount hpair
    (fun g hg => BoxNoise.product_reverse_fifth mu mu J mu_nonneg mu_nonneg mu_sum mu_sum
      row_sum col_sum J_ge_noise d g g hg hg)
  have hu : (∑ xs, ∑ ys, j xs ys * pairs xs ys) =
      (1/2001 : ℝ)^d * ∑ a ∈ A, (localCount A a : ℝ) := by
    calc
      _ = (1/2001 : ℝ)^d * ∑ v ∈ F, ∑ a ∈ A, hit A (a+v) :=
        BoxShifts.joint_displacement_sum (fun v => ∑ a ∈ A, hit A (a+v))
      _ = _ := by simp_rw [hit_local, reindex_local]
  rw [hu, hcZ] at h
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [box_card, Nat.cast_pow]
      norm_num only [Nat.cast_ofNat]
      rw [div_pow, one_pow]
      ring

end BoxIntegration

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491105.main) :=
  BoxFinite.box_disproof BoxIntegration.exact_correlation
end
