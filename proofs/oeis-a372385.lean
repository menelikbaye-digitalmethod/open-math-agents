import OMAStatements.S_oeis_a372385
import Mathlib

open scoped BigOperators Matrix Polynomial

namespace A372385Proof

section Helpers

private def pairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

private lemma prod_Ioi_eq_prod_pairs {N : ℕ} {α : Type*} [CommMonoid α]
    (f : Fin N → Fin N → α) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j) = ∏ p ∈ pairs N, f p.1 p.2 := by
  have h1 : ∀ i : Fin N,
      (∏ j ∈ Finset.Ioi i, f i j) = ∏ j : Fin N, if i < j then f i j else 1 := by
    intro i
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [Finset.mem_Ioi]
  simp_rw [h1]
  rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
  rfl

private lemma prod_erase_eq_prod_offDiag {N : ℕ} {α : Type*} [CommMonoid α]
    (f : Fin N → Fin N → α) :
    (∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, f p.1 p.2 := by
  have h1 : ∀ i : Fin N,
      (∏ j ∈ Finset.univ.erase i, f i j) = ∏ j : Fin N, if i ≠ j then f i j else 1 := by
    intro i
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [eq_comm]
  simp_rw [h1]
  rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
  congr 1
  ext p
  simp [Finset.mem_offDiag]

private lemma offDiag_eq_pairs_union_swap (N : ℕ) :
    (Finset.univ : Finset (Fin N)).offDiag = pairs N ∪ (pairs N).image Prod.swap := by
  ext ⟨i, j⟩
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, pairs, Finset.mem_filter, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · intro hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl h
    · exact Or.inr ⟨j, i, h, rfl, rfl⟩
  · rintro (h | ⟨a, b, hab, rfl, rfl⟩)
    · exact ne_of_lt h
    · exact ne_of_gt hab

private lemma disjoint_pairs_swap (N : ℕ) :
    Disjoint (pairs N) ((pairs N).image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro ⟨i, j⟩ h1 h2
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
  rcases h2 with ⟨a, b, hab, rfl, rfl⟩
  exact lt_asymm h1 hab

private lemma two_mul_card_pairs (N : ℕ) : 2 * (pairs N).card = N * (N - 1) := by
  have hcard : ((Finset.univ : Finset (Fin N)).offDiag).card =
      (pairs N).card + ((pairs N).image Prod.swap).card := by
    rw [offDiag_eq_pairs_union_swap, Finset.card_union_of_disjoint (disjoint_pairs_swap N)]
  rw [Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
    Finset.card_fin] at hcard
  have hmul : N * N - N = N * (N - 1) := by
    cases N with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  omega

private lemma prod_offDiag_eq_pairs_mul_swap {N : ℕ} {α : Type*} [CommMonoid α]
    (f : Fin N × Fin N → α) :
    (∏ p ∈ (Finset.univ : Finset (Fin N)).offDiag, f p) =
      (∏ p ∈ pairs N, f p) * (∏ p ∈ pairs N, f p.swap) := by
  rw [offDiag_eq_pairs_union_swap, Finset.prod_union (disjoint_pairs_swap N),
    Finset.prod_image (fun a _ b _ h => Prod.swap_injective h)]

private lemma lagrange_poly_eq {N : ℕ} (y : Fin N → ℂ) (hy : Function.Injective y)
    (F : ℂ[X]) (hF : F.natDegree < N) :
    F = ∑ i : Fin N,
      Polynomial.C (F.eval (y i) / ∏ k ∈ Finset.univ.erase i, (y i - y k)) *
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y k)) := by
  let L : ℂ[X] := ∑ i : Fin N,
    Polynomial.C (F.eval (y i) / ∏ k ∈ Finset.univ.erase i, (y i - y k)) *
      ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y k))
  have hL_deg : L.natDegree < N := by
    have hle : L.natDegree ≤ N - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.C (F.eval (y i) /
          ∏ k ∈ Finset.univ.erase i, (y i - y k))).natDegree = 0 := Polynomial.natDegree_C _
      have h2 : (∏ k ∈ Finset.univ.erase i,
          (Polynomial.X - Polynomial.C (y k))).natDegree ≤ N - 1 := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        calc
          ∑ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y k)).natDegree
            ≤ ∑ _k ∈ Finset.univ.erase i, 1 :=
              Finset.sum_le_sum (f := fun k => (Polynomial.X - Polynomial.C (y k)).natDegree)
                fun k _ => by simp
          _ = (Finset.univ.erase i).card := by simp
          _ = N - 1 := by simp [Finset.card_erase_of_mem]
      omega
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hF
    omega
  have hdiff_deg : (F - L).natDegree < N :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le F L) (max_lt hF hL_deg)
  have hcard : (Finset.univ.image y).card = N := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_fin]
  have hzero : F - L = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (F - L)
      (Finset.univ.image y) ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X, L]
      rw [Finset.sum_eq_single j]
      · have hprod_ne : (∏ k ∈ Finset.univ.erase j, (y j - y k)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
          exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (hy h.symm)
        rw [div_mul_cancel₀ _ hprod_ne, sub_self]
      · intro i _ hij
        have hmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        have hzp : (∏ k ∈ Finset.univ.erase i, (y j - y k)) = 0 :=
          Finset.prod_eq_zero hmem (sub_self (y j))
        rw [hzp, mul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rw [hcard]; exact hdiff_deg
  exact sub_eq_zero.mp hzero

private lemma lagrange_eval {N : ℕ} (y : Fin N → ℂ) (hy : Function.Injective y)
    (F : ℂ[X]) (hF : F.natDegree < N) (z : ℂ) (hz : ∀ i, z ≠ y i) :
    F.eval z / ∏ k : Fin N, (z - y k) =
      ∑ i : Fin N, F.eval (y i) / ((∏ k ∈ Finset.univ.erase i, (y i - y k)) * (z - y i)) := by
  have hpoly := lagrange_poly_eq y hy F hF
  have heval : F.eval z =
      ∑ i : Fin N, (F.eval (y i) / ∏ k ∈ Finset.univ.erase i, (y i - y k)) *
        ∏ k ∈ Finset.univ.erase i, (z - y k) := by
    conv_lhs => rw [hpoly]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]
  rw [heval, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ∏ k : Fin N, (z - y k) =
      (z - y i) * ∏ k ∈ Finset.univ.erase i, (z - y k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => z - y k) (Finset.mem_univ i)).symm
  have herase : (∏ k ∈ Finset.univ.erase i, (z - y k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hz k)
  rw [hsplit]
  field_simp [herase]

private lemma lagrange_top_coeff {N : ℕ} (_hN : 0 < N) (y : Fin N → ℂ) (hy : Function.Injective y)
    (F : ℂ[X]) (hF : F.natDegree < N) :
    F.coeff (N - 1) = ∑ i : Fin N, F.eval (y i) / ∏ k ∈ Finset.univ.erase i, (y i - y k) := by
  have hpoly := lagrange_poly_eq y hy F hF
  conv_lhs => rw [hpoly]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    simp [Finset.card_erase_of_mem]
  have hdeg : ∀ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y k)).natDegree ≤ 1 := by
    intro k _; simp
  have hcoeff :
      (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y k))).coeff (N - 1) = 1 := by
    have h1 := Polynomial.coeff_prod_of_natDegree_le (Finset.univ.erase i)
      (fun k => Polynomial.X - Polynomial.C (y k)) 1 hdeg
    rw [hcard, mul_one] at h1
    rw [h1]
    refine Finset.prod_eq_one fun k _ => ?_
    simp [Polynomial.coeff_X]
  rw [hcoeff, mul_one]

private lemma prod_X_sub_C_coeff_sub_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℂ)
    (hs : 0 < s.card) :
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (y k))).coeff (s.card - 1) = - ∑ k ∈ s, y k := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.sum_insert ha]
    simp only [Nat.add_sub_cancel]
    have hdeg_t : (∏ k ∈ t, (Polynomial.X - Polynomial.C (y k))).natDegree = t.card := by
      rw [Polynomial.natDegree_prod _ _ fun k _ => Polynomial.X_sub_C_ne_zero (y k)]
      simp
    have hmonic_t : (∏ k ∈ t, (Polynomial.X - Polynomial.C (y k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (y k)
    have htop : (∏ k ∈ t, (Polynomial.X - Polynomial.C (y k))).coeff t.card = 1 := by
      rw [← hdeg_t]; exact hmonic_t.leadingCoeff
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, htop, mul_one]
    by_cases ht : t.card = 0
    · rw [Finset.card_eq_zero.mp ht]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ht
      have hih := ih (by omega)
      rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hih
      rw [hm, Nat.succ_eq_add_one, Polynomial.coeff_X_mul, hih]
      ring

end Helpers

section SchurDet

private noncomputable def kEntry (u v : ℂ) : ℂ := (v - u) / (1 - u * v)

private noncomputable def kMat {N : ℕ} (y : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = j then 0 else kEntry (y i) (y j)

private lemma kEntry_schur_identity (a b x y : ℂ)
    (hab : b - a ≠ 0) (_h1ab : 1 - a * b ≠ 0) (h1ax : 1 - a * x ≠ 0)
    (h1bx : 1 - b * x ≠ 0) (h1ay : 1 - a * y ≠ 0) (h1by : 1 - b * y ≠ 0)
    (h1xy : 1 - x * y ≠ 0) :
    kEntry x y + (kEntry b x * kEntry a y - kEntry a x * kEntry b y) / kEntry a b =
      (kEntry a x * kEntry b x) * (kEntry a y * kEntry b y) * kEntry x y := by
  have h1 : (y - x) * (b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) +
      ((x - b) * (y - a) * (1 - a * x) * (1 - b * y) -
       (x - a) * (y - b) * (1 - b * x) * (1 - a * y)) * (1 - a * b) * (1 - x * y) =
      (x - a) * (x - b) * (y - a) * (y - b) * (y - x) * (b - a) := by ring
  have hden : (b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hab h1ax) h1bx) h1ay) h1by) h1xy
  apply mul_right_cancel₀ hden
  simp only [kEntry]
  have ht1 : (y - x) / (1 - x * y) *
      ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
      (y - x) * (b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) := by
    calc
      (y - x) / (1 - x * y) *
          ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))
        = ((y - x) / (1 - x * y) * (1 - x * y)) *
            ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ h1xy]; ring
  have ht2 : (((x - b) / (1 - b * x) * ((y - a) / (1 - a * y)) -
        (x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) / ((b - a) / (1 - a * b))) *
      ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
      ((x - b) * (y - a) * (1 - a * x) * (1 - b * y) -
       (x - a) * (y - b) * (1 - b * x) * (1 - a * y)) * (1 - a * b) * (1 - x * y) := by
    have ha : ((x - b) / (1 - b * x) * ((y - a) / (1 - a * y))) *
        ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
        (x - b) * (y - a) * (b - a) * (1 - a * x) * (1 - b * y) * (1 - x * y) := by
      calc
        ((x - b) / (1 - b * x) * ((y - a) / (1 - a * y))) *
            ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))
          = ((x - b) / (1 - b * x) * (1 - b * x)) * ((y - a) / (1 - a * y) * (1 - a * y)) *
              ((b - a) * (1 - a * x) * (1 - b * y) * (1 - x * y)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ h1bx, div_mul_cancel₀ _ h1ay]; ring
    have hb : ((x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) *
        ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
        (x - a) * (y - b) * (b - a) * (1 - b * x) * (1 - a * y) * (1 - x * y) := by
      calc
        ((x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) *
            ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))
          = ((x - a) / (1 - a * x) * (1 - a * x)) * ((y - b) / (1 - b * y) * (1 - b * y)) *
              ((b - a) * (1 - b * x) * (1 - a * y) * (1 - x * y)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ h1ax, div_mul_cancel₀ _ h1by]; ring
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    have hnum :
        ((x - b) / (1 - b * x) * ((y - a) / (1 - a * y)) -
          (x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) * (1 - a * b) *
          ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
        ((x - b) * (y - a) * (1 - a * x) * (1 - b * y) -
          (x - a) * (y - b) * (1 - b * x) * (1 - a * y)) * (1 - a * b) * (1 - x * y) * (b - a) := by
      calc
        ((x - b) / (1 - b * x) * ((y - a) / (1 - a * y)) -
            (x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) * (1 - a * b) *
            ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))
          = (1 - a * b) *
              (((x - b) / (1 - b * x) * ((y - a) / (1 - a * y))) *
                  ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) -
               ((x - a) / (1 - a * x) * ((y - b) / (1 - b * y))) *
                  ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))) := by ring
        _ = _ := by rw [ha, hb]; ring
    rw [hnum, mul_div_cancel_right₀ _ hab]
  have hrhs : (((x - a) / (1 - a * x) * ((x - b) / (1 - b * x))) *
        ((y - a) / (1 - a * y) * ((y - b) / (1 - b * y))) * ((y - x) / (1 - x * y))) *
      ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y)) =
      (x - a) * (x - b) * (y - a) * (y - b) * (y - x) * (b - a) := by
    calc
      (((x - a) / (1 - a * x) * ((x - b) / (1 - b * x))) *
            ((y - a) / (1 - a * y) * ((y - b) / (1 - b * y))) * ((y - x) / (1 - x * y))) *
          ((b - a) * (1 - a * x) * (1 - b * x) * (1 - a * y) * (1 - b * y) * (1 - x * y))
        = ((x - a) / (1 - a * x) * (1 - a * x)) * ((x - b) / (1 - b * x) * (1 - b * x)) *
          ((y - a) / (1 - a * y) * (1 - a * y)) * ((y - b) / (1 - b * y) * (1 - b * y)) *
          ((y - x) / (1 - x * y) * (1 - x * y)) * (b - a) := by ring
      _ = _ := by
          rw [div_mul_cancel₀ _ h1ax, div_mul_cancel₀ _ h1bx, div_mul_cancel₀ _ h1ay,
            div_mul_cancel₀ _ h1by, div_mul_cancel₀ _ h1xy]
  rw [add_mul, ht1, ht2, hrhs, h1]

private lemma det_kMat_even :
    ∀ (m : ℕ) (y : Fin (2 * m) → ℂ),
      Function.Injective y →
      (∀ i j, i ≠ j → 1 - y i * y j ≠ 0) →
      (kMat y).det = (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, kEntry (y i) (y j)) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro y _ _
    simp [Matrix.det_fin_zero]
  | succ m ih =>
    intro y hy hprod
    let e : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr j => ⟨j.val + 2, by omega⟩
        invFun := fun k => if hk : k.val < 2 then Sum.inl ⟨k.val, hk⟩
          else Sum.inr ⟨k.val - 2, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.isLt]
          | inr j => simp [show ¬ (j.val + 2 < 2) by omega]
        right_inv := fun k => by
          by_cases hk : k.val < 2
          · simp [hk]
          · simp [hk]; ext; dsimp; omega }
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    let y' : Fin (2 * m) → ℂ := fun j => y ⟨j.val + 2, by omega⟩
    have hy' : Function.Injective y' := fun j1 j2 h => by
      have h' := hy h
      exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
    have hprod' : ∀ j1 j2, j1 ≠ j2 → 1 - y' j1 * y' j2 ≠ 0 := fun j1 j2 h =>
      hprod ⟨j1.val + 2, by omega⟩ ⟨j2.val + 2, by omega⟩ (fun heq => h (Fin.ext (by
        have := congrArg Fin.val heq; dsimp at this; omega)))
    let s01 : ℂ := kEntry (y i0) (y i1)
    have h01_ne : i0 ≠ i1 := by intro h; have h' := congrArg Fin.val h; simp [i0, i1] at h'
    have hs01_ne : s01 ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.mpr fun h => h01_ne (hy h.symm)) (hprod i0 i1 h01_ne)
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, s01; -s01, 0]
    let Ainv : Matrix (Fin 2) (Fin 2) ℂ := !![0, -s01⁻¹; s01⁻¹, 0]
    have hAAinv : A * Ainv = 1 := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A, Ainv, hs01_ne]
    have hAinvA : Ainv * A = 1 := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [A, Ainv, hs01_ne]
    let : Invertible A := ⟨Ainv, hAinvA, hAAinv⟩
    let B : Matrix (Fin 2) (Fin (2 * m)) ℂ :=
      Matrix.of fun r j => kEntry (y (e (Sum.inl r))) (y' j)
    let Csub : Matrix (Fin (2 * m)) (Fin 2) ℂ :=
      Matrix.of fun i c => - kEntry (y (e (Sum.inl c))) (y' i)
    have hsub : (kMat y).submatrix e e = Matrix.fromBlocks A B Csub (kMat y') := by
      ext r c
      cases r with
      | inl r =>
        cases c with
        | inl c =>
          fin_cases r <;> fin_cases c
          · simp [kMat, A, e]
          · simp [kMat, A, e, s01, i0, i1]
          · change kMat y i1 i0 = -s01
            simp only [kMat, Matrix.of_apply, if_neg h01_ne.symm, s01, kEntry]
            rw [show 1 - y i1 * y i0 = 1 - y i0 * y i1 by ring, ← neg_div]
            congr 1; ring
          · simp [kMat, A, e]
        | inr c =>
          simp only [Matrix.submatrix_apply, kMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
            B, y']
          have hne : e (Sum.inl r) ≠ e (Sum.inr c) := fun h => by
            have := congrArg Fin.val h; simp [e] at this; omega
          rw [if_neg hne]; rfl
      | inr r =>
        cases c with
        | inl c =>
          simp only [Matrix.submatrix_apply, kMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
            Csub]
          have hne : e (Sum.inr r) ≠ e (Sum.inl c) := fun h => by
            have := congrArg Fin.val h; simp [e] at this; omega
          rw [if_neg hne]
          have hyr : y' r = y (e (Sum.inr r)) := rfl
          rw [hyr]
          simp only [kEntry]
          have h1 := hprod (e (Sum.inl c)) (e (Sum.inr r)) hne.symm
          have h2 : 1 - y (e (Sum.inr r)) * y (e (Sum.inl c)) =
              1 - y (e (Sum.inl c)) * y (e (Sum.inr r)) := by ring
          rw [h2]; field_simp [h1]; ring
        | inr c =>
          simp only [Matrix.submatrix_apply, kMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
            y']
          by_cases hrc : r = c
          · subst hrc; simp
          · have hne : e (Sum.inr r) ≠ e (Sum.inr c) := fun h => hrc (by
              have := congrArg Fin.val h; simp [e] at this; exact Fin.ext (by omega))
            rw [if_neg hne, if_neg hrc]; rfl
    have hdet_eq : (kMat y).det = A.det * (kMat y' - Csub * ⅟A * B).det := by
      rw [← Matrix.det_submatrix_equiv_self e (kMat y), hsub, Matrix.det_fromBlocks₁₁]
    have hAdet : A.det = s01 ^ 2 := by
      simp [A, Matrix.det_fin_two, sq]
    let d : Fin (2 * m) → ℂ := fun j => kEntry (y i0) (y' j) * kEntry (y i1) (y' j)
    have hschur : kMat y' - Csub * ⅟A * B =
        Matrix.diagonal d * kMat y' * Matrix.diagonal d := by
      ext i j
      have hmul : (Csub * ⅟A * B) i j =
          (- kEntry (y i1) (y' i) * kEntry (y i0) (y' j) +
            kEntry (y i0) (y' i) * kEntry (y i1) (y' j)) / s01 := by
        have hinvA : ⅟A = Ainv := rfl
        rw [hinvA]
        have he0 : e (Sum.inl 0) = i0 := rfl
        have he1 : e (Sum.inl 1) = i1 := rfl
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Csub, B, Matrix.of_apply, he0, he1]
        have h00 : Ainv 0 0 = 0 := rfl
        have h01 : Ainv 0 1 = -s01⁻¹ := rfl
        have h10 : Ainv 1 0 = s01⁻¹ := rfl
        have h11 : Ainv 1 1 = 0 := rfl
        rw [h00, h01, h10, h11]
        ring
      simp only [Matrix.sub_apply, hmul, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij
        simp only [kMat, Matrix.of_apply, ↓reduceIte]
        ring
      · simp only [kMat, Matrix.of_apply, if_neg hij, d]
        have hi0 : i0 ≠ ⟨i.val + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [i0] at this
        have hi1 : i1 ≠ ⟨i.val + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [i1] at this
        have hj0 : i0 ≠ ⟨j.val + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [i0] at this
        have hj1 : i1 ≠ ⟨j.val + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [i1] at this
        have hid := kEntry_schur_identity (y i0) (y i1) (y' i) (y' j)
          (sub_ne_zero.mpr fun h => h01_ne (hy h.symm))
          (hprod i0 i1 h01_ne)
          (hprod i0 _ hi0) (hprod i1 _ hi1)
          (hprod i0 _ hj0) (hprod i1 _ hj1)
          (hprod' i j hij)
        have hlhs : kEntry (y' i) (y' j) -
            (-kEntry (y i1) (y' i) * kEntry (y i0) (y' j) +
              kEntry (y i0) (y' i) * kEntry (y i1) (y' j)) / s01 =
            kEntry (y' i) (y' j) +
              (kEntry (y i1) (y' i) * kEntry (y i0) (y' j) -
                kEntry (y i0) (y' i) * kEntry (y i1) (y' j)) / kEntry (y i0) (y i1) := by
          simp only [s01]; ring
        rw [hlhs, hid]
        ring
    rw [hdet_eq, hAdet, hschur, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      ih y' hy' hprod']
    have hprod_split :
        (∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, kEntry (y i) (y j)) =
          s01 * (∏ j : Fin (2 * m), d j) *
            (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, kEntry (y' i) (y' j)) := by
      have hprod_step :
          (∏ i : Fin (2 * (m + 1)), ∏ j ∈ Finset.Ioi i, kEntry (y i) (y j)) =
            (∏ j ∈ Finset.Ioi (0 : Fin (2 * (m + 1))), kEntry (y 0) (y j)) *
            ((∏ j ∈ Finset.Ioi (Fin.succ (0 : Fin (2 * m + 1))),
              kEntry (y (Fin.succ 0)) (y j)) *
             ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi (Fin.succ (Fin.succ i)),
              kEntry (y (Fin.succ (Fin.succ i))) (y j)) := by
        change (∏ i : Fin (2 * m + 1 + 1), _) = _
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        rfl
      rw [hprod_step]
      have h0 : (∏ j ∈ Finset.Ioi (0 : Fin (2 * (m + 1))), kEntry (y 0) (y j)) =
          s01 * ∏ j : Fin (2 * m), kEntry (y i0) (y' j) := by
        have hIoi0 : Finset.Ioi (0 : Fin (2 * (m + 1))) =
            insert i1 (Finset.univ.image fun j : Fin (2 * m) => ⟨j.val + 2, by omega⟩) := by
          ext k
          simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and, i1, Fin.ext_iff, Fin.lt_def, Fin.val_zero]
          constructor
          · intro hk
            by_cases hk1 : k.val = 1
            · exact Or.inl hk1
            · exact Or.inr ⟨⟨k.val - 2, by omega⟩, by dsimp; omega⟩
          · rintro (h | ⟨j, hj⟩) <;> (dsimp at *; omega)
        rw [hIoi0, Finset.prod_insert (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, i1, Fin.ext_iff]
          rintro ⟨j, hj⟩; omega)]
        rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
        rfl
      have h1 : (∏ j ∈ Finset.Ioi (Fin.succ (0 : Fin (2 * m + 1))),
          kEntry (y (Fin.succ 0)) (y j)) = ∏ j : Fin (2 * m), kEntry (y i1) (y' j) := by
        have hIoi1 : Finset.Ioi (Fin.succ (0 : Fin (2 * m + 1))) =
            Finset.univ.image (fun j : Fin (2 * m) => (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1)))) := by
          ext k
          simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and,
            Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_zero]
          constructor
          · intro hk; exact ⟨⟨k.val - 2, by omega⟩, by dsimp; omega⟩
          · rintro ⟨j, hj⟩; omega
        rw [hIoi1, Finset.prod_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega))]
        rfl
      have htail :
          (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi (Fin.succ (Fin.succ i)),
            kEntry (y (Fin.succ (Fin.succ i))) (y j)) =
          ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, kEntry (y' i) (y' j) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hIoi : Finset.Ioi (Fin.succ (Fin.succ i)) =
            (Finset.Ioi i).image (fun j : Fin (2 * m) => Fin.succ (Fin.succ j)) := by
          ext k
          simp only [Finset.mem_Ioi, Finset.mem_image, Fin.lt_def, Fin.ext_iff, Fin.val_succ]
          constructor
          · intro hk; exact ⟨⟨k.val - 2, by omega⟩, by dsimp; omega, by dsimp; omega⟩
          · rintro ⟨j, hj, hk⟩; omega
        rw [hIoi, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ (Fin.succ_injective _ h))]
        rfl
      rw [h0, h1, htail]
      simp only [d, Finset.prod_mul_distrib]
      ring
    rw [hprod_split]
    ring

end SchurDet

section MainProof

variable (n : ℕ) (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3)

private abbrev p (n : ℕ) : ℕ := 2 * n + 1

private abbrev q (n : ℕ) : ℕ := (n + 1) / 2

private lemma n_odd (hp4 : (2 * n + 1) % 4 = 3) : n % 2 = 1 := by omega

private lemma two_mul_q (hp4 : (2 * n + 1) % 4 = 3) : 2 * q n = n + 1 := by
  have := n_odd n hp4; dsimp [q]; omega

private lemma four_mul_q (hp4 : (2 * n + 1) % 4 = 3) : 4 * q n = p n + 1 := by
  have := two_mul_q n hp4; dsimp [p]; omega

private lemma p_ge_seven (hn : 1 < n) (hp4 : (2 * n + 1) % 4 = 3) : 7 ≤ p n := by
  have := n_odd n hp4; dsimp [p]; omega

private lemma n_ge_three (hn : 1 < n) (hp4 : (2 * n + 1) % 4 = 3) : 3 ≤ n := by
  have := n_odd n hp4; omega

private lemma q_ge_two (hn : 1 < n) (hp4 : (2 * n + 1) % 4 = 3) : 2 ≤ q n := by
  have := n_ge_three n hn hp4; have := two_mul_q n hp4; omega

private def χ (n : ℕ) (k : ℤ) : ℂ := (jacobiSym k (p n) : ℂ)

private noncomputable def ζ (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))

private noncomputable def ζz (n : ℕ) (u : ZMod (p n)) : ℂ := ζ n ^ u.val

private lemma χ_mul (a b : ℤ) : χ n (a * b) = χ n a * χ n b := by
  simp only [χ, jacobiSym.mul_left, Int.cast_mul]

private lemma χ_mod (a : ℤ) : χ n (a % (p n : ℤ)) = χ n a := by
  rw [χ, χ, ← jacobiSym.mod_left]

private lemma χ_neg_one (hp4 : (2 * n + 1) % 4 = 3) : χ n (-1) = -1 := by
  have hodd : Odd (p n) := ⟨n, rfl⟩
  simp only [χ, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hp4]
  norm_num

private lemma χ_neg (hp4 : (2 * n + 1) % 4 = 3) (a : ℤ) : χ n (-a) = - χ n a := by
  rw [show -a = -1 * a by ring, χ_mul, χ_neg_one n hp4]; ring

private lemma χ_eq_zero_iff (hp : (p n).Prime) (a : ℤ) :
    χ n a = 0 ↔ ((p n : ℤ) ∣ a) := by
  simp only [χ, Int.cast_eq_zero, jacobiSym.eq_zero_iff]
  have hp0 : p n ≠ 0 := hp.ne_zero
  constructor
  · rintro ⟨_, hgcd⟩
    by_contra hndvd
    have hcop : IsCoprime (p n : ℤ) a :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
    have h1 : a.gcd (p n : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
    exact hgcd h1
  · intro hdvd
    refine ⟨hp0, ?_⟩
    intro hgcd
    have h1 : p n ∣ a.gcd (p n : ℤ) := Int.dvd_gcd hdvd (dvd_refl _)
    rw [hgcd] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    have := hp.two_le
    omega

private lemma χ_sq_eq_one (hp : (p n).Prime) (a : ℤ) (ha : ¬ ((p n : ℤ) ∣ a)) :
    χ n a ^ 2 = 1 := by
  have hcop : IsCoprime (p n : ℤ) a :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha
  have hgcd : a.gcd (p n : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
  have hsq : jacobiSym a (p n) ^ 2 = 1 := jacobiSym.sq_one hgcd
  simp only [χ, ← Int.cast_pow, hsq, Int.cast_one]

private lemma jacobiSym_eq_one_or_neg_one (hp : (p n).Prime) (a : ℤ) (ha : ¬ ((p n : ℤ) ∣ a)) :
    jacobiSym a (p n) = 1 ∨ jacobiSym a (p n) = -1 := by
  have hcop : IsCoprime (p n : ℤ) a :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha
  have hgcd : a.gcd (p n : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
  have hsq : jacobiSym a (p n) ^ 2 = 1 := jacobiSym.sq_one hgcd
  exact sq_eq_one_iff.mp hsq

private lemma ζ_prim (hp : (p n).Prime) : IsPrimitiveRoot (ζ n) (p n) :=
  Complex.isPrimitiveRoot_exp (p n) hp.ne_zero

private lemma ζ_ne_zero : ζ n ≠ 0 := Complex.exp_ne_zero _

private lemma ζ_pow_p (hp : (p n).Prime) : ζ n ^ p n = 1 := (ζ_prim n hp).pow_eq_one

private lemma ζ_zpow_eq_one_iff (hp : (p n).Prime) (k : ℤ) :
    ζ n ^ k = 1 ↔ ((p n : ℤ) ∣ k) :=
  (ζ_prim n hp).zpow_eq_one_iff_dvd k

private lemma ζ_zpow_eq_of_dvd (hp : (p n).Prime) {a b : ℤ} (h : (p n : ℤ) ∣ a - b) :
    ζ n ^ a = ζ n ^ b := by
  have h1 : ζ n ^ (a - b) = 1 := (ζ_zpow_eq_one_iff n hp (a - b)).mpr h
  rw [zpow_sub₀ (ζ_ne_zero n)] at h1
  exact div_eq_one_iff_eq (zpow_ne_zero b (ζ_ne_zero n)) |>.mp h1

private lemma ζ_norm : ‖ζ n‖ = 1 := by
  have heq : (2 * Real.pi * Complex.I / (p n : ℂ)) = ((2 * Real.pi / (p n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ζ, heq, Complex.norm_exp_ofReal_mul_I]

private lemma ζ_conj : starRingEnd ℂ (ζ n) = (ζ n)⁻¹ := by
  have h1 : ζ n * starRingEnd ℂ (ζ n) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ζ_norm]
    norm_num
  exact eq_inv_of_mul_eq_one_right h1

private lemma ζ_zpow_conj (k : ℤ) : starRingEnd ℂ (ζ n ^ k) = ζ n ^ (-k) := by
  rw [map_zpow₀, ζ_conj, inv_zpow, zpow_neg]

private lemma ζz_eq_zpow (hp : (p n).Prime) (k : ℤ) :
    ζz n (k : ZMod (p n)) = ζ n ^ k := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  simp only [ζz, ← zpow_natCast]
  refine ζ_zpow_eq_of_dvd n hp ?_
  have hmod : (((k : ZMod (p n)).val : ℕ) : ZMod (p n)) = (k : ZMod (p n)) :=
    ZMod.natCast_zmod_val _
  have hsub : ((((k : ZMod (p n)).val : ℤ) - k : ℤ) : ZMod (p n)) = 0 := by
    push_cast; rw [hmod, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub

private lemma ζz_zero : ζz n 0 = 1 := by simp [ζz]

private lemma ζz_add (hp : (p n).Prime) (u v : ZMod (p n)) :
    ζz n (u + v) = ζz n u * ζz n v := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  have huv : (((u.val : ℤ) + (v.val : ℤ) : ℤ) : ZMod (p n)) = u + v := by simp
  rw [← huv, ζz_eq_zpow n hp, zpow_add₀ (ζ_ne_zero n), zpow_natCast, zpow_natCast]
  rfl

private lemma ζz_neg (hp : (p n).Prime) (u : ZMod (p n)) :
    ζz n (-u) = (ζz n u)⁻¹ := by
  have h := ζz_add n hp u (-u)
  rw [add_neg_cancel, ζz_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma ζz_conj (hp : (p n).Prime) (u : ZMod (p n)) :
    starRingEnd ℂ (ζz n u) = ζz n (-u) := by
  rw [ζz_neg n hp u, ζz, map_pow, ζ_conj, inv_pow]

private lemma ζz_norm (u : ZMod (p n)) : ‖ζz n u‖ = 1 := by
  simp [ζz, norm_pow, ζ_norm]

private lemma norm_one_sub_ζz_neg (hp : (p n).Prime) (u : ZMod (p n)) :
    ‖1 - ζz n (-u)‖ = ‖1 - ζz n u‖ := by
  have h : 1 - ζz n (-u) = starRingEnd ℂ (1 - ζz n u) := by
    rw [map_sub, map_one, ζz_conj n hp u]
  rw [h, Complex.norm_conj]

private lemma norm_one_add_ζz_neg (hp : (p n).Prime) (u : ZMod (p n)) :
    ‖1 + ζz n (-u)‖ = ‖1 + ζz n u‖ := by
  have h : 1 + ζz n (-u) = starRingEnd ℂ (1 + ζz n u) := by
    rw [map_add, map_one, ζz_conj n hp u]
  rw [h, Complex.norm_conj]

private lemma ζz_eq_one_iff (hp : (p n).Prime) (u : ZMod (p n)) :
    ζz n u = 1 ↔ u = 0 := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  have hu : ((u.val : ℤ) : ZMod (p n)) = u := by simp
  rw [← hu, ζz_eq_zpow n hp, ζ_zpow_eq_one_iff n hp,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, hu]

private lemma X_pow_p_sub_one_eq_prod (hp : (p n).Prime) :
    (Polynomial.X : ℂ[X]) ^ p n - 1 =
      ∏ t : Fin (p n), (Polynomial.X - Polynomial.C (ζ n ^ t.val)) := by
  let P : ℂ[X] := Polynomial.X ^ p n - 1
  let Q : ℂ[X] := ∏ t : Fin (p n), (Polynomial.X - Polynomial.C (ζ n ^ t.val))
  have hPdeg : P.natDegree = p n := by
    have hpos : 0 < p n := hp.pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p n)
    · simp [hpos]
  have hPmonic : P.Monic := by
    have hpos : 0 < p n := hp.pos
    exact Polynomial.monic_X_pow_sub_C 1 (ne_of_gt hpos)
  have hQdeg : Q.natDegree = p n := by
    rw [Polynomial.natDegree_prod _ _ fun t _ => Polynomial.X_sub_C_ne_zero _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hQmonic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
  have hdiff_deg : (P - Q).natDegree < p n := by
    by_cases h0 : P - Q = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hp.pos
    · have hle : (P - Q).natDegree ≤ p n :=
        le_trans (Polynomial.natDegree_sub_le P Q) (max_le hPdeg.le hQdeg.le)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hPc : P.coeff (p n) = 1 := by rw [← hPdeg]; exact hPmonic.leadingCoeff
      have hQc : Q.coeff (p n) = 1 := by rw [← hQdeg]; exact hQmonic.leadingCoeff
      have hlc : (P - Q).coeff (p n) = 0 := by rw [Polynomial.coeff_sub, hPc, hQc, sub_self]
      have hne : (P - Q).coeff (p n) ≠ 0 := by
        rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hne hlc
  have hinj : Function.Injective (fun t : Fin (p n) => ζ n ^ t.val) := by
    intro t1 t2 h
    dsimp only at h
    have hdiv : (p n : ℤ) ∣ (t1.val : ℤ) - (t2.val : ℤ) := by
      rw [← ζ_zpow_eq_one_iff n hp, zpow_sub₀ (ζ_ne_zero n), zpow_natCast, zpow_natCast, h,
        div_self (pow_ne_zero _ (ζ_ne_zero n))]
    rcases hdiv with ⟨k, hk⟩
    have h1 : (t1.val : ℤ) < (p n : ℤ) := Nat.cast_lt.mpr t1.isLt
    have h2 : (t2.val : ℤ) < (p n : ℤ) := Nat.cast_lt.mpr t2.isLt
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    exact Fin.ext (by omega)
  have hzero : P - Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q)
      (Finset.univ.image fun t : Fin (p n) => ζ n ^ t.val) ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C, P, Q]
      have hp1 : (ζ n ^ t.val) ^ p n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ζ_pow_p n hp, one_pow]
      rw [hp1, sub_self, Finset.prod_eq_zero (Finset.mem_univ t) (sub_self _), sub_self]
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact hdiff_deg
  exact sub_eq_zero.mp hzero

private lemma prod_one_sub_ζ_eq_p (hp : (p n).Prime) :
    (∏ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, (1 - ζz n u)) = (p n : ℂ) := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  have hpoly := X_pow_p_sub_one_eq_prod n hp
  have hgeom : (Polynomial.X : ℂ[X]) ^ p n - 1 =
      (Polynomial.X - 1) * ∑ t ∈ Finset.range (p n), (Polynomial.X : ℂ[X]) ^ t := by
    rw [mul_comm]; exact (geom_sum_mul Polynomial.X (p n)).symm
  have hsplit : (∏ t : Fin (p n), (Polynomial.X - Polynomial.C (ζ n ^ t.val))) =
      (Polynomial.X - 1) *
        ∏ t ∈ (Finset.univ : Finset (Fin (p n))).erase ⟨0, hp.pos⟩,
          (Polynomial.X - Polynomial.C (ζ n ^ t.val)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩)]
    simp
  rw [hgeom, hsplit] at hpoly
  have hX1 : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
  have hcancel := mul_left_cancel₀ hX1 hpoly
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hcancel
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C] at heval
  rw [heval]
  refine Finset.prod_bij (fun (u : ZMod (p n)) _ => (⟨u.val, u.val_lt⟩ : Fin (p n))) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_erase] at hu ⊢
    refine ⟨fun h => hu.1 ?_, Finset.mem_univ _⟩
    have hv : u.val = 0 := congrArg Fin.val h
    exact (ZMod.val_eq_zero u).mp hv
  · intro u1 _ u2 _ h
    exact ZMod.val_injective (p n) (congrArg Fin.val h)
  · intro t ht
    refine ⟨(t.val : ZMod (p n)), ?_, ?_⟩
    · rw [Finset.mem_erase] at ht ⊢
      refine ⟨fun h => ht.1 (Fin.ext ?_), Finset.mem_univ _⟩
      have hv : ((t.val : ZMod (p n)).val) = 0 := by rw [h]; rfl
      rw [ZMod.val_natCast_of_lt t.isLt] at hv
      exact hv
    · exact Fin.ext (ZMod.val_natCast_of_lt t.isLt)
  · intro u _; rfl

private lemma prod_norm_one_sub_ζz_eq_p (hp : (p n).Prime) :
    (∏ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, ‖1 - ζz n u‖) = (p n : ℝ) := by
  have h := congrArg (fun z : ℂ => ‖z‖) (prod_one_sub_ζ_eq_p n hp)
  rw [norm_prod, Complex.norm_natCast] at h
  exact h

private noncomputable def τ (n : ℕ) (a : ℤ) : ℂ :=
  ∑ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, χ n (u.val : ℤ) * ζz n ((a : ZMod (p n)) * u)

private lemma χ_zmod_eq (hp : (p n).Prime) (k : ℤ) :
    χ n ((k : ZMod (p n)).val : ℤ) = χ n k := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  have h1 : (p n : ℤ) ∣ (((k : ZMod (p n)).val : ℤ) - k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  rcases h1 with ⟨m, hm⟩
  have heq : ((k : ZMod (p n)).val : ℤ) = k + (p n : ℤ) * m := by linarith
  rw [heq, ← χ_mod, Int.add_mul_emod_self_left, χ_mod]

private lemma sum_χ_eq_zero (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (∑ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, χ n (u.val : ℤ)) = 0 := by
  have hneg :
      (∑ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, χ n (u.val : ℤ)) =
        ∑ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, χ n ((-u).val : ℤ) := by
    refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      exact neg_ne_zero.mpr hu
    · intro u1 _ u2 _ h; exact neg_inj.mp h
    · intro u hu; refine ⟨-u, ?_, neg_neg u⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      exact neg_ne_zero.mpr hu
    · intro u _; simp
  have hterm : ∀ u : ZMod (p n), χ n ((-u).val : ℤ) = - χ n (u.val : ℤ) := by
    intro u
    have hu : ((-(u.val : ℤ) : ℤ) : ZMod (p n)) = -u := by simp
    rw [← hu, χ_zmod_eq n hp, χ_neg n hp4]
  simp_rw [hterm, Finset.sum_neg_distrib] at hneg
  have h2 : (2 : ℂ) * ∑ u ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, χ n (u.val : ℤ) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma τ_eq_χ_mul_τ_one (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) (a : ℤ) :
    τ n a = χ n a * τ n 1 := by
  have : Fact (p n).Prime := ⟨hp⟩
  by_cases ha : (p n : ℤ) ∣ a
  · have hχ0 : χ n a = 0 := (χ_eq_zero_iff n hp a).mpr ha
    have ha0 : (a : ZMod (p n)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a (p n)).mpr ha
    rw [hχ0, zero_mul, τ]
    simp only [ha0, zero_mul, ζz_zero, mul_one]
    exact sum_χ_eq_zero n hp hp4
  · have ha_ne : (a : ZMod (p n)) ≠ 0 := fun h =>
      ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a (p n)).mp h)
    have hχsq : χ n a ^ 2 = 1 := χ_sq_eq_one n hp a ha
    have hmul_eq : χ n a * τ n a = τ n 1 := by
      simp only [τ, Finset.mul_sum, Int.cast_one, one_mul]
      refine Finset.sum_bij (fun u _ => (a : ZMod (p n)) * u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact mul_ne_zero ha_ne hu
      · intro u1 _ u2 _ h; exact mul_left_cancel₀ ha_ne h
      · intro v hv
        refine ⟨(a : ZMod (p n))⁻¹ * v, ?_, mul_inv_cancel_left₀ ha_ne v⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
        exact mul_ne_zero (inv_ne_zero ha_ne) hv
      · intro u _
        have hcast : ((a * (u.val : ℤ) : ℤ) : ZMod (p n)) = (a : ZMod (p n)) * u := by simp
        rw [← mul_assoc, ← χ_mul, ← χ_zmod_eq n hp (a * (u.val : ℤ)), hcast]
    calc
      τ n a = (χ n a ^ 2) * τ n a := by rw [hχsq, one_mul]
      _ = χ n a * (χ n a * τ n a) := by ring
      _ = χ n a * τ n 1 := by rw [hmul_eq]

private lemma sum_ζz_eq_zero (hp : (p n).Prime) (u : ZMod (p n)) (hu : u ≠ 0) :
    (∑ v : ZMod (p n), ζz n (u * v)) = 0 := by
  have : Fact (p n).Prime := ⟨hp⟩
  have h1 : (∑ v : ZMod (p n), ζz n (u * v)) = ∑ v : ZMod (p n), ζz n v := by
    refine Fintype.sum_bijective (fun v => u * v) ?_ _ _ (fun _ => rfl)
    exact ⟨fun a b h => mul_left_cancel₀ hu h, fun b => ⟨u⁻¹ * b, mul_inv_cancel_left₀ hu b⟩⟩
  rw [h1]
  have hshift : ζz n 1 * (∑ v : ZMod (p n), ζz n v) = ∑ v : ZMod (p n), ζz n v := by
    rw [Finset.mul_sum]
    have hterm : ∀ v : ZMod (p n), ζz n 1 * ζz n v = ζz n (1 + v) := fun v =>
      (ζz_add n hp 1 v).symm
    simp_rw [hterm]
    exact Fintype.sum_bijective (fun v : ZMod (p n) => 1 + v)
      ⟨fun a b h => add_left_cancel h, fun b => ⟨b - 1, add_sub_cancel 1 b⟩⟩ _ _ (fun _ => rfl)
  have h1ne : ζz n 1 ≠ 1 := by
    rw [ne_eq, ζz_eq_one_iff n hp]; exact one_ne_zero
  have hfact : (ζz n 1 - 1) * ∑ v : ZMod (p n), ζz n v = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr h1ne)

private lemma τ_one_sq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (τ n 1) ^ 2 = - (p n : ℂ) := by
  have : Fact (p n).Prime := ⟨hp⟩
  let S := (Finset.univ : Finset (ZMod (p n))).erase 0
  have hsq : (τ n 1) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, χ n ((u * v).val : ℤ) * ζz n (u + v) := by
    rw [sq, τ, Finset.sum_mul]
    simp only [Int.cast_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hcast : (((u.val : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p n)) = u * v := by simp
    rw [ζz_add n hp, ← hcast, χ_zmod_eq n hp, χ_mul]
    ring
  have hbij :
      (∑ u ∈ S, ∑ v ∈ S, χ n ((u * v).val : ℤ) * ζz n (u + v)) =
        ∑ w ∈ S, χ n (w.val : ℤ) * ∑ v ∈ S, ζz n ((w + 1) * v) := by
    rw [Finset.sum_comm]
    have hinner : ∀ v ∈ S,
        (∑ u ∈ S, χ n ((u * v).val : ℤ) * ζz n (u + v)) =
          ∑ w ∈ S, χ n (w.val : ℤ) * ζz n ((w + 1) * v) := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      refine Finset.sum_bij (fun u _ => u * v⁻¹) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact mul_ne_zero hu (inv_ne_zero hv0)
      · intro u1 _ u2 _ h; exact mul_right_cancel₀ (inv_ne_zero hv0) h
      · intro w hw
        refine ⟨w * v, ?_, mul_inv_cancel_right₀ hv0 w⟩
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
        exact mul_ne_zero hw hv0
      · intro u _
        have h1 : (u * v⁻¹ + 1) * v = u + v := by
          rw [add_mul, inv_mul_cancel_right₀ hv0, one_mul]
        have h2 : χ n ((u * v).val : ℤ) = χ n ((u * v⁻¹).val : ℤ) := by
          have hsqv : χ n (v.val : ℤ) ^ 2 = 1 := by
            refine χ_sq_eq_one n hp (v.val : ℤ) fun hd => hv0 ?_
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (v.val : ℤ) (p n)).mpr hd
            simpa using this
          have hcast1 : (((u * v⁻¹).val : ℤ) * (v.val : ℤ) : ℤ) ≡
              (u.val : ℤ) [ZMOD (p n : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [inv_mul_cancel_right₀ hv0]
          have hmul1 : χ n ((u * v⁻¹).val : ℤ) * χ n (v.val : ℤ) = χ n (u.val : ℤ) := by
            rw [← χ_mul, ← χ_zmod_eq n hp (((u * v⁻¹).val : ℤ) * (v.val : ℤ))]
            have : ((((u * v⁻¹).val : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p n)) = u := by
              simp [inv_mul_cancel_right₀ hv0]
            rw [this]
          have hmul2 : χ n ((u * v).val : ℤ) = χ n (u.val : ℤ) * χ n (v.val : ℤ) := by
            have : (((u.val : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p n)) = u * v := by simp
            rw [← this, χ_zmod_eq n hp, χ_mul]
          rw [hmul2, ← hmul1]
          calc
            χ n ((u * v⁻¹).val : ℤ) * χ n (v.val : ℤ) * χ n (v.val : ℤ)
              = χ n ((u * v⁻¹).val : ℤ) * (χ n (v.val : ℤ) ^ 2) := by ring
            _ = χ n ((u * v⁻¹).val : ℤ) := by rw [hsqv, mul_one]
        rw [h1, h2]
    calc
      ∑ v ∈ S, ∑ u ∈ S, χ n ((u * v).val : ℤ) * ζz n (u + v)
        = ∑ v ∈ S, ∑ w ∈ S, χ n (w.val : ℤ) * ζz n ((w + 1) * v) :=
          Finset.sum_congr rfl hinner
      _ = ∑ w ∈ S, ∑ v ∈ S, χ n (w.val : ℤ) * ζz n ((w + 1) * v) := Finset.sum_comm
      _ = ∑ w ∈ S, χ n (w.val : ℤ) * ∑ v ∈ S, ζz n ((w + 1) * v) := by
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
  rw [hsq, hbij]
  have hinner_val : ∀ w ∈ S,
      (∑ v ∈ S, ζz n ((w + 1) * v)) = if w = -1 then ((p n : ℂ) - 1) else -1 := by
    intro w _
    by_cases hw : w = -1
    · rw [if_pos hw, hw, neg_add_cancel]
      simp only [zero_mul, ζz_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : S.card = p n - 1 := by
        simp [S, Finset.card_erase_of_mem, ZMod.card]
      rw [hcard, Nat.cast_sub hp.pos, Nat.cast_one]
    · rw [if_neg hw]
      have hw1 : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
      have hsum := sum_ζz_eq_zero n hp (w + 1) hw1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (p n)))] at hsum
      simp only [mul_zero, ζz_zero] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
  calc
    ∑ w ∈ S, χ n (w.val : ℤ) * ∑ v ∈ S, ζz n ((w + 1) * v)
      = ∑ w ∈ S, χ n (w.val : ℤ) * (if w = -1 then ((p n : ℂ) - 1) else -1) :=
        Finset.sum_congr rfl fun w hw => by rw [hinner_val w hw]
    _ = ∑ w ∈ S, ((if w = -1 then χ n (w.val : ℤ) * (p n : ℂ) else 0) - χ n (w.val : ℤ)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
    _ = (∑ w ∈ S, if w = -1 then χ n (w.val : ℤ) * (p n : ℂ) else 0) -
        ∑ w ∈ S, χ n (w.val : ℤ) := Finset.sum_sub_distrib _ _
    _ = χ n ((-1 : ZMod (p n)).val : ℤ) * (p n : ℂ) - 0 := by
        rw [sum_χ_eq_zero n hp hp4, Finset.sum_ite_eq' S (-1)]
        have hmem : (-1 : ZMod (p n)) ∈ S := by
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
          exact neg_ne_zero.mpr one_ne_zero
        rw [if_pos hmem]
    _ = - (p n : ℂ) := by
        have hcast : ((-1 : ℤ) : ZMod (p n)) = (-1 : ZMod (p n)) := by simp
        rw [← hcast, χ_zmod_eq n hp (-1), χ_neg_one n hp4]
        ring

private lemma τ_two_sq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (τ n 2) ^ 2 = - (p n : ℂ) := by
  rw [τ_eq_χ_mul_τ_one n hp hp4 2, mul_pow, τ_one_sq n hp hp4]
  have hndvd : ¬ ((p n : ℤ) ∣ 2) := by
    intro h
    have hle := Int.le_of_dvd (by norm_num) h
    have := hp.two_le
    omega
  rw [χ_sq_eq_one n hp 2 hndvd, one_mul]

private lemma τ_two_ne_zero (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) : τ n 2 ≠ 0 := by
  intro h
  have hsq := τ_two_sq n hp hp4
  rw [h, zero_pow two_ne_zero] at hsq
  have hp0 : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact hp0 (by linear_combination hsq)

-- Nodes and matrices of order n + 1

private noncomputable def xNode (n : ℕ) (i : Fin (n + 1)) : ℂ := ζ n ^ (2 * i.val)

private noncomputable def aNode (n : ℕ) (i : Fin (n + 1)) : ℂ :=
  if i.val = 0 then 1 else χ n (i.val : ℤ) * ζ n ^ i.val

private noncomputable def aNode' (n : ℕ) (k : Fin n) : ℂ := aNode n k.succ

private noncomputable def Δ (n : ℕ) : ℂ := ∏ i : Fin (n + 1), aNode n i

private noncomputable def lam (n : ℕ) : ℂ := - τ n 2 * ζ n ^ (- (q n : ℤ))

private noncomputable def Cmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => χ n ((j.val : ℤ) - (i.val : ℤ))

private noncomputable def Vmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.vandermonde (xNode n)

private noncomputable def gPoly (n : ℕ) : ℂ[X] :=
  ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (xNode n k))

private noncomputable def gInvPoly (n : ℕ) : ℂ[X] :=
  ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C ((xNode n k)⁻¹))

private noncomputable def gp (n : ℕ) (i : Fin (n + 1)) : ℂ :=
  ∏ k ∈ Finset.univ.erase i, (xNode n i - xNode n k)

private noncomputable def Dmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun i => (gp n i)⁻¹

private noncomputable def Gmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (aNode n)

private noncomputable def GinvMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun i => (aNode n i)⁻¹

private noncomputable def fVal (n : ℕ) (i : Fin (n + 1)) : ℂ :=
  (aNode n i)⁻¹ * (1 - xNode n i)

private noncomputable def Umat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => if i = j then 0 else (fVal n i - fVal n j) / (1 - xNode n i * xNode n j)

private noncomputable def Kmat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  kMat (aNode n)

private noncomputable def Smat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Vmat n * Dmat n * GinvMat n

private lemma xNode_zero : xNode n 0 = 1 := by simp [xNode]

private lemma aNode_zero : aNode n 0 = 1 := by simp [aNode]

private lemma xNode_ne_zero (i : Fin (n + 1)) : xNode n i ≠ 0 :=
  pow_ne_zero _ (ζ_ne_zero n)

private lemma aNode_sq (hp : (p n).Prime) (i : Fin (n + 1)) : aNode n i ^ 2 = xNode n i := by
  by_cases hi : i.val = 0
  · simp [aNode, xNode, hi]
  · simp only [aNode, if_neg hi, xNode, mul_pow]
    have hndvd : ¬ ((p n : ℤ) ∣ (i.val : ℤ)) := by
      intro hd
      have hle := Int.le_of_dvd (by omega) hd
      dsimp [p] at hle; omega
    rw [χ_sq_eq_one n hp (i.val : ℤ) hndvd, one_mul, ← pow_mul, mul_comm]

private lemma aNode_ne_zero (hp : (p n).Prime) (i : Fin (n + 1)) : aNode n i ≠ 0 := by
  intro h
  have hsq := aNode_sq n hp i
  rw [h, zero_pow two_ne_zero] at hsq
  exact xNode_ne_zero n i hsq.symm

private lemma aNode_conj (hp : (p n).Prime) (i : Fin (n + 1)) :
    starRingEnd ℂ (aNode n i) = (aNode n i)⁻¹ := by
  by_cases hi : i.val = 0
  · simp [aNode, hi]
  · simp only [aNode, if_neg hi, map_mul, map_pow, ζ_conj]
    have hχreal : starRingEnd ℂ (χ n (i.val : ℤ)) = χ n (i.val : ℤ) := by
      simp [χ]
    have hndvd : ¬ ((p n : ℤ) ∣ (i.val : ℤ)) := by
      intro hd; have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
    have hsq := χ_sq_eq_one n hp (i.val : ℤ) hndvd
    rw [hχreal]
    refine eq_inv_of_mul_eq_one_right ?_
    calc
      (χ n (i.val : ℤ) * ζ n ^ i.val) * (χ n (i.val : ℤ) * (ζ n)⁻¹ ^ i.val)
        = (χ n (i.val : ℤ) ^ 2) * (ζ n * (ζ n)⁻¹) ^ i.val := by rw [mul_pow]; ring
      _ = 1 := by rw [hsq, mul_inv_cancel₀ (ζ_ne_zero n), one_pow, one_mul]

private lemma xNode_inj (hp : (p n).Prime) : Function.Injective (xNode n) := by
  intro i j h
  have hdiv : (p n : ℤ) ∣ 2 * (i.val : ℤ) - 2 * (j.val : ℤ) := by
    rw [← ζ_zpow_eq_one_iff n hp, zpow_sub₀ (ζ_ne_zero n)]
    have h1 : ζ n ^ (2 * (i.val : ℤ)) = ζ n ^ (2 * (j.val : ℤ)) := by
      simpa [xNode, ← zpow_natCast] using h
    rw [h1, div_self (zpow_ne_zero _ (ζ_ne_zero n))]
  have hdiv' : (p n : ℤ) ∣ (i.val : ℤ) - (j.val : ℤ) := by
    have hcop : IsCoprime (p n : ℤ) 2 := by
      refine (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ?_
      intro hd; have := Int.le_of_dvd (by norm_num) hd; dsimp [p] at this
      have := hp.two_le; dsimp [p] at this; omega
    exact hcop.dvd_of_dvd_mul_left (by simpa [← mul_sub] using hdiv)
  rcases hdiv' with ⟨k, hk⟩
  have hi : (i.val : ℤ) < (n + 1 : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (n + 1 : ℤ) := by exact_mod_cast j.isLt
  have hp_eq : (p n : ℤ) = 2 * (n : ℤ) + 1 := by simp [p]
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  exact Fin.ext (by omega)

private lemma aNode_inj (hp : (p n).Prime) : Function.Injective (aNode n) := by
  intro i j h
  exact xNode_inj n hp (by rw [← aNode_sq n hp i, ← aNode_sq n hp j, h])

private lemma xNode_mul_ne_one (hp : (p n).Prime) {i j : Fin (n + 1)}
    (hij : ¬ (i.val = 0 ∧ j.val = 0)) : xNode n i * xNode n j ≠ 1 := by
  intro h
  have hdiv : (p n : ℤ) ∣ 2 * ((i.val : ℤ) + (j.val : ℤ)) := by
    rw [← ζ_zpow_eq_one_iff n hp]
    have : ζ n ^ (2 * ((i.val : ℤ) + (j.val : ℤ))) = xNode n i * xNode n j := by
      rw [xNode, xNode, ← pow_add, ← zpow_natCast]; congr 1; push_cast; ring
    rw [this, h]
  have hcop : IsCoprime (p n : ℤ) 2 := by
    refine (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ?_
    intro hd; have := Int.le_of_dvd (by norm_num) hd; dsimp [p] at this
    have := hp.two_le; dsimp [p] at this; omega
  have hdiv' := hcop.dvd_of_dvd_mul_left hdiv
  rcases hdiv' with ⟨k, hk⟩
  have hi : (i.val : ℤ) < (n + 1 : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (n + 1 : ℤ) := by exact_mod_cast j.isLt
  have hp_eq : (p n : ℤ) = 2 * (n : ℤ) + 1 := by simp [p]
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  exact hij ⟨by omega, by omega⟩

private lemma one_sub_aNode_mul_ne_zero (hp : (p n).Prime) {i j : Fin (n + 1)}
    (hij : ¬ (i.val = 0 ∧ j.val = 0)) : 1 - aNode n i * aNode n j ≠ 0 := by
  intro h
  have hm : aNode n i * aNode n j = 1 := by linear_combination -h
  have hsq : xNode n i * xNode n j = 1 := by
    rw [← aNode_sq n hp i, ← aNode_sq n hp j, ← mul_pow, hm, one_pow]
  exact xNode_mul_ne_one n hp hij hsq

private lemma one_add_aNode_mul_ne_zero (hp : (p n).Prime) {i j : Fin (n + 1)}
    (hij : ¬ (i.val = 0 ∧ j.val = 0)) : 1 + aNode n i * aNode n j ≠ 0 := by
  intro h
  have hm : aNode n i * aNode n j = -1 := by linear_combination h
  have hsq : xNode n i * xNode n j = 1 := by
    rw [← aNode_sq n hp i, ← aNode_sq n hp j, ← mul_pow, hm]; norm_num
  exact xNode_mul_ne_one n hp hij hsq

private lemma gp_ne_zero (hp : (p n).Prime) (i : Fin (n + 1)) : gp n i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (xNode_inj n hp h.symm)

private lemma prod_xNode_eq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (∏ i : Fin (n + 1), xNode n i) = ζ n ^ (- (q n : ℤ)) := by
  have hsum : (∑ i : Fin (n + 1), 2 * i.val) = n * (n + 1) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
    have h2 : 2 ∣ (n + 1) * n := Nat.even_mul_pred_self (n + 1) |>.two_dvd
    have : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' h2
    simp only [Nat.add_sub_cancel]
    linarith
  have hprod : (∏ i : Fin (n + 1), xNode n i) = ζ n ^ (n * (n + 1)) := by
    simp only [xNode]
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod, ← zpow_natCast]
  refine ζ_zpow_eq_of_dvd n hp ?_
  have h2q := two_mul_q n hp4
  refine ⟨(q n : ℤ), ?_⟩
  have hnat : n * (n + 1) + q n = p n * q n := by nlinarith
  zify at hnat ⊢
  linarith

private lemma Δ_sq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Δ n ^ 2 = ζ n ^ (- (q n : ℤ)) := by
  rw [Δ, ← Finset.prod_pow]
  have h : (∏ i : Fin (n + 1), aNode n i ^ 2) = ∏ i : Fin (n + 1), xNode n i :=
    Finset.prod_congr rfl fun i _ => aNode_sq n hp i
  rw [h, prod_xNode_eq n hp hp4]

private lemma Δ_ne_zero (hp : (p n).Prime) : Δ n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => aNode_ne_zero n hp i

private lemma Δ_pow_four (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Δ n ^ 4 = ζ n ^ (n : ℤ) := by
  have h : Δ n ^ 4 = (Δ n ^ 2) ^ 2 := by ring
  rw [h, Δ_sq n hp hp4, ← zpow_natCast, ← zpow_mul]
  refine ζ_zpow_eq_of_dvd n hp ?_
  have h2q := two_mul_q n hp4
  refine ⟨-1, ?_⟩
  have : 2 * q n + n = p n := by dsimp [p]; omega
  zify at this ⊢; linarith

private lemma lam_sq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    lam n ^ 2 = - (p n : ℂ) * ζ n ^ (n : ℤ) := by
  have h1 : lam n ^ 2 = (τ n 2) ^ 2 * (ζ n ^ (- (q n : ℤ))) ^ 2 := by simp [lam]; ring
  rw [h1, τ_two_sq n hp hp4, ← zpow_natCast, ← zpow_mul]
  congr 1
  refine ζ_zpow_eq_of_dvd n hp ?_
  have h2q := two_mul_q n hp4
  refine ⟨-1, ?_⟩
  have : 2 * q n + n = p n := by dsimp [p]; omega
  zify at this ⊢; linarith

private lemma lam_ne_zero (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) : lam n ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (τ_two_ne_zero n hp hp4)) (zpow_ne_zero _ (ζ_ne_zero n))

private lemma lam_pow_n_add_one (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    lam n ^ (n + 1) = (-1 : ℂ) ^ (n * q n) * (p n : ℂ) ^ q n * Δ n ^ (2 * (n + 1)) := by
  have h2q := two_mul_q n hp4
  have hnodd := n_odd n hp4
  rw [show n + 1 = 2 * q n by omega, pow_mul, lam_sq n hp hp4, mul_pow]
  have hneg : (- (p n : ℂ)) ^ q n = (-1 : ℂ) ^ (n * q n) * (p n : ℂ) ^ q n := by
    rw [show - (p n : ℂ) = (-1 : ℂ) * (p n : ℂ) by ring, mul_pow]
    congr 1
    rw [pow_mul, Odd.neg_one_pow (Nat.odd_iff.mpr hnodd)]
  rw [hneg]
  have hζ : (ζ n ^ (n : ℤ)) ^ q n = Δ n ^ (2 * (2 * q n)) := by
    rw [show 2 * (2 * q n) = 2 * (n + 1) by omega, pow_mul, Δ_sq n hp hp4,
      ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    refine ζ_zpow_eq_of_dvd n hp ?_
    refine ⟨(q n : ℤ), ?_⟩
    have : n * q n + q n * (n + 1) = p n * q n := by dsimp [p]; nlinarith
    zify at this ⊢; linarith
  rw [hζ]

-- Vsemirnov factorization

private lemma gPoly_mul_gInvPoly (hp : (p n).Prime) :
    gPoly n * gInvPoly n = (Polynomial.X - 1) * (Polynomial.X ^ p n - 1) := by
  rw [X_pow_p_sub_one_eq_prod n hp, gPoly, gInvPoly]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [xNode_zero, inv_one, map_one]
  rw [show ((Polynomial.X - 1) * ∏ k : Fin n, (Polynomial.X - Polynomial.C (xNode n k.succ))) *
      ((Polynomial.X - 1) * ∏ k : Fin n, (Polynomial.X - Polynomial.C ((xNode n k.succ)⁻¹))) =
      (Polynomial.X - 1) * ((Polynomial.X - 1) *
        ((∏ k : Fin n, (Polynomial.X - Polynomial.C (xNode n k.succ))) *
         (∏ k : Fin n, (Polynomial.X - Polynomial.C ((xNode n k.succ)⁻¹))))) by ring]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin (p n)))]
  simp only [pow_zero, map_one]
  congr 1
  let S_even : Finset (Fin (p n)) :=
    Finset.univ.image fun k : Fin n => (⟨2 * (k.val + 1), by dsimp [p]; omega⟩ : Fin (p n))
  let S_odd : Finset (Fin (p n)) :=
    Finset.univ.image fun k : Fin n => (⟨p n - 2 * (k.val + 1), by dsimp [p]; omega⟩ : Fin (p n))
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [S_even, S_odd, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff] at ht1 ht2
    rcases ht1 with ⟨k1, hk1⟩
    rcases ht2 with ⟨k2, hk2⟩
    dsimp [p] at hk1 hk2; omega
  have hunion : (Finset.univ : Finset (Fin (p n))).erase ⟨0, hp.pos⟩ = S_even ∪ S_odd := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      S_even, S_odd, Finset.mem_image, Fin.ext_iff]
    constructor
    · intro ht
      have ht_lt : t.val < 2 * n + 1 := t.isLt
      have ht_pos : t.val ≠ 0 := fun h => ht (Fin.ext h)
      by_cases hev : t.val % 2 = 0
      · left; exact ⟨⟨t.val / 2 - 1, by omega⟩, by dsimp; omega⟩
      · right; exact ⟨⟨(2 * n + 1 - t.val) / 2 - 1, by omega⟩, by dsimp [p]; omega⟩
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · intro h; have hv := congrArg Fin.val h; dsimp [p] at hk hv; omega
      · intro h; have hv := congrArg Fin.val h; dsimp [p] at hk hv; omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega))]
    rfl
  · rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; simp [p] at this; omega))]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 2
    have h1 : ζ n ^ (p n - 2 * (k.val + 1)) = (xNode n k.succ)⁻¹ := by
      simp only [xNode, Fin.val_succ, ← zpow_natCast, ← zpow_neg]
      refine ζ_zpow_eq_of_dvd n hp ?_
      refine ⟨1, ?_⟩
      have hk : 2 * (k.val + 1) ≤ p n := by dsimp [p]; omega
      zify [hk]
      ring
    exact h1.symm

private lemma gp_mul_gPoly_eval_inv (hp : (p n).Prime) (hp4 : (p n) % 4 = 3)
    (i : Fin (n + 1)) (_hi : i.val ≠ 0) :
    gp n i * (gPoly n).eval ((xNode n i)⁻¹) =
      - (p n : ℂ) * ζ n ^ (- (q n : ℤ)) * ζ n ^ (- (i.val : ℤ)) *
        (1 - xNode n i) * (xNode n i)⁻¹ := by
  have hpoly := gPoly_mul_gInvPoly n hp
  have hg_split : gPoly n = (Polynomial.X - Polynomial.C (xNode n i)) *
      ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (xNode n k)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hxp_split : (Polynomial.X : ℂ[X]) ^ p n - 1 =
      (Polynomial.X - Polynomial.C (xNode n i)) *
        ∑ t ∈ Finset.range (p n),
          Polynomial.C ((xNode n i) ^ (p n - 1 - t)) * Polynomial.X ^ t := by
    have hpow : (xNode n i) ^ p n = 1 := by
      rw [xNode, ← pow_mul, mul_comm, pow_mul, ζ_pow_p n hp, one_pow]
    have hgeom := geom_sum₂_mul Polynomial.X (Polynomial.C (xNode n i)) (p n)
    rw [← Polynomial.C_pow, hpow, map_one, mul_comm] at hgeom
    rw [← hgeom]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.C_pow, mul_comm]
  rw [hg_split, hxp_split] at hpoly
  have hpoly' : (Polynomial.X - Polynomial.C (xNode n i)) *
      ((∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (xNode n k))) * gInvPoly n) =
      (Polynomial.X - Polynomial.C (xNode n i)) *
        ((Polynomial.X - 1) * ∑ t ∈ Finset.range (p n),
          Polynomial.C ((xNode n i) ^ (p n - 1 - t)) * Polynomial.X ^ t) := by
    linear_combination hpoly
  have hcancel := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (xNode n i)) hpoly'
  have heval := congrArg (Polynomial.eval (xNode n i)) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_finsetSum, Polynomial.eval_pow] at heval
  have hsum_eval :
      (∑ t ∈ Finset.range (p n), xNode n i ^ (p n - 1 - t) * xNode n i ^ t) =
        (p n : ℂ) * (xNode n i)⁻¹ := by
    have hterm : ∀ t ∈ Finset.range (p n),
        xNode n i ^ (p n - 1 - t) * xNode n i ^ t = (xNode n i)⁻¹ := by
      intro t ht
      have hlt : t < p n := Finset.mem_range.mp ht
      rw [← pow_add, show p n - 1 - t + t = p n - 1 by omega]
      have hpow : xNode n i ^ p n = 1 := by
        rw [xNode, ← pow_mul, mul_comm, pow_mul, ζ_pow_p n hp, one_pow]
      have : xNode n i ^ (p n - 1) * xNode n i = 1 := by
        rw [← pow_succ, show p n - 1 + 1 = p n by omega, hpow]
      exact eq_inv_of_mul_eq_one_left this
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eval] at heval
  have hginv : (gInvPoly n).eval (xNode n i) =
      ζ n ^ (i.val : ℤ) * ζ n ^ (q n : ℤ) * (gPoly n).eval ((xNode n i)⁻¹) := by
    simp only [gInvPoly, gPoly, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hfactor : ∀ k : Fin (n + 1),
        xNode n i - (xNode n k)⁻¹ =
          (- xNode n i) * (xNode n k)⁻¹ * ((xNode n i)⁻¹ - xNode n k) := by
      intro k
      field_simp [xNode_ne_zero n i, xNode_ne_zero n k]
      ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib, prod_xNode_eq n hp hp4]
    have heven : Even (n + 1) := ⟨q n, by have := two_mul_q n hp4; omega⟩
    have hpow : (- xNode n i) ^ (n + 1) = ζ n ^ (i.val : ℤ) := by
      rw [neg_pow, Even.neg_one_pow heven, one_mul, xNode, ← pow_mul, ← zpow_natCast]
      refine ζ_zpow_eq_of_dvd n hp ?_
      refine ⟨(i.val : ℤ), ?_⟩
      have : 2 * i.val * (n + 1) = p n * i.val + i.val := by nlinarith
      zify at this ⊢; linarith
    rw [hpow, ← zpow_neg, neg_neg]
  rw [hginv] at heval
  have h1 : gp n i * (ζ n ^ (i.val : ℤ) * ζ n ^ (q n : ℤ) * (gPoly n).eval ((xNode n i)⁻¹)) =
      (xNode n i - 1) * ((p n : ℂ) * (xNode n i)⁻¹) := heval
  have hζi := zpow_ne_zero (i.val : ℤ) (ζ_ne_zero n)
  have hζq := zpow_ne_zero (q n : ℤ) (ζ_ne_zero n)
  have h2 : ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ) = 1 := by
    rw [← zpow_add₀ (ζ_ne_zero n), neg_add_cancel, zpow_zero]
  have h3 : ζ n ^ (- (i.val : ℤ)) * ζ n ^ (i.val : ℤ) = 1 := by
    rw [← zpow_add₀ (ζ_ne_zero n), neg_add_cancel, zpow_zero]
  calc
    gp n i * (gPoly n).eval ((xNode n i)⁻¹)
      = (ζ n ^ (- (q n : ℤ)) * ζ n ^ (- (i.val : ℤ))) *
          (gp n i * (ζ n ^ (i.val : ℤ) * ζ n ^ (q n : ℤ) * (gPoly n).eval ((xNode n i)⁻¹))) := by
        calc
          gp n i * (gPoly n).eval ((xNode n i)⁻¹)
            = 1 * 1 * (gp n i * (gPoly n).eval ((xNode n i)⁻¹)) := by ring
          _ = (ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ)) *
              (ζ n ^ (- (i.val : ℤ)) * ζ n ^ (i.val : ℤ)) *
              (gp n i * (gPoly n).eval ((xNode n i)⁻¹)) := by rw [h2, h3]
          _ = _ := by ring
    _ = (ζ n ^ (- (q n : ℤ)) * ζ n ^ (- (i.val : ℤ))) *
          ((xNode n i - 1) * ((p n : ℂ) * (xNode n i)⁻¹)) := by rw [h1]
    _ = - (p n : ℂ) * ζ n ^ (- (q n : ℤ)) * ζ n ^ (- (i.val : ℤ)) *
          (1 - xNode n i) * (xNode n i)⁻¹ := by ring

private lemma aNode_mul_Umat_eq_Kmat (hp : (p n).Prime) (i j : Fin (n + 1)) :
    aNode n i * aNode n j * Umat n i j = Kmat n i j := by
  simp only [Umat, Kmat, kMat, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij, if_neg hij]
    have hnot00 : ¬ (i.val = 0 ∧ j.val = 0) := by
      rintro ⟨hi, hj⟩; exact hij (Fin.ext (by omega))
    have h1m := one_sub_aNode_mul_ne_zero n hp hnot00
    have h1p := one_add_aNode_mul_ne_zero n hp hnot00
    have h1x : 1 - xNode n i * xNode n j =
        (1 - aNode n i * aNode n j) * (1 + aNode n i * aNode n j) := by
      rw [← aNode_sq n hp i, ← aNode_sq n hp j]; ring
    have hai := aNode_ne_zero n hp i
    have haj := aNode_ne_zero n hp j
    simp only [fVal, kEntry]
    rw [h1x]
    have hnum : aNode n i * aNode n j *
        ((aNode n i)⁻¹ * (1 - xNode n i) - (aNode n j)⁻¹ * (1 - xNode n j)) =
        (aNode n j - aNode n i) * (1 + aNode n i * aNode n j) := by
      rw [← aNode_sq n hp i, ← aNode_sq n hp j]
      field_simp [hai, haj]
      ring
    rw [mul_div_assoc', hnum, mul_div_mul_right _ _ h1p]

private lemma Umat_eq_Ginv_Kmat_Ginv (hp : (p n).Prime) :
    Umat n = GinvMat n * Kmat n * GinvMat n := by
  ext i j
  simp only [GinvMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h := aNode_mul_Umat_eq_Kmat n hp i j
  have hai := aNode_ne_zero n hp i
  have haj := aNode_ne_zero n hp j
  rw [← h]
  field_simp [hai, haj]

private lemma Cmat_eq_factorization (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Cmat n = lam n • (Smat n * Kmat n * (Smat n)ᵀ) := by
  have hVsymm : (Vmat n)ᵀ = Vmat n := by
    ext i j
    simp only [Matrix.transpose_apply, Vmat, Matrix.vandermonde_apply, xNode, ← pow_mul]
    congr 1; ring
  have hS : Smat n * Kmat n * (Smat n)ᵀ =
      Vmat n * Dmat n * Umat n * Dmat n * Vmat n := by
    simp only [Smat, Matrix.transpose_mul, Matrix.diagonal_transpose, hVsymm, Dmat, GinvMat,
      Umat_eq_Ginv_Kmat_Ginv n hp, Matrix.mul_assoc]
  rw [hS]
  ext r s
  simp only [Matrix.smul_apply, smul_eq_mul, Cmat, Matrix.of_apply]
  have hentry : (Vmat n * Dmat n * Umat n * Dmat n * Vmat n) r s =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        xNode n i ^ r.val * (gp n i)⁻¹ * Umat n i j * (gp n j)⁻¹ * xNode n j ^ s.val := by
    have h1 : Vmat n * Dmat n * Umat n * Dmat n * Vmat n =
        (Vmat n * Dmat n) * (Umat n * (Dmat n * Vmat n)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dmat, Matrix.mul_diagonal, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diagonal_mul, Vmat, Matrix.vandermonde_apply]
    have hV : xNode n r ^ i.val = xNode n i ^ r.val := by
      simp only [xNode, ← pow_mul]; congr 1; ring
    rw [hV]; ring
  rw [hentry]
  have hUsplit : ∀ i j : Fin (n + 1),
      Umat n i j =
        (if i.val = 0 then 0 else fVal n i / (1 - xNode n i * xNode n j)) -
        (if j.val = 0 then 0 else fVal n j / (1 - xNode n i * xNode n j)) := by
    intro i j
    simp only [Umat, Matrix.of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [hj, hij]
    · have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
      have hf0 : fVal n i = 0 := by simp [fVal, xNode, hi]
      simp [hi, hj, hij, hf0, zero_sub, neg_div]
    · have hij : i ≠ j := fun h => hi (by rw [h]; exact hj)
      have hf0 : fVal n j = 0 := by simp [fVal, xNode, hj]
      simp [hi, hj, hij, hf0]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij, sub_div]
  simp_rw [hUsplit]
  have hsplit_sum :
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        xNode n i ^ r.val * (gp n i)⁻¹ *
          ((if i.val = 0 then 0 else fVal n i / (1 - xNode n i * xNode n j)) -
           (if j.val = 0 then 0 else fVal n j / (1 - xNode n i * xNode n j))) *
          (gp n j)⁻¹ * xNode n j ^ s.val) =
      (∑ i : Fin (n + 1), if i.val = 0 then 0 else
        xNode n i ^ r.val * (gp n i)⁻¹ * fVal n i *
          ∑ j : Fin (n + 1), xNode n j ^ s.val / (gp n j * (1 - xNode n i * xNode n j))) -
      (∑ j : Fin (n + 1), if j.val = 0 then 0 else
        xNode n j ^ s.val * (gp n j)⁻¹ * fVal n j *
          ∑ i : Fin (n + 1), xNode n i ^ r.val / (gp n i * (1 - xNode n j * xNode n i))) := by
    have h1 : ∀ i j : Fin (n + 1),
        xNode n i ^ r.val * (gp n i)⁻¹ *
          ((if i.val = 0 then 0 else fVal n i / (1 - xNode n i * xNode n j)) -
           (if j.val = 0 then 0 else fVal n j / (1 - xNode n i * xNode n j))) *
          (gp n j)⁻¹ * xNode n j ^ s.val =
        (if i.val = 0 then 0 else
          xNode n i ^ r.val * (gp n i)⁻¹ * fVal n i *
            (xNode n j ^ s.val / (gp n j * (1 - xNode n i * xNode n j)))) -
        (if j.val = 0 then 0 else
          xNode n j ^ s.val * (gp n j)⁻¹ * fVal n j *
            (xNode n i ^ r.val / (gp n i * (1 - xNode n j * xNode n i)))) := by
      intro i j
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, div_eq_mul_inv] <;> ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [if_neg hi, ← Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val = 0
      · simp [hj]
      · simp only [if_neg hj, ← Finset.mul_sum]
  rw [hsplit_sum]
  have hlag : ∀ (i : Fin (n + 1)) (hi : i.val ≠ 0) (t : Fin (n + 1)),
      (∑ j : Fin (n + 1), xNode n j ^ t.val / (gp n j * (1 - xNode n i * xNode n j))) =
        (xNode n i)⁻¹ * ((xNode n i)⁻¹) ^ t.val / (gPoly n).eval ((xNode n i)⁻¹) := by
    intro i hi t
    have hnot : ∀ k : Fin (n + 1), (xNode n i)⁻¹ ≠ xNode n k := fun k h => by
      have hm : xNode n i * xNode n k = 1 := by
        rw [← h, mul_inv_cancel₀ (xNode_ne_zero n i)]
      exact xNode_mul_ne_one n hp (fun ⟨h0, _⟩ => hi h0) hm
    have hL := lagrange_eval (xNode n) (xNode_inj n hp)
      (Polynomial.X ^ t.val) (by simp [t.isLt]) ((xNode n i)⁻¹) hnot
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hL
    have hg : (∏ k : Fin (n + 1), ((xNode n i)⁻¹ - xNode n k)) =
        (gPoly n).eval ((xNode n i)⁻¹) := by
      simp [gPoly, Polynomial.eval_prod]
    rw [hg] at hL
    have hsum_eq :
        (∑ j : Fin (n + 1), xNode n j ^ t.val / (gp n j * (1 - xNode n i * xNode n j))) =
          (xNode n i)⁻¹ *
            ∑ j : Fin (n + 1), xNode n j ^ t.val /
              ((∏ k ∈ Finset.univ.erase j, (xNode n j - xNode n k)) *
                ((xNode n i)⁻¹ - xNode n j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [gp]
      have hxi := xNode_ne_zero n i
      have hfactor : 1 - xNode n i * xNode n j = xNode n i * ((xNode n i)⁻¹ - xNode n j) := by
        field_simp [hxi]
      rw [hfactor]
      field_simp [hxi]
    rw [hsum_eq, ← hL]
    ring
  have hterm_simp : ∀ (i : Fin (n + 1)) (hi : i.val ≠ 0) (u v : Fin (n + 1)),
      xNode n i ^ u.val * (gp n i)⁻¹ * fVal n i *
          ((xNode n i)⁻¹ * ((xNode n i)⁻¹) ^ v.val / (gPoly n).eval ((xNode n i)⁻¹)) =
        - (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) * χ n (i.val : ℤ) *
          ζ n ^ (2 * ((u.val : ℤ) - (v.val : ℤ)) * (i.val : ℤ)) := by
    intro i hi u v
    have hgp := gp_mul_gPoly_eval_inv n hp hp4 i hi
    have hf : fVal n i = χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)) * (1 - xNode n i) := by
      have hndvd : ¬ ((p n : ℤ) ∣ (i.val : ℤ)) := by
        intro hd; have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
      have hχsq := χ_sq_eq_one n hp (i.val : ℤ) hndvd
      have hainv : (aNode n i)⁻¹ = χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        simp only [aNode, if_neg hi]
        calc
          (χ n (i.val : ℤ) * ζ n ^ i.val) * (χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)))
            = (χ n (i.val : ℤ) ^ 2) * (ζ n ^ (i.val : ℤ) * ζ n ^ (- (i.val : ℤ))) := by
              rw [zpow_natCast]; ring
          _ = 1 := by
            rw [hχsq, ← zpow_add₀ (ζ_ne_zero n), add_neg_cancel, zpow_zero, one_mul]
      rw [fVal, hainv]
    have hgne : (gPoly n).eval ((xNode n i)⁻¹) ≠ 0 := by
      simp only [gPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr fun h => ?_
      exact xNode_mul_ne_one n hp (i := i) (j := k) (fun ⟨h0, _⟩ => hi h0)
        (by rw [← h, mul_inv_cancel₀ (xNode_ne_zero n i)])
    have h1xne : 1 - xNode n i ≠ 0 := sub_ne_zero.mpr fun h =>
      xNode_mul_ne_one n hp (i := i) (j := 0) (fun ⟨h0, _⟩ => hi h0)
        (by rw [← h, xNode_zero, mul_one])
    have hpne : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hζq : ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ) = 1 := by
      rw [← zpow_add₀ (ζ_ne_zero n), neg_add_cancel, zpow_zero]
    have hpow : xNode n i ^ u.val * ((xNode n i)⁻¹) ^ v.val =
        ζ n ^ (2 * ((u.val : ℤ) - (v.val : ℤ)) * (i.val : ℤ)) := by
      rw [xNode, ← pow_mul, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ (ζ_ne_zero n)]
      congr 1; push_cast; ring
    have hratio : fVal n i / (gp n i * (gPoly n).eval ((xNode n i)⁻¹)) =
        - (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) * χ n (i.val : ℤ) * xNode n i := by
      rw [hgp, hf]
      have hden : - (p n : ℂ) * ζ n ^ (- (q n : ℤ)) * ζ n ^ (- (i.val : ℤ)) *
          (1 - xNode n i) * (xNode n i)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpne)
          (zpow_ne_zero _ (ζ_ne_zero n))) (zpow_ne_zero _ (ζ_ne_zero n))) h1xne)
          (inv_ne_zero (xNode_ne_zero n i))
      rw [div_eq_iff hden]
      have hp1 : (p n : ℂ)⁻¹ * (p n : ℂ) = 1 := inv_mul_cancel₀ hpne
      have hx1 : xNode n i * (xNode n i)⁻¹ = 1 := mul_inv_cancel₀ (xNode_ne_zero n i)
      calc
        χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)) * (1 - xNode n i)
          = 1 * 1 * 1 * (χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)) * (1 - xNode n i)) := by ring
        _ = ((p n : ℂ)⁻¹ * (p n : ℂ)) * (ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ)) *
              (xNode n i * (xNode n i)⁻¹) *
              (χ n (i.val : ℤ) * ζ n ^ (- (i.val : ℤ)) * (1 - xNode n i)) := by
            rw [hp1, hζq, hx1]
        _ = _ := by ring
    calc
      xNode n i ^ u.val * (gp n i)⁻¹ * fVal n i *
          ((xNode n i)⁻¹ * ((xNode n i)⁻¹) ^ v.val / (gPoly n).eval ((xNode n i)⁻¹))
        = (xNode n i ^ u.val * ((xNode n i)⁻¹) ^ v.val) * (xNode n i)⁻¹ *
            (fVal n i / (gp n i * (gPoly n).eval ((xNode n i)⁻¹))) := by
          field_simp [gp_ne_zero n hp i, hgne, xNode_ne_zero n i]
      _ = ζ n ^ (2 * ((u.val : ℤ) - (v.val : ℤ)) * (i.val : ℤ)) * (xNode n i)⁻¹ *
            (- (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) * χ n (i.val : ℤ) * xNode n i) := by
          rw [hpow, hratio]
      _ = - (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) * χ n (i.val : ℤ) *
            ζ n ^ (2 * ((u.val : ℤ) - (v.val : ℤ)) * (i.val : ℤ)) := by
          have := mul_inv_cancel₀ (xNode_ne_zero n i)
          linear_combination (- (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) * χ n (i.val : ℤ) *
            ζ n ^ (2 * ((u.val : ℤ) - (v.val : ℤ)) * (i.val : ℤ))) * this
  have hsum1 :
      (∑ i : Fin (n + 1), if i.val = 0 then 0 else
        xNode n i ^ r.val * (gp n i)⁻¹ * fVal n i *
          ∑ j : Fin (n + 1), xNode n j ^ s.val / (gp n j * (1 - xNode n i * xNode n j))) =
      - (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) *
        ∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
          ζ n ^ (2 * ((r.val : ℤ) - (s.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_add]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_neg (show k.succ.val ≠ 0 from Nat.succ_ne_zero k.val),
      hlag k.succ (Nat.succ_ne_zero k.val) s,
      hterm_simp k.succ (Nat.succ_ne_zero k.val) r s]
    simp [Fin.val_succ]; ring
  have hsum2 :
      (∑ j : Fin (n + 1), if j.val = 0 then 0 else
        xNode n j ^ s.val * (gp n j)⁻¹ * fVal n j *
          ∑ i : Fin (n + 1), xNode n i ^ r.val / (gp n i * (1 - xNode n j * xNode n i))) =
      - (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) *
        ∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
          ζ n ^ (2 * ((s.val : ℤ) - (r.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, ↓reduceIte, zero_add]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_neg (show k.succ.val ≠ 0 from Nat.succ_ne_zero k.val),
      hlag k.succ (Nat.succ_ne_zero k.val) r,
      hterm_simp k.succ (Nat.succ_ne_zero k.val) s r]
    simp [Fin.val_succ]; ring
  rw [hsum1, hsum2]
  have hcombine :
      (∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
          ζ n ^ (2 * ((r.val : ℤ) - (s.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ))) -
      (∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
          ζ n ^ (2 * ((s.val : ℤ) - (r.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ))) =
      τ n (2 * ((r.val : ℤ) - (s.val : ℤ))) := by
    have : NeZero (p n) := ⟨hp.ne_zero⟩
    let d : ℤ := 2 * ((r.val : ℤ) - (s.val : ℤ))
    let S_lo : Finset (ZMod (p n)) :=
      Finset.univ.image fun k : Fin n => ((k.val + 1 : ℕ) : ZMod (p n))
    let S_hi : Finset (ZMod (p n)) :=
      Finset.univ.image fun k : Fin n => - ((k.val + 1 : ℕ) : ZMod (p n))
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S_lo, S_hi, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
      rcases hu1 with ⟨k1, rfl⟩
      rcases hu2 with ⟨k2, hk2⟩
      have h0 : (((k1.val + 1 + (k2.val + 1) : ℕ) : ZMod (p n))) = 0 := by
        rw [Nat.cast_add, ← hk2, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (by omega) h0
      dsimp [p] at hle; omega
    have hunion : (Finset.univ : Finset (ZMod (p n))).erase 0 = S_lo ∪ S_hi := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        S_lo, S_hi, Finset.mem_image, true_and]
      constructor
      · intro hu
        have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun hv => hu ((ZMod.val_eq_zero u).mp hv))
        have hlt : u.val < p n := u.val_lt
        by_cases hle : u.val ≤ n
        · left
          refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          simp [Nat.sub_add_cancel hpos]
        · right
          refine ⟨⟨p n - u.val - 1, by dsimp [p] at hlt ⊢; omega⟩, ?_⟩
          have h1 : p n - u.val - 1 + 1 = p n - u.val := by dsimp [p] at hlt ⊢; omega
          rw [h1]
          have h2 : ((p n - u.val : ℕ) : ZMod (p n)) = - u := by
            have hadd : ((p n - u.val : ℕ) : ZMod (p n)) + u = 0 := by
              calc
                ((p n - u.val : ℕ) : ZMod (p n)) + u
                  = ((p n - u.val : ℕ) : ZMod (p n)) + (u.val : ZMod (p n)) := by
                    rw [ZMod.natCast_zmod_val]
                _ = ((p n - u.val + u.val : ℕ) : ZMod (p n)) := (Nat.cast_add _ _).symm
                _ = (p n : ZMod (p n)) := by rw [Nat.sub_add_cancel hlt.le]
                _ = 0 := ZMod.natCast_self (p n)
            exact eq_neg_of_add_eq_zero_left hadd
          rw [h2, neg_neg]
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · intro h; rw [ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
        · intro h; rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
    rw [τ, hunion, Finset.sum_union hdisj]
    have hlo :
        (∑ u ∈ S_lo, χ n (u.val : ℤ) * ζz n ((d : ZMod (p n)) * u)) =
          ∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
            ζ n ^ (d * ((k.val + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_image (fun k1 _ k2 _ h => by
        have hv1 : ((k1.val + 1 : ℕ) : ZMod (p n)).val = k1.val + 1 :=
          ZMod.val_natCast_of_lt (by dsimp [p]; omega)
        have hv2 : ((k2.val + 1 : ℕ) : ZMod (p n)).val = k2.val + 1 :=
          ZMod.val_natCast_of_lt (by dsimp [p]; omega)
        have := congrArg ZMod.val h
        rw [hv1, hv2] at this
        exact Fin.ext (by omega))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hv : ((k.val + 1 : ℕ) : ZMod (p n)).val = k.val + 1 :=
        ZMod.val_natCast_of_lt (by dsimp [p]; omega)
      have hcast : ((d * ((k.val + 1 : ℕ) : ℤ) : ℤ) : ZMod (p n)) =
          (d : ZMod (p n)) * ((k.val + 1 : ℕ) : ZMod (p n)) := by push_cast; rfl
      rw [hv, ← hcast, ζz_eq_zpow n hp]
    have hhi :
        (∑ u ∈ S_hi, χ n (u.val : ℤ) * ζz n ((d : ZMod (p n)) * u)) =
          - ∑ k : Fin n, χ n ((k.val + 1 : ℕ) : ℤ) *
            ζ n ^ (2 * ((s.val : ℤ) - (r.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_image (fun k1 _ k2 _ h => by
        have h' := neg_inj.mp h
        have hv1 : ((k1.val + 1 : ℕ) : ZMod (p n)).val = k1.val + 1 :=
          ZMod.val_natCast_of_lt (by dsimp [p]; omega)
        have hv2 : ((k2.val + 1 : ℕ) : ZMod (p n)).val = k2.val + 1 :=
          ZMod.val_natCast_of_lt (by dsimp [p]; omega)
        have := congrArg ZMod.val h'
        rw [hv1, hv2] at this
        exact Fin.ext (by omega))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcast1 : ((- ((k.val + 1 : ℕ) : ℤ) : ℤ) : ZMod (p n)) =
          - ((k.val + 1 : ℕ) : ZMod (p n)) := by push_cast; rfl
      have hcast2 : ((2 * ((s.val : ℤ) - (r.val : ℤ)) * ((k.val + 1 : ℕ) : ℤ) : ℤ) : ZMod (p n)) =
          (d : ZMod (p n)) * (- ((k.val + 1 : ℕ) : ZMod (p n))) := by
        simp only [d]; push_cast; ring
      have hχ : χ n ((- ((k.val + 1 : ℕ) : ZMod (p n))).val : ℤ) =
          - χ n ((k.val + 1 : ℕ) : ℤ) := by
        rw [← hcast1, χ_zmod_eq n hp, χ_neg n hp4]
      rw [hχ, ← hcast2, ζz_eq_zpow n hp]
      ring
    rw [hlo, hhi]; ring
  rw [← mul_sub, hcombine]
  have hτ : τ n (2 * ((r.val : ℤ) - (s.val : ℤ))) =
      χ n ((r.val : ℤ) - (s.val : ℤ)) * τ n 2 := by
    rw [τ_eq_χ_mul_τ_one n hp hp4, τ_eq_χ_mul_τ_one n hp hp4 2, χ_mul]; ring
  rw [hτ]
  have hζq : ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ) = 1 := by
    rw [← zpow_add₀ (ζ_ne_zero n), neg_add_cancel, zpow_zero]
  have hpne : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    χ n ((s.val : ℤ) - (r.val : ℤ))
      = - χ n ((r.val : ℤ) - (s.val : ℤ)) := by
        rw [show (s.val : ℤ) - (r.val : ℤ) = - ((r.val : ℤ) - (s.val : ℤ)) by ring, χ_neg n hp4]
    _ = ((τ n 2) ^ 2 * (p n : ℂ)⁻¹) * (ζ n ^ (- (q n : ℤ)) * ζ n ^ (q n : ℤ)) *
          χ n ((r.val : ℤ) - (s.val : ℤ)) := by
        rw [τ_two_sq n hp hp4, hζq, mul_one]
        field_simp [hpne]
    _ = lam n * (- (p n : ℂ)⁻¹ * ζ n ^ (q n : ℤ) *
          (χ n ((r.val : ℤ) - (s.val : ℤ)) * τ n 2)) := by
        simp only [lam]; ring

-- Determinant of C is 1

private def qrSet (n : ℕ) : Finset (ZMod (p n)) :=
  Finset.univ.filter fun u => u ≠ 0 ∧ jacobiSym (u.val : ℤ) (p n) = 1

private lemma mem_qrSet_iff (_hp : (p n).Prime) (u : ZMod (p n)) :
    u ∈ qrSet n ↔ u ≠ 0 ∧ jacobiSym (u.val : ℤ) (p n) = 1 := by
  simp [qrSet]

private lemma qrSet_mul_mem (hp : (p n).Prime) {u v : ZMod (p n)}
    (hu : u ∈ qrSet n) (hv : v ∈ qrSet n) : u * v ∈ qrSet n := by
  have : Fact (p n).Prime := ⟨hp⟩
  rw [mem_qrSet_iff n hp] at hu hv ⊢
  refine ⟨mul_ne_zero hu.1 hv.1, ?_⟩
  have hcast : (((u.val : ℤ) * (v.val : ℤ) : ℤ) : ZMod (p n)) = u * v := by simp
  have hχ := χ_zmod_eq n hp ((u.val : ℤ) * (v.val : ℤ))
  rw [hcast, χ_mul] at hχ
  simp only [χ, ← Int.cast_mul, Int.cast_inj] at hχ
  rw [hχ, hu.2, hv.2, mul_one]

private lemma qrSet_inv_mem (hp : (p n).Prime) {u : ZMod (p n)}
    (hu : u ∈ qrSet n) : u⁻¹ ∈ qrSet n := by
  have : Fact (p n).Prime := ⟨hp⟩
  rw [mem_qrSet_iff n hp] at hu ⊢
  refine ⟨inv_ne_zero hu.1, ?_⟩
  have hndvd : ¬ ((p n : ℤ) ∣ (u⁻¹.val : ℤ)) := by
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u⁻¹.val : ℤ) (p n)).mpr hd
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact inv_ne_zero hu.1 h0
  rcases jacobiSym_eq_one_or_neg_one n hp (u⁻¹.val : ℤ) hndvd with h1 | hneg
  · exact h1
  · exfalso
    have hcast : (((u.val : ℤ) * (u⁻¹.val : ℤ) : ℤ) : ZMod (p n)) = 1 := by
      push_cast; simp [mul_inv_cancel₀ hu.1]
    have hχ := χ_zmod_eq n hp ((u.val : ℤ) * (u⁻¹.val : ℤ))
    rw [hcast, χ_mul] at hχ
    have h1val : ((1 : ZMod (p n)).val : ℤ) = 1 := by
      rw [ZMod.val_one'' (ne_of_gt hp.one_lt)]
      simp
    simp only [χ, h1val, jacobiSym.one_left, ← Int.cast_mul, Int.cast_inj] at hχ
    rw [hu.2, hneg] at hχ
    omega

private lemma qrSet_neg_notMem (hp : (p n).Prime) (hp4 : (p n) % 4 = 3)
    {u : ZMod (p n)} (hu : u ∈ qrSet n) : -u ∉ qrSet n := by
  rw [mem_qrSet_iff n hp] at hu ⊢
  rintro ⟨_, h1⟩
  have hcast : ((-(u.val : ℤ) : ℤ) : ZMod (p n)) = -u := by simp
  have hχ := χ_zmod_eq n hp (-(u.val : ℤ))
  rw [hcast, χ_neg n hp4] at hχ
  simp only [χ, ← Int.cast_neg, Int.cast_inj] at hχ
  rw [h1, hu.2] at hχ
  omega

private lemma qrSet_disjoint_neg (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Disjoint (qrSet n) ((qrSet n).image (- ·)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_image.mp hu2 with ⟨v, hv, rfl⟩
  exact qrSet_neg_notMem n hp hp4 hv hu1

private lemma erase_zero_eq_qrSet_union_neg (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (Finset.univ : Finset (ZMod (p n))).erase 0 = qrSet n ∪ (qrSet n).image (- ·) := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  ext u
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    mem_qrSet_iff n hp, Finset.mem_image]
  constructor
  · intro hu
    have hndvd : ¬ ((p n : ℤ) ∣ (u.val : ℤ)) := fun hd => by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u.val : ℤ) (p n)).mpr hd
      simp at h0; exact hu h0
    rcases jacobiSym_eq_one_or_neg_one n hp (u.val : ℤ) hndvd with h1 | hneg
    · exact Or.inl ⟨hu, h1⟩
    · refine Or.inr ⟨-u, ⟨neg_ne_zero.mpr hu, ?_⟩, neg_neg u⟩
      have hcast : ((-(u.val : ℤ) : ℤ) : ZMod (p n)) = -u := by simp
      have hχ := χ_zmod_eq n hp (-(u.val : ℤ))
      rw [hcast, χ_neg n hp4] at hχ
      simp only [χ, ← Int.cast_neg, Int.cast_inj] at hχ
      rw [hneg] at hχ; omega
  · rintro (⟨hu, _⟩ | ⟨v, ⟨hv, _⟩, rfl⟩)
    · exact hu
    · exact neg_ne_zero.mpr hv

private lemma qrSet_card (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (qrSet n).card = n := by
  have h := congrArg Finset.card (erase_zero_eq_qrSet_union_neg n hp hp4)
  rw [Finset.card_union_of_disjoint (qrSet_disjoint_neg n hp hp4),
    Finset.card_image_of_injective _ neg_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h
  dsimp [p] at h; omega

private lemma prod_norm_qrSet_sq (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (∏ u ∈ qrSet n, ‖1 - ζz n u‖) ^ 2 = (p n : ℝ) := by
  have h := prod_norm_one_sub_ζz_eq_p n hp
  rw [erase_zero_eq_qrSet_union_neg n hp hp4,
    Finset.prod_union (qrSet_disjoint_neg n hp hp4),
    Finset.prod_image (fun a _ b _ hab => neg_injective hab)] at h
  have hneg : (∏ u ∈ qrSet n, ‖1 - ζz n (-u)‖) = ∏ u ∈ qrSet n, ‖1 - ζz n u‖ :=
    Finset.prod_congr rfl fun u _ => norm_one_sub_ζz_neg n hp u
  rw [hneg, ← sq] at h
  exact h

private lemma prod_one_add_diff_qrSet (hn : 1 < n) (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 + ζz n (v - u)‖) = 1 := by
  have : Fact (p n).Prime := ⟨hp⟩
  have h2ndvd : ¬ ((p n : ℤ) ∣ 2) := fun hd => by
    have := Int.le_of_dvd (by norm_num) hd; have := p_ge_seven n hn hp4; omega
  have h2ne : (2 : ZMod (p n)) ≠ 0 := fun h =>
    h2ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 (p n)).mp (by simpa using h))
  let c : ZMod (p n) := if jacobiSym 2 (p n) = 1 then 2 else -2
  have hc_mem : c ∈ qrSet n := by
    rw [mem_qrSet_iff n hp]
    by_cases h2 : jacobiSym 2 (p n) = 1
    · simp only [c, if_pos h2]
      refine ⟨h2ne, ?_⟩
      have hcast : ((2 : ℤ) : ZMod (p n)) = (2 : ZMod (p n)) := by simp
      have hχ := χ_zmod_eq n hp 2
      rw [hcast] at hχ; simp only [χ, Int.cast_inj] at hχ
      rw [hχ, h2]
    · simp only [c, if_neg h2]
      refine ⟨neg_ne_zero.mpr h2ne, ?_⟩
      have h2neg : jacobiSym 2 (p n) = -1 :=
        (jacobiSym_eq_one_or_neg_one n hp 2 h2ndvd).resolve_left h2
      have hcast : ((-2 : ℤ) : ZMod (p n)) = (-2 : ZMod (p n)) := by simp
      have hχ := χ_zmod_eq n hp (-2)
      rw [hcast, χ_neg n hp4] at hχ
      simp only [χ, ← Int.cast_neg, Int.cast_inj] at hχ
      rw [hχ, h2neg]; omega
  have hc_ne : c ≠ 0 := (mem_qrSet_iff n hp c |>.mp hc_mem).1
  have hnorm_c : ∀ x : ZMod (p n), ‖1 - ζz n (c * x)‖ = ‖1 - ζz n (2 * x)‖ := by
    intro x
    by_cases h2 : jacobiSym 2 (p n) = 1
    · simp [c, h2]
    · simp only [c, if_neg h2, neg_mul]
      exact norm_one_sub_ζz_neg n hp (2 * x)
  have hbij_mul :
      (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (v - u)‖) =
        ∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (2 * (v - u))‖ := by
    have hstep :
        (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (c * v - c * u)‖) =
          ∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (v - u)‖ := by
      refine Finset.prod_bij (fun u _ => c * u) ?_ ?_ ?_ ?_
      · intro u hu; exact qrSet_mul_mem n hp hc_mem hu
      · intro u1 _ u2 _ h; exact mul_left_cancel₀ hc_ne h
      · intro u hu
        refine ⟨c⁻¹ * u, qrSet_mul_mem n hp (qrSet_inv_mem n hp hc_mem) hu,
          mul_inv_cancel_left₀ hc_ne u⟩
      · intro u hu
        refine Finset.prod_bij (fun v _ => c * v) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_erase] at hv ⊢
          exact ⟨fun h => hv.1 (mul_left_cancel₀ hc_ne h), qrSet_mul_mem n hp hc_mem hv.2⟩
        · intro v1 _ v2 _ h; exact mul_left_cancel₀ hc_ne h
        · intro v hv
          rw [Finset.mem_erase] at hv
          refine ⟨c⁻¹ * v, ?_, mul_inv_cancel_left₀ hc_ne v⟩
          rw [Finset.mem_erase]
          exact ⟨fun h => hv.1 (by rw [← mul_inv_cancel_left₀ hc_ne v, h]),
            qrSet_mul_mem n hp (qrSet_inv_mem n hp hc_mem) hv.2⟩
        · intro v _; rfl
    rw [← hstep]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    rw [← mul_sub, hnorm_c]
  have hsplit :
      (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (2 * (v - u))‖) =
        (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (v - u)‖) *
        (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 + ζz n (v - u)‖) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_mul, show (1 - ζz n (v - u)) * (1 + ζz n (v - u)) =
      1 - ζz n (v - u) * ζz n (v - u) by ring, ← ζz_add n hp, ← two_mul]
  have hne : (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (v - u)‖) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun v hv => ?_
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have h0 := (ζz_eq_one_iff n hp (v - u)).mp h.symm
    exact (Finset.mem_erase.mp hv).1 (sub_eq_zero.mp h0)
  rw [hsplit] at hbij_mul
  exact mul_left_cancel₀ hne (by linarith)

private lemma prod_one_sub_sum_qrSet (hn : 1 < n) (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (u + v)‖) = (p n : ℝ) ^ (q n - 1) := by
  have : Fact (p n).Prime := ⟨hp⟩
  let R := qrSet n
  let fiber (d : ZMod (p n)) : Finset (ZMod (p n) × ZMod (p n)) :=
    R.offDiag.filter fun x => x.1 + x.2 = d
  have hfiber_card : ∀ d1 ∈ R, ∀ d2 ∈ R, (fiber d1).card = (fiber d2).card := by
    intro d1 hd1 d2 hd2
    let s : ZMod (p n) := d2 * d1⁻¹
    have hs : s ∈ R := qrSet_mul_mem n hp hd2 (qrSet_inv_mem n hp hd1)
    have hs_ne : s ≠ 0 := (mem_qrSet_iff n hp s |>.mp hs).1
    have hd1_ne : d1 ≠ 0 := (mem_qrSet_iff n hp d1 |>.mp hd1).1
    refine Finset.card_bij (fun x _ => (s * x.1, s * x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_offDiag] at hx ⊢
      refine ⟨⟨qrSet_mul_mem n hp hs hx.1.1, qrSet_mul_mem n hp hs hx.1.2.1,
        fun h => hx.1.2.2 (mul_left_cancel₀ hs_ne h)⟩, ?_⟩
      rw [← mul_add, hx.2]; simp only [s]; exact inv_mul_cancel_right₀ hd1_ne d2
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ hs_ne h.1) (mul_left_cancel₀ hs_ne h.2)
    · intro y hy
      simp only [fiber, Finset.mem_filter, Finset.mem_offDiag] at hy
      have hsinv : s⁻¹ ∈ R := qrSet_inv_mem n hp hs
      refine ⟨(s⁻¹ * y.1, s⁻¹ * y.2), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_offDiag]
        refine ⟨⟨qrSet_mul_mem n hp hsinv hy.1.1, qrSet_mul_mem n hp hsinv hy.1.2.1,
          fun h => hy.1.2.2 (mul_left_cancel₀ (inv_ne_zero hs_ne) h)⟩, ?_⟩
        rw [← mul_add, hy.2]
        have hd2_ne : d2 ≠ 0 := (mem_qrSet_iff n hp d2 |>.mp hd2).1
        simp only [s, mul_inv_rev, inv_inv]
        rw [mul_assoc, inv_mul_cancel₀ hd2_ne, mul_one]
      · simp [mul_inv_cancel_left₀ hs_ne]
  have hfiber_neg_card : ∀ d1 ∈ R, ∀ d2 ∈ R, (fiber (-d1)).card = (fiber (-d2)).card := by
    intro d1 hd1 d2 hd2
    let s : ZMod (p n) := d2 * d1⁻¹
    have hs : s ∈ R := qrSet_mul_mem n hp hd2 (qrSet_inv_mem n hp hd1)
    have hs_ne : s ≠ 0 := (mem_qrSet_iff n hp s |>.mp hs).1
    have hd1_ne : d1 ≠ 0 := (mem_qrSet_iff n hp d1 |>.mp hd1).1
    refine Finset.card_bij (fun x _ => (s * x.1, s * x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_offDiag] at hx ⊢
      refine ⟨⟨qrSet_mul_mem n hp hs hx.1.1, qrSet_mul_mem n hp hs hx.1.2.1,
        fun h => hx.1.2.2 (mul_left_cancel₀ hs_ne h)⟩, ?_⟩
      rw [← mul_add, hx.2, mul_neg]; simp only [s]; rw [inv_mul_cancel_right₀ hd1_ne]
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ hs_ne h.1) (mul_left_cancel₀ hs_ne h.2)
    · intro y hy
      simp only [fiber, Finset.mem_filter, Finset.mem_offDiag] at hy
      have hsinv : s⁻¹ ∈ R := qrSet_inv_mem n hp hs
      refine ⟨(s⁻¹ * y.1, s⁻¹ * y.2), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_offDiag]
        refine ⟨⟨qrSet_mul_mem n hp hsinv hy.1.1, qrSet_mul_mem n hp hsinv hy.1.2.1,
          fun h => hy.1.2.2 (mul_left_cancel₀ (inv_ne_zero hs_ne) h)⟩, ?_⟩
        rw [← mul_add, hy.2, mul_neg]
        have hd2_ne : d2 ≠ 0 := (mem_qrSet_iff n hp d2 |>.mp hd2).1
        simp only [s, mul_inv_rev, inv_inv]
        rw [mul_assoc, inv_mul_cancel₀ hd2_ne, mul_one]
      · simp [mul_inv_cancel_left₀ hs_ne]
  have h1mem : (1 : ZMod (p n)) ∈ R := by
    rw [mem_qrSet_iff n hp]
    refine ⟨one_ne_zero, ?_⟩
    rw [ZMod.val_one'' (ne_of_gt hp.one_lt)]; simp
  let Npos : ℕ := (fiber 1).card
  let Nneg : ℕ := (fiber (-1)).card
  have hsum_ne_zero : ∀ x ∈ R.offDiag, x.1 + x.2 ≠ 0 := by
    intro x hx h0
    simp only [Finset.mem_offDiag] at hx
    have : x.2 = -x.1 := eq_neg_of_add_eq_zero_right h0
    rw [this] at hx
    exact qrSet_neg_notMem n hp hp4 hx.1 hx.2.1
  have hmaps : ∀ x ∈ R.offDiag, x.1 + x.2 ∈ (Finset.univ : Finset (ZMod (p n))).erase 0 := by
    intro x hx; exact Finset.mem_erase.mpr ⟨hsum_ne_zero x hx, Finset.mem_univ _⟩
  have hcount : n * (n - 1) = n * (Npos + Nneg) := by
    have h1 : R.offDiag.card =
        ∑ d ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, (fiber d).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
        exact ⟨fun hx => ⟨x.1 + x.2, hmaps x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro d1 _ d2 _ hne
        change Disjoint (fiber d1) (fiber d2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [fiber, Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
    rw [Finset.offDiag_card, qrSet_card n hp hp4, erase_zero_eq_qrSet_union_neg n hp hp4,
      Finset.sum_union (qrSet_disjoint_neg n hp hp4),
      Finset.sum_image (fun a _ b _ h => neg_injective h)] at h1
    have hpos_sum : (∑ d ∈ R, (fiber d).card) = n * Npos := by
      have : ∀ d ∈ R, (fiber d).card = Npos := fun d hd => hfiber_card d hd 1 h1mem
      rw [Finset.sum_congr rfl this, Finset.sum_const, qrSet_card n hp hp4, smul_eq_mul]
    have hneg_sum : (∑ d ∈ R, (fiber (-d)).card) = n * Nneg := by
      have : ∀ d ∈ R, (fiber (-d)).card = Nneg := fun d hd => hfiber_neg_card d hd 1 h1mem
      rw [Finset.sum_congr rfl this, Finset.sum_const, qrSet_card n hp hp4, smul_eq_mul]
    rw [hpos_sum, hneg_sum] at h1
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    linarith
  have hNsum : Npos + Nneg = 2 * (q n - 1) := by
    have hn0 : 0 < n := by omega
    have h1 := Nat.eq_of_mul_eq_mul_left hn0 hcount
    have h2q := two_mul_q n hp4
    have hq2 := q_ge_two n hn hp4
    omega
  have hprod_offDiag :
      (∏ u ∈ R, ∏ v ∈ R.erase u, ‖1 - ζz n (u + v)‖) =
        ∏ x ∈ R.offDiag, ‖1 - ζz n (x.1 + x.2)‖ := by
    have h1 : ∀ u ∈ R,
        (∏ v ∈ R.erase u, ‖1 - ζz n (u + v)‖) =
          ∏ v ∈ R, if u ≠ v then ‖1 - ζz n (u + v)‖ else 1 := by
      intro u _
      rw [← Finset.prod_filter]
      congr 1; ext v; simp [eq_comm, and_comm]
    rw [Finset.prod_congr rfl h1, ← Finset.prod_product', ← Finset.prod_filter]
    congr 1; ext x; simp [Finset.mem_offDiag, Finset.mem_product, and_assoc]
  rw [hprod_offDiag]
  have hgroup :
      (∏ x ∈ R.offDiag, ‖1 - ζz n (x.1 + x.2)‖) =
        ∏ d ∈ (Finset.univ : Finset (ZMod (p n))).erase 0, ‖1 - ζz n d‖ ^ (fiber d).card := by
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun d _ => ?_
    calc
      ∏ x ∈ fiber d, ‖1 - ζz n (x.1 + x.2)‖
        = ∏ _x ∈ fiber d, ‖1 - ζz n d‖ :=
          Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = ‖1 - ζz n d‖ ^ (fiber d).card := Finset.prod_const _
  rw [hgroup, erase_zero_eq_qrSet_union_neg n hp hp4,
    Finset.prod_union (qrSet_disjoint_neg n hp hp4),
    Finset.prod_image (fun a _ b _ h => neg_injective h),
    ← Finset.prod_mul_distrib]
  have hcomb : ∀ d ∈ R,
      ‖1 - ζz n d‖ ^ (fiber d).card * ‖1 - ζz n (-d)‖ ^ (fiber (-d)).card =
        ‖1 - ζz n d‖ ^ (2 * (q n - 1)) := by
    intro d hd
    rw [norm_one_sub_ζz_neg n hp d, ← pow_add,
      hfiber_card d hd 1 h1mem, hfiber_neg_card d hd 1 h1mem, hNsum]
  rw [Finset.prod_congr rfl hcomb, Finset.prod_pow, pow_mul, prod_norm_qrSet_sq n hp hp4]

private noncomputable def P_all (n : ℕ) : ℂ :=
  ∏ p ∈ pairs (n + 1), (aNode n p.1 + aNode n p.2) * (1 - aNode n p.1 * aNode n p.2)

private lemma norm_P_all_sq (hn : 1 < n) (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    ‖P_all n‖ ^ 2 = (p n : ℝ) ^ q n := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  rw [P_all, ← prod_Ioi_eq_prod_pairs (fun i j => (aNode n i + aNode n j) * (1 - aNode n i * aNode n j)), Fin.prod_univ_succ, norm_mul, mul_pow]
  have hP0 :
      ‖∏ j ∈ Finset.Ioi (0 : Fin (n + 1)),
        (aNode n 0 + aNode n j) * (1 - aNode n 0 * aNode n j)‖ ^ 2 = (p n : ℝ) := by
    have hIoi0 : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_zero]
      exact ⟨fun hk => ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩,
        fun ⟨j, hj⟩ => by rw [← hj]; simp⟩
    rw [hIoi0, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)]
    have hterm : ∀ j : Fin n,
        (aNode n 0 + aNode n j.succ) * (1 - aNode n 0 * aNode n j.succ) =
          1 - ζz n ((2 * (j.val + 1) : ℕ) : ZMod (p n)) := by
      intro j
      rw [aNode_zero, one_mul,
        show (1 + aNode n j.succ) * (1 - aNode n j.succ) = 1 - aNode n j.succ ^ 2 by ring,
        aNode_sq n hp, xNode, Fin.val_succ, ζz]
      rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
    simp_rw [hterm, norm_prod]
    let S_even : Finset (ZMod (p n)) :=
      Finset.univ.image fun j : Fin n => ((2 * (j.val + 1) : ℕ) : ZMod (p n))
    let S_odd : Finset (ZMod (p n)) :=
      Finset.univ.image fun j : Fin n => - ((2 * (j.val + 1) : ℕ) : ZMod (p n))
    have hinj_even : Function.Injective (fun j : Fin n => ((2 * (j.val + 1) : ℕ) : ZMod (p n))) := by
      intro a b h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega),
        ZMod.val_natCast_of_lt (by dsimp [p]; omega)] at this
      exact Fin.ext (by omega)
    have hdisj : Disjoint S_even S_odd := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S_even, S_odd, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
      rcases hu1 with ⟨a, rfl⟩
      rcases hu2 with ⟨b, hb⟩
      have hval := congrArg ZMod.val hb
      have hval1 : ((2 * (a.val + 1) : ℕ) : ZMod (p n)).val = 2 * (a.val + 1) :=
        ZMod.val_natCast_of_lt (by dsimp [p]; omega)
      have hval2 : (- ((2 * (b.val + 1) : ℕ) : ZMod (p n))).val = p n - 2 * (b.val + 1) := by
        have hpos : ((2 * (b.val + 1) : ℕ) : ZMod (p n)) ≠ 0 := by
          intro hz; rw [ZMod.natCast_eq_zero_iff] at hz
          have := Nat.le_of_dvd (by omega) hz; dsimp [p] at this; omega
        rw [ZMod.neg_val, if_neg hpos, ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
      rw [hval1, hval2] at hval
      dsimp [p] at hval; omega
    have hunion : (Finset.univ : Finset (ZMod (p n))).erase 0 = S_even ∪ S_odd := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        S_even, S_odd, Finset.mem_image, true_and]
      constructor
      · intro hu
        have hpos : 0 < u.val := Nat.pos_of_ne_zero fun hv => hu ((ZMod.val_eq_zero u).mp hv)
        have hlt : u.val < p n := u.val_lt
        by_cases hev : u.val % 2 = 0
        · left
          refine ⟨⟨u.val / 2 - 1, by dsimp [p] at hlt; omega⟩, ?_⟩
          have : 2 * (u.val / 2 - 1 + 1) = u.val := by omega
          rw [this, ZMod.natCast_zmod_val]
        · right
          refine ⟨⟨(p n - u.val) / 2 - 1, by dsimp [p] at hlt ⊢; omega⟩, ?_⟩
          have h1 : 2 * ((p n - u.val) / 2 - 1 + 1) = p n - u.val := by dsimp [p] at hlt ⊢; omega
          rw [h1]
          have hadd : ((p n - u.val : ℕ) : ZMod (p n)) + u = 0 := by
            calc
              ((p n - u.val : ℕ) : ZMod (p n)) + u
                = ((p n - u.val : ℕ) : ZMod (p n)) + (u.val : ZMod (p n)) := by
                  rw [ZMod.natCast_zmod_val]
              _ = ((p n - u.val + u.val : ℕ) : ZMod (p n)) := (Nat.cast_add _ _).symm
              _ = (p n : ZMod (p n)) := by rw [Nat.sub_add_cancel hlt.le]
              _ = 0 := ZMod.natCast_self (p n)
          rw [eq_neg_of_add_eq_zero_left hadd, neg_neg]
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · intro h; rw [ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
        · intro h; rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
    have hprod_even :
        (∏ j : Fin n, ‖1 - ζz n ((2 * (j.val + 1) : ℕ) : ZMod (p n))‖) =
          ∏ u ∈ S_even, ‖1 - ζz n u‖ := by
      rw [Finset.prod_image (fun a _ b _ h => hinj_even h)]
    have hprod_odd :
        (∏ u ∈ S_odd, ‖1 - ζz n u‖) = ∏ u ∈ S_even, ‖1 - ζz n u‖ := by
      rw [Finset.prod_image (fun a _ b _ h => hinj_even (neg_inj.mp h)),
        Finset.prod_image (fun a _ b _ h => hinj_even h)]
      refine Finset.prod_congr rfl fun j _ => norm_one_sub_ζz_neg n hp _
    calc
      (∏ j : Fin n, ‖1 - ζz n ((2 * (j.val + 1) : ℕ) : ZMod (p n))‖) ^ 2
        = (∏ u ∈ S_even, ‖1 - ζz n u‖) * (∏ u ∈ S_odd, ‖1 - ζz n u‖) := by
          rw [hprod_even, sq, hprod_odd]
      _ = ∏ u ∈ S_even ∪ S_odd, ‖1 - ζz n u‖ := (Finset.prod_union hdisj).symm
      _ = (p n : ℝ) := by rw [← hunion, prod_norm_one_sub_ζz_eq_p n hp]
  have hP1 :
      ‖∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ,
        (aNode n i.succ + aNode n j) * (1 - aNode n i.succ * aNode n j)‖ ^ 2 =
        (p n : ℝ) ^ (q n - 1) := by
    have hshift :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ,
          (aNode n i.succ + aNode n j) * (1 - aNode n i.succ * aNode n j)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (aNode' n i + aNode' n j) * (1 - aNode' n i * aNode' n j) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIoi : Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_image, Fin.lt_def, Fin.val_succ, Fin.ext_iff]
        exact ⟨fun hk => ⟨⟨k.val - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩,
          fun ⟨j, hj, hk⟩ => by omega⟩
      rw [hIoi, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)]
      rfl
    rw [hshift, prod_Ioi_eq_prod_pairs, norm_prod]
    have hsq_offDiag :
        (∏ x ∈ pairs n, ‖(aNode' n x.1 + aNode' n x.2) * (1 - aNode' n x.1 * aNode' n x.2)‖) ^ 2 =
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            ‖(aNode' n i + aNode' n j) * (1 - aNode' n i * aNode' n j)‖ := by
      rw [prod_erase_eq_prod_offDiag, prod_offDiag_eq_pairs_mul_swap, sq]
      congr 1
      refine Finset.prod_congr rfl fun x _ => ?_
      simp only [Prod.fst_swap, Prod.snd_swap]; ring_nf
    rw [hsq_offDiag]
    let ρ : Fin n → ZMod (p n) := fun i =>
      if jacobiSym ((i.val + 1 : ℕ) : ℤ) (p n) = 1
      then ((i.val + 1 : ℕ) : ZMod (p n))
      else - ((i.val + 1 : ℕ) : ZMod (p n))
    have hρ_mem : ∀ i : Fin n, ρ i ∈ qrSet n := by
      intro i
      rw [mem_qrSet_iff n hp]
      have hne : ((i.val + 1 : ℕ) : ZMod (p n)) ≠ 0 := fun h => by
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
      have hndvd : ¬ ((p n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := fun hd => by
        have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
      by_cases h1 : jacobiSym ((i.val + 1 : ℕ) : ℤ) (p n) = 1
      · simp only [ρ, if_pos h1]
        refine ⟨hne, ?_⟩
        rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega)]; exact h1
      · simp only [ρ, if_neg h1]
        refine ⟨neg_ne_zero.mpr hne, ?_⟩
        have hneg := (jacobiSym_eq_one_or_neg_one n hp _ hndvd).resolve_left h1
        have hcast : ((- ((i.val + 1 : ℕ) : ℤ) : ℤ) : ZMod (p n)) =
            - ((i.val + 1 : ℕ) : ZMod (p n)) := by push_cast; rfl
        have hχ := χ_zmod_eq n hp (- ((i.val + 1 : ℕ) : ℤ))
        rw [hcast, χ_neg n hp4] at hχ
        simp only [χ, ← Int.cast_neg, Int.cast_inj] at hχ
        rw [hχ, hneg]; omega
    have hρ_inj : Function.Injective ρ := by
      intro i j hij
      have hcase : ∀ a b : Fin n,
          ((a.val + 1 : ℕ) : ZMod (p n)) ≠ - ((b.val + 1 : ℕ) : ZMod (p n)) := by
        intro a b h
        have h0 : ((a.val + 1 + (b.val + 1) : ℕ) : ZMod (p n)) = 0 := by
          rw [Nat.cast_add, h, neg_add_cancel]
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd (by omega) h0; dsimp [p] at this; omega
      have hval_inj : ∀ a b : Fin n,
          ((a.val + 1 : ℕ) : ZMod (p n)) = ((b.val + 1 : ℕ) : ZMod (p n)) → a = b := by
        intro a b h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega),
          ZMod.val_natCast_of_lt (by dsimp [p]; omega)] at this
        exact Fin.ext (by omega)
      simp only [ρ] at hij
      split_ifs at hij with hi hj hj
      · exact hval_inj i j hij
      · exact (hcase i j hij).elim
      · exact (hcase j i hij.symm).elim
      · exact hval_inj i j (neg_inj.mp hij)
    have hρ_surj : ∀ r ∈ qrSet n, ∃ i : Fin n, ρ i = r := by
      intro r hr
      rw [mem_qrSet_iff n hp] at hr
      have hpos : 0 < r.val := Nat.pos_of_ne_zero fun hv => hr.1 ((ZMod.val_eq_zero r).mp hv)
      have hlt := r.val_lt
      by_cases hle : r.val ≤ n
      · refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
        have h1 : r.val - 1 + 1 = r.val := by omega
        simp only [ρ, h1, hr.2, if_true, ZMod.natCast_zmod_val]
      · refine ⟨⟨p n - r.val - 1, by dsimp [p] at hlt ⊢; omega⟩, ?_⟩
        have h1 : p n - r.val - 1 + 1 = p n - r.val := by dsimp [p] at hlt ⊢; omega
        have hcast : ((p n - r.val : ℕ) : ZMod (p n)) = -r := by
          have hadd : ((p n - r.val : ℕ) : ZMod (p n)) + r = 0 := by
            calc
              ((p n - r.val : ℕ) : ZMod (p n)) + r
                = ((p n - r.val : ℕ) : ZMod (p n)) + (r.val : ZMod (p n)) := by
                  rw [ZMod.natCast_zmod_val]
              _ = ((p n - r.val + r.val : ℕ) : ZMod (p n)) := (Nat.cast_add _ _).symm
              _ = (p n : ZMod (p n)) := by rw [Nat.sub_add_cancel hlt.le]
              _ = 0 := ZMod.natCast_self (p n)
          exact eq_neg_of_add_eq_zero_left hadd
        have hneg_ne1 : jacobiSym ((p n - r.val : ℕ) : ℤ) (p n) ≠ 1 := by
          have hχ := χ_zmod_eq n hp (-(r.val : ℤ))
          have hcast2 : ((-(r.val : ℤ) : ℤ) : ZMod (p n)) = -r := by simp
          rw [hcast2, χ_neg n hp4] at hχ
          have hv : (-r).val = p n - r.val := by
            rw [ZMod.neg_val, if_neg hr.1]
          rw [hv] at hχ
          simp only [χ, ← Int.cast_neg, Int.cast_inj] at hχ
          rw [hr.2] at hχ; omega
        simp only [ρ, h1, if_neg hneg_ne1, hcast, neg_neg]
    have hnorm_id : ∀ i j : Fin n,
        ‖(aNode' n i + aNode' n j) * (1 - aNode' n i * aNode' n j)‖ =
          ‖1 + ζz n (ρ j - ρ i)‖ * ‖1 - ζz n (ρ i + ρ j)‖ := by
      intro i j
      have hndvd_i : ¬ ((p n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := fun hd => by
        have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
      have hndvd_j : ¬ ((p n : ℤ) ∣ ((j.val + 1 : ℕ) : ℤ)) := fun hd => by
        have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
      have ha_eq : ∀ k : Fin n,
          (jacobiSym ((k.val + 1 : ℕ) : ℤ) (p n) = 1 → aNode' n k = ζz n (ρ k)) ∧
          (jacobiSym ((k.val + 1 : ℕ) : ℤ) (p n) = -1 → aNode' n k = - ζz n (- ρ k)) := by
        intro k
        constructor
        · intro hk
          simp only [aNode', aNode, Fin.val_succ, Nat.succ_ne_zero, if_false, χ, hk,
            Int.cast_one, one_mul, ρ, if_pos hk, ζz]
          rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
        · intro hk
          have hk' : jacobiSym ((k.val + 1 : ℕ) : ℤ) (p n) ≠ 1 := by omega
          simp only [aNode', aNode, Fin.val_succ, Nat.succ_ne_zero, if_false, χ, hk,
            Int.cast_neg, Int.cast_one, neg_mul, one_mul, ρ, if_neg hk', neg_neg, ζz]
          rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
      rw [norm_mul]
      rcases jacobiSym_eq_one_or_neg_one n hp _ hndvd_i with hi | hi <;>
      rcases jacobiSym_eq_one_or_neg_one n hp _ hndvd_j with hj | hj
      · rw [(ha_eq i).1 hi, (ha_eq j).1 hj]
        have h1 : ζz n (ρ i) + ζz n (ρ j) = ζz n (ρ i) * (1 + ζz n (ρ j - ρ i)) := by
          rw [mul_add, mul_one, ← ζz_add n hp, add_sub_cancel]
        rw [h1, norm_mul, ζz_norm, one_mul, ← ζz_add n hp]
      · rw [(ha_eq i).1 hi, (ha_eq j).2 hj]
        have h1 : ζz n (ρ i) + - ζz n (- ρ j) = - ζz n (- ρ j) * (1 - ζz n (ρ i + ρ j)) := by
          rw [mul_sub, mul_one, neg_mul, ← ζz_add n hp]
          have : -ρ j + (ρ i + ρ j) = ρ i := by ring
          rw [this]; ring
        have h2 : 1 - ζz n (ρ i) * (- ζz n (- ρ j)) = 1 + ζz n (-(ρ j - ρ i)) := by
          rw [mul_neg, sub_neg_eq_add, ← ζz_add n hp]; congr 2; ring
        rw [h1, h2, norm_mul, norm_neg, ζz_norm, one_mul, norm_one_add_ζz_neg n hp, mul_comm]
      · rw [(ha_eq i).2 hi, (ha_eq j).1 hj]
        have h1 : - ζz n (- ρ i) + ζz n (ρ j) = - ζz n (- ρ i) * (1 - ζz n (ρ i + ρ j)) := by
          rw [mul_sub, mul_one, neg_mul, ← ζz_add n hp]
          have : -ρ i + (ρ i + ρ j) = ρ j := by ring
          rw [this]; ring
        have h2 : 1 - (- ζz n (- ρ i)) * ζz n (ρ j) = 1 + ζz n (ρ j - ρ i) := by
          rw [neg_mul, sub_neg_eq_add, ← ζz_add n hp]; congr 2; ring
        rw [h1, h2, norm_mul, norm_neg, ζz_norm, one_mul, mul_comm]
      · rw [(ha_eq i).2 hi, (ha_eq j).2 hj]
        have h1 : - ζz n (- ρ i) + - ζz n (- ρ j) =
            - ζz n (- ρ j) * (1 + ζz n (ρ j - ρ i)) := by
          rw [mul_add, mul_one, neg_mul, ← ζz_add n hp]
          have : -ρ j + (ρ j - ρ i) = -ρ i := by ring
          rw [this]; ring
        have h2 : 1 - (- ζz n (- ρ i)) * (- ζz n (- ρ j)) = 1 - ζz n (-(ρ i + ρ j)) := by
          rw [neg_mul_neg, ← ζz_add n hp]; congr 2; ring
        rw [h1, h2, norm_mul, norm_neg, ζz_norm, one_mul, norm_one_sub_ζz_neg n hp]
    have hbij_qr :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          ‖(aNode' n i + aNode' n j) * (1 - aNode' n i * aNode' n j)‖) =
        (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 + ζz n (v - u)‖) *
        (∏ u ∈ qrSet n, ∏ v ∈ (qrSet n).erase u, ‖1 - ζz n (u + v)‖) := by
      simp_rw [hnorm_id, Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_bij (fun i _ => ρ i) (fun i _ => hρ_mem i)
          (fun a _ b _ h => hρ_inj h) (fun r hr => by
            rcases hρ_surj r hr with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩) ?_
        intro i _
        refine Finset.prod_bij (fun j _ => ρ j) ?_ (fun a _ b _ h => hρ_inj h) ?_ (fun _ _ => rfl)
        · intro j hj
          rw [Finset.mem_erase] at hj ⊢
          exact ⟨fun h => hj.1 (hρ_inj h), hρ_mem j⟩
        · intro v hv
          rw [Finset.mem_erase] at hv
          rcases hρ_surj v hv.2 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hv.1 (congrArg ρ h), Finset.mem_univ _⟩, rfl⟩
      · refine Finset.prod_bij (fun i _ => ρ i) (fun i _ => hρ_mem i)
          (fun a _ b _ h => hρ_inj h) (fun r hr => by
            rcases hρ_surj r hr with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ _, rfl⟩) ?_
        intro i _
        refine Finset.prod_bij (fun j _ => ρ j) ?_ (fun a _ b _ h => hρ_inj h) ?_ (fun _ _ => rfl)
        · intro j hj
          rw [Finset.mem_erase] at hj ⊢
          exact ⟨fun h => hj.1 (hρ_inj h), hρ_mem j⟩
        · intro v hv
          rw [Finset.mem_erase] at hv
          rcases hρ_surj v hv.2 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hv.1 (congrArg ρ h), Finset.mem_univ _⟩, rfl⟩
    rw [hbij_qr, prod_one_add_diff_qrSet n hn hp hp4, prod_one_sub_sum_qrSet n hn hp hp4, one_mul]
  rw [hP0, hP1, ← pow_succ', Nat.sub_add_cancel (by have := q_ge_two n hn hp4; omega)]

private lemma det_Cmat_eq_one (hn : 1 < n) (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (Cmat n).det = 1 := by
  have h2q := two_mul_q n hp4
  have hVdet : (Vmat n).det =
      ∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) * (aNode n x.1 + aNode n x.2) := by
    rw [Vmat, Matrix.det_vandermonde, prod_Ioi_eq_prod_pairs]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← aNode_sq n hp x.2, ← aNode_sq n hp x.1]; ring
  have hVne : (Vmat n).det ≠ 0 := by
    rw [Vmat, Matrix.det_vandermonde, prod_Ioi_eq_prod_pairs]
    refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    exact sub_ne_zero.mpr fun h => ne_of_gt hlt (xNode_inj n hp h)
  have hcard_pairs : (pairs (n + 1)).card = n * q n := by
    have h := two_mul_card_pairs (n + 1)
    simp only [Nat.add_sub_cancel] at h
    have : (n + 1) * n = 2 * (n * q n) := by nlinarith
    omega
  have hDdet_sq : (Dmat n).det ^ 2 = ((Vmat n).det ^ 4)⁻¹ := by
    rw [Dmat, Matrix.det_diagonal, Finset.prod_inv_distrib, inv_pow]
    congr 1
    have hprod_gp : (∏ i : Fin (n + 1), gp n i) = (-1 : ℂ) ^ (n * q n) * (Vmat n).det ^ 2 := by
      simp only [gp, prod_erase_eq_prod_offDiag, prod_offDiag_eq_pairs_mul_swap]
      have hneg :
          (∏ x ∈ pairs (n + 1), (xNode n x.1 - xNode n x.2)) =
            (-1 : ℂ) ^ (n * q n) * ∏ x ∈ pairs (n + 1), (xNode n x.2 - xNode n x.1) := by
        have h1 : ∀ x : Fin (n + 1) × Fin (n + 1),
            xNode n x.1 - xNode n x.2 = (-1 : ℂ) * (xNode n x.2 - xNode n x.1) := fun x => by ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hcard_pairs]
      rw [hneg]
      simp only [Prod.fst_swap, Prod.snd_swap, Vmat, Matrix.det_vandermonde, prod_Ioi_eq_prod_pairs]
      ring
    rw [hprod_gp, mul_pow, ← pow_mul, show n * q n * 2 = 2 * (n * q n) by ring,
      pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  have hKdet : (Kmat n).det =
      (∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2)) ^ 2 := by
    let e : Fin (n + 1) ≃ Fin (2 * q n) := finCongr h2q.symm
    have h1 : (Kmat n).det = (kMat (aNode n ∘ e.symm)).det := by
      rw [← Matrix.det_submatrix_equiv_self e.symm (Kmat n)]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Kmat, kMat, Matrix.of_apply, Function.comp_apply]
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg (fun h => hij (e.symm.injective h)), if_neg hij]
    rw [h1, det_kMat_even (q n) (aNode n ∘ e.symm)
      ((aNode_inj n hp).comp e.symm.injective)
      (fun i j hij => one_sub_aNode_mul_ne_zero n hp fun ⟨h0, h1⟩ => by
        have : e.symm i = e.symm j := Fin.ext (by omega)
        exact hij (e.symm.injective this))]
    congr 1
    rw [prod_Ioi_eq_prod_pairs]
    refine Finset.prod_bij (fun x _ => (e.symm x.1, e.symm x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx ⊢
      exact hx
    · intro x1 _ x2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
    · intro y hy
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hy
      refine ⟨(e y.1, e y.2), ?_, by simp⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact hy
    · intro x _; rfl
  have hP_ne : P_all n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
    have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
    have hne : x.1 ≠ x.2 := ne_of_lt hlt
    have hnot00 : ¬ (x.1.val = 0 ∧ x.2.val = 0) := fun ⟨h0, h1⟩ => hne (Fin.ext (by omega))
    have hadd : aNode n x.1 + aNode n x.2 ≠ 0 := by
      intro h
      have hsq : xNode n x.1 = xNode n x.2 := by
        rw [← aNode_sq n hp x.1, ← aNode_sq n hp x.2, show aNode n x.1 = - aNode n x.2 by
          linear_combination h, neg_sq]
      exact hne (xNode_inj n hp hsq)
    exact mul_ne_zero hadd (one_sub_aNode_mul_ne_zero n hp hnot00)
  have hVDK : (Vmat n).det ^ 2 * (Dmat n).det ^ 2 * (Kmat n).det = (P_all n ^ 2)⁻¹ := by
    rw [hDdet_sq, hKdet]
    have hcancel : (Vmat n).det ^ 2 * ((Vmat n).det ^ 4)⁻¹ = ((Vmat n).det ^ 2)⁻¹ := by
      field_simp [hVne]
    rw [hcancel]
    have hratio :
        (∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2)) *
          P_all n = (Vmat n).det := by
      rw [P_all, hVdet, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2
      have h1m := one_sub_aNode_mul_ne_zero n hp (fun ⟨h0, h1⟩ => ne_of_lt hlt (Fin.ext (h0.trans h1.symm)))
      calc
        (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2) *
            ((aNode n x.1 + aNode n x.2) * (1 - aNode n x.1 * aNode n x.2))
          = ((aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2) *
              (1 - aNode n x.1 * aNode n x.2)) * (aNode n x.1 + aNode n x.2) := by ring
        _ = (aNode n x.2 - aNode n x.1) * (aNode n x.1 + aNode n x.2) := by
            rw [div_mul_cancel₀ _ h1m]
    have hsq :
        (∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2)) ^ 2 *
          P_all n ^ 2 = (Vmat n).det ^ 2 := by
      rw [← mul_pow, hratio]
    apply mul_right_cancel₀ (pow_ne_zero 2 hP_ne)
    apply mul_left_cancel₀ (pow_ne_zero 2 hVne)
    calc
      (Vmat n).det ^ 2 * (((Vmat n).det ^ 2)⁻¹ *
          (∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2)) ^ 2 *
          P_all n ^ 2)
        = ((Vmat n).det ^ 2 * ((Vmat n).det ^ 2)⁻¹) *
            ((∏ x ∈ pairs (n + 1), (aNode n x.2 - aNode n x.1) / (1 - aNode n x.1 * aNode n x.2)) ^ 2 *
              P_all n ^ 2) := by ring
      _ = (Vmat n).det ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hVne), one_mul, hsq]
      _ = (Vmat n).det ^ 2 * ((P_all n ^ 2)⁻¹ * P_all n ^ 2) := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hP_ne), mul_one]
  have hPconj : starRingEnd ℂ (P_all n) = (-1 : ℂ) ^ (n * q n) * P_all n * (Δ n ^ (2 * n))⁻¹ := by
    rw [P_all, map_prod]
    have hterm : ∀ x ∈ pairs (n + 1),
        starRingEnd ℂ ((aNode n x.1 + aNode n x.2) * (1 - aNode n x.1 * aNode n x.2)) =
          (-1 : ℂ) * ((aNode n x.1 + aNode n x.2) * (1 - aNode n x.1 * aNode n x.2)) *
            ((aNode n x.1 * aNode n x.2) ^ 2)⁻¹ := by
      intro x _
      simp only [map_mul, map_add, map_sub, map_one, aNode_conj n hp]
      have ha1 := aNode_ne_zero n hp x.1
      have ha2 := aNode_ne_zero n hp x.2
      field_simp [ha1, ha2]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard_pairs, Finset.prod_inv_distrib]
    congr 2
    have hprod_sq :
        (∏ x ∈ pairs (n + 1), (aNode n x.1 * aNode n x.2) ^ 2) = Δ n ^ (2 * n) := by
      have h1 : (∏ x ∈ pairs (n + 1), (aNode n x.1 * aNode n x.2) ^ 2) =
          ∏ x ∈ (Finset.univ : Finset (Fin (n + 1))).offDiag, (aNode n x.1 * aNode n x.2) := by
        rw [prod_offDiag_eq_pairs_mul_swap, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => by simp only [Prod.fst_swap, Prod.snd_swap]; ring
      rw [h1, ← prod_erase_eq_prod_offDiag (fun i j => aNode n i * aNode n j)]
      have hinner : ∀ i : Fin (n + 1),
          (∏ j ∈ Finset.univ.erase i, (aNode n i * aNode n j)) =
            aNode n i ^ (n - 1) * Δ n := by
        intro i
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        have hΔ : aNode n i * ∏ j ∈ Finset.univ.erase i, aNode n j = Δ n :=
          Finset.mul_prod_erase Finset.univ (aNode n) (Finset.mem_univ i)
        have hsplit : aNode n i ^ n = aNode n i ^ (n - 1) * aNode n i := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hsplit, mul_assoc, hΔ]
      simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      change Δ n ^ (n - 1) * Δ n ^ (n + 1) = Δ n ^ (2 * n)
      rw [← pow_add]
      congr 1; omega
    exact hprod_sq
  have hPsq : P_all n ^ 2 = (-1 : ℂ) ^ (n * q n) * Δ n ^ (2 * n) * (p n : ℂ) ^ q n := by
    have hmul : P_all n * starRingEnd ℂ (P_all n) = (p n : ℂ) ^ q n := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_P_all_sq n hn hp hp4]
      push_cast; rfl
    rw [hPconj] at hmul
    have hΔne := pow_ne_zero (2 * n) (Δ_ne_zero n hp)
    have hsign : (-1 : ℂ) ^ (n * q n) * (-1 : ℂ) ^ (n * q n) = 1 := by
      rw [← pow_add, show n * q n + n * q n = 2 * (n * q n) by ring, pow_mul, neg_one_sq, one_pow]
    calc
      P_all n ^ 2
        = ((-1 : ℂ) ^ (n * q n) * (-1 : ℂ) ^ (n * q n)) *
            (Δ n ^ (2 * n) * (Δ n ^ (2 * n))⁻¹) * P_all n ^ 2 := by
          rw [hsign, mul_inv_cancel₀ hΔne, one_mul, one_mul]
      _ = (-1 : ℂ) ^ (n * q n) * Δ n ^ (2 * n) *
            (P_all n * ((-1 : ℂ) ^ (n * q n) * P_all n * (Δ n ^ (2 * n))⁻¹)) := by ring
      _ = (-1 : ℂ) ^ (n * q n) * Δ n ^ (2 * n) * (p n : ℂ) ^ q n := by rw [hmul]
  rw [Cmat_eq_factorization n hp hp4, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hSdet : (Smat n).det = (Vmat n).det * (Dmat n).det * (Δ n)⁻¹ := by
    simp only [Smat, Matrix.det_mul, GinvMat, Matrix.det_diagonal, Finset.prod_inv_distrib, Δ]
  rw [hSdet, show ((Vmat n).det * (Dmat n).det * (Δ n)⁻¹) * (Kmat n).det *
      ((Vmat n).det * (Dmat n).det * (Δ n)⁻¹) =
      ((Vmat n).det ^ 2 * (Dmat n).det ^ 2 * (Kmat n).det) * ((Δ n) ^ 2)⁻¹ by ring,
    hVDK, lam_pow_n_add_one n hp hp4, hPsq]
  have hΔne := Δ_ne_zero n hp
  have hpne : (p n : ℂ) ^ q n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hsign_ne : (-1 : ℂ) ^ (n * q n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hΔpow : Δ n ^ (2 * (n + 1)) = Δ n ^ (2 * n) * Δ n ^ 2 := by
    rw [← pow_add, mul_add, mul_one]
  rw [hΔpow]
  field_simp [hΔne, hpne, hsign_ne]

-- Explicit vector w with K *ᵥ w = v_{-1} and corner entry of W = C⁻¹

private noncomputable def vPos (n : ℕ) (i : Fin (n + 1)) : ℂ := aNode n i

private noncomputable def vNeg (n : ℕ) (i : Fin (n + 1)) : ℂ := (aNode n i)⁻¹

private noncomputable def eVec (n : ℕ) (r : Fin (n + 1)) : Fin (n + 1) → ℂ :=
  fun i => if i = r then 1 else 0

private lemma Smat_mulVec_vPos (hp : (p n).Prime) :
    Smat n *ᵥ vPos n = eVec n ⟨n, by omega⟩ := by
  have hG : GinvMat n *ᵥ vPos n = fun _ => 1 := by
    ext i
    simp [GinvMat, Matrix.mulVec_diagonal, vPos, inv_mul_cancel₀ (aNode_ne_zero n hp i)]
  have hDG : Dmat n *ᵥ (GinvMat n *ᵥ vPos n) = fun i => (gp n i)⁻¹ := by
    rw [hG]; ext i; simp [Dmat, Matrix.mulVec_diagonal]
  rw [Smat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDG]
  ext r
  simp only [Vmat, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, eVec]
  have hV : ∀ i : Fin (n + 1), xNode n r ^ i.val = xNode n i ^ r.val := fun i => by
    simp only [xNode, ← pow_mul]; congr 1; ring
  simp_rw [hV, ← div_eq_mul_inv]
  have hL := lagrange_top_coeff (Nat.succ_pos n) (xNode n) (xNode_inj n hp)
    (Polynomial.X ^ r.val) (by simp [r.isLt])
  simp only [Nat.succ_sub_one, Polynomial.coeff_X_pow, Polynomial.eval_pow,
    Polynomial.eval_X] at hL
  simp only [gp]
  rw [← hL]
  by_cases hr : r = ⟨n, by omega⟩
  · subst hr; simp
  · have hr' : n ≠ r.val := fun h => hr (Fin.ext h.symm)
    simp [hr, hr']

private lemma Smat_mulVec_vNeg (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Smat n *ᵥ ((- Δ n ^ 2) • vNeg n) = eVec n 0 := by
  have hG : GinvMat n *ᵥ ((- Δ n ^ 2) • vNeg n) = fun i => (- Δ n ^ 2) * (xNode n i)⁻¹ := by
    ext i
    simp only [GinvMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, vNeg]
    rw [← aNode_sq n hp i, ← inv_pow]; ring
  have hDG : Dmat n *ᵥ (GinvMat n *ᵥ ((- Δ n ^ 2) • vNeg n)) =
      fun i => (gp n i)⁻¹ * (- Δ n ^ 2 * (xNode n i)⁻¹) := by
    rw [hG]; ext i; simp [Dmat, Matrix.mulVec_diagonal]
  rw [Smat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDG]
  ext r
  simp only [Vmat, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, eVec]
  have hV : ∀ i : Fin (n + 1), xNode n r ^ i.val = xNode n i ^ r.val := fun i => by
    simp only [xNode, ← pow_mul]; congr 1; ring
  simp_rw [hV]
  have hfactor :
      (∑ i : Fin (n + 1), xNode n i ^ r.val * ((gp n i)⁻¹ * (- Δ n ^ 2 * (xNode n i)⁻¹))) =
        (- Δ n ^ 2) * ∑ i : Fin (n + 1), (xNode n i ^ r.val * (xNode n i)⁻¹) / gp n i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfactor]
  by_cases hr : r = 0
  · subst hr
    simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte]
    have hL := lagrange_eval (xNode n) (xNode_inj n hp) 1 (by simp) 0
      (fun i h => xNode_ne_zero n i h.symm)
    simp only [Polynomial.eval_one, zero_sub] at hL
    have hg0 : (∏ k : Fin (n + 1), - xNode n k) = Δ n ^ 2 := by
      have h1 : ∀ k : Fin (n + 1), - xNode n k = (-1 : ℂ) * xNode n k := fun _ => by ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_xNode_eq n hp hp4, Δ_sq n hp hp4]
      have heven : Even (n + 1) := ⟨q n, by have := two_mul_q n hp4; omega⟩
      rw [Even.neg_one_pow heven, one_mul]
    rw [hg0] at hL
    have hsum_neg : (∑ i : Fin (n + 1), (xNode n i)⁻¹ / gp n i) = - (Δ n ^ 2)⁻¹ := by
      rw [← one_div, hL, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [gp]
      field_simp [gp_ne_zero n hp i, xNode_ne_zero n i]
    rw [hsum_neg, neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 (Δ_ne_zero n hp))]
  · rw [if_neg hr]
    have hrpos : 0 < r.val := Nat.pos_of_ne_zero fun h => hr (Fin.ext h)
    have hterm : ∀ i : Fin (n + 1),
        (xNode n i ^ r.val * (xNode n i)⁻¹) / gp n i = xNode n i ^ (r.val - 1) / gp n i := by
      intro i
      conv_lhs => rw [show r.val = (r.val - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ (xNode_ne_zero n i), mul_one]
    simp_rw [hterm]
    have hL := lagrange_top_coeff (Nat.succ_pos n) (xNode n) (xNode_inj n hp)
      (Polynomial.X ^ (r.val - 1)) (by rw [Polynomial.natDegree_X_pow]; omega)
    simp only [Nat.succ_sub_one, Polynomial.coeff_X_pow, Polynomial.eval_pow,
      Polynomial.eval_X] at hL
    simp only [gp]
    rw [← hL, if_neg (by omega), mul_zero]

private noncomputable def Mpoly (n : ℕ) : ℂ[X] :=
  ∏ k : Fin n, (Polynomial.X - Polynomial.C (aNode' n k))

private noncomputable def Qpoly (n : ℕ) : ℂ[X] :=
  ∏ k : Fin n, (1 - Polynomial.C (aNode' n k) * Polynomial.X)

private noncomputable def Qmonic (n : ℕ) : ℂ[X] :=
  ∏ k : Fin n, (Polynomial.X - Polynomial.C ((aNode' n k)⁻¹))

private noncomputable def wVecSucc (n : ℕ) (k : Fin n) : ℂ :=
  - (aNode' n k / Δ n) *
    ∏ m ∈ Finset.univ.erase k, (1 - aNode' n k * aNode' n m) / (aNode' n k - aNode' n m)

private noncomputable def wVec (n : ℕ) : Fin (n + 1) → ℂ :=
  Fin.cases (- ∑ k : Fin n, (aNode' n k)⁻¹ * wVecSucc n k) (wVecSucc n)

private lemma wVec_succ (k : Fin n) :
    wVec n k.succ = - (aNode' n k / Δ n) *
      ∏ m ∈ Finset.univ.erase k, (1 - aNode' n k * aNode' n m) / (aNode' n k - aNode' n m) := rfl

private lemma wVec_zero :
    wVec n 0 = - ∑ k : Fin n, (aNode' n k)⁻¹ * wVec n k.succ := rfl

private lemma prod_aNode'_eq_Δ : (∏ k : Fin n, aNode' n k) = Δ n := by
  rw [Δ, Fin.prod_univ_succ, aNode_zero, one_mul]; rfl

private lemma aNode'_inj (hp : (p n).Prime) : Function.Injective (aNode' n) :=
  (aNode_inj n hp).comp (Fin.succ_injective n)

private lemma aNode'_ne_zero (hp : (p n).Prime) (k : Fin n) : aNode' n k ≠ 0 :=
  aNode_ne_zero n hp k.succ

private lemma aNode'_ne_one (hp : (p n).Prime) (k : Fin n) : aNode' n k ≠ 1 := fun h =>
  xNode_mul_ne_one n hp (i := k.succ) (j := k.succ) (fun ⟨h0, _⟩ => Nat.succ_ne_zero k.val h0)
    (by rw [← aNode_sq n hp k.succ]; change aNode' n k ^ 2 * aNode' n k ^ 2 = 1; rw [h]; norm_num)

private lemma aNode'_ne_neg_one (hp : (p n).Prime) (k : Fin n) : aNode' n k ≠ -1 := fun h =>
  xNode_mul_ne_one n hp (i := k.succ) (j := k.succ) (fun ⟨h0, _⟩ => Nat.succ_ne_zero k.val h0)
    (by rw [← aNode_sq n hp k.succ]; change aNode' n k ^ 2 * aNode' n k ^ 2 = 1; rw [h]; norm_num)

private lemma Qpoly_eq_neg_Δ_mul_Qmonic (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Qpoly n = Polynomial.C (- Δ n) * Qmonic n := by
  simp only [Qpoly, Qmonic]
  have h1 : ∀ k : Fin n,
      1 - Polynomial.C (aNode' n k) * Polynomial.X =
        Polynomial.C (- aNode' n k) * (Polynomial.X - Polynomial.C ((aNode' n k)⁻¹)) := by
    intro k
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ (aNode'_ne_zero n hp k)]
    simp only [map_neg, map_one]
    ring
  simp_rw [h1, Finset.prod_mul_distrib, ← map_prod]
  have hprod : (∏ k : Fin n, - aNode' n k) = - Δ n := by
    have hneg : ∀ k : Fin n, - aNode' n k = (-1 : ℂ) * aNode' n k := fun _ => by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_aNode'_eq_Δ, Odd.neg_one_pow (Nat.odd_iff.mpr (n_odd n hp4))]
    ring
  rw [hprod]

private lemma Mpoly_deg : (Mpoly n).natDegree = n := by
  rw [Mpoly, Polynomial.natDegree_prod _ _ fun _ _ => Polynomial.X_sub_C_ne_zero _]
  simp

private lemma Mpoly_monic : (Mpoly n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma Qmonic_deg : (Qmonic n).natDegree = n := by
  rw [Qmonic, Polynomial.natDegree_prod _ _ fun _ _ => Polynomial.X_sub_C_ne_zero _]
  simp

private lemma Qmonic_monic : (Qmonic n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma Kmat_mulVec_wVec_succ (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) (r : Fin n) :
    (Kmat n *ᵥ wVec n) r.succ = (aNode' n r)⁻¹ := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hK0 : Kmat n r.succ 0 = 1 := by
    simp only [Kmat, kMat, Matrix.of_apply, if_neg (Fin.succ_ne_zero r), kEntry, aNode_zero, mul_one]
    exact div_self (sub_ne_zero.mpr (aNode'_ne_one n hp r).symm)
  have hKj : ∀ j : Fin n,
      Kmat n r.succ j.succ = (aNode' n j)⁻¹ -
        ((aNode' n j)⁻¹ - aNode' n j) / (1 - aNode' n r * aNode' n j) := by
    intro j
    have h1m : 1 - aNode' n r * aNode' n j ≠ 0 :=
      one_sub_aNode_mul_ne_zero n hp (i := r.succ) (j := j.succ)
        (fun ⟨h0, _⟩ => Nat.succ_ne_zero r.val h0)
    have haj := aNode'_ne_zero n hp j
    by_cases hrj : r = j
    · subst hrj
      simp only [Kmat, kMat, Matrix.of_apply, ↓reduceIte]
      apply mul_right_cancel₀ h1m
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ h1m]
      apply mul_left_cancel₀ haj
      have h1 : aNode' n r * ((aNode' n r)⁻¹ * (1 - aNode' n r * aNode' n r)) =
          1 - aNode' n r * aNode' n r := by
        rw [← mul_assoc, mul_inv_cancel₀ haj, one_mul]
      have h2 : aNode' n r * ((aNode' n r)⁻¹ - aNode' n r) = 1 - aNode' n r * aNode' n r := by
        rw [mul_sub, mul_inv_cancel₀ haj]
      rw [mul_zero, mul_sub, h1, h2, sub_self]
    · simp only [Kmat, kMat, Matrix.of_apply, if_neg (fun h => hrj (Fin.succ_injective _ h)),
        kEntry]
      change (aNode' n j - aNode' n r) / (1 - aNode' n r * aNode' n j) = _
      apply mul_right_cancel₀ h1m
      rw [div_mul_cancel₀ _ h1m, sub_mul, div_mul_cancel₀ _ h1m]
      apply mul_left_cancel₀ haj
      have h1 : aNode' n j * ((aNode' n j)⁻¹ * (1 - aNode' n r * aNode' n j)) =
          1 - aNode' n r * aNode' n j := by
        rw [← mul_assoc, mul_inv_cancel₀ haj, one_mul]
      have h2 : aNode' n j * ((aNode' n j)⁻¹ - aNode' n j) = 1 - aNode' n j * aNode' n j := by
        rw [mul_sub, mul_inv_cancel₀ haj]
      rw [mul_sub, mul_sub, h1, h2]; ring
  rw [hK0, one_mul, wVec_zero]
  simp_rw [hKj, sub_mul, Finset.sum_sub_distrib]
  have hsum_simp :
      - (∑ k : Fin n, (aNode' n k)⁻¹ * wVec n k.succ) +
        ((∑ x : Fin n, (aNode' n x)⁻¹ * wVec n x.succ) -
          ∑ x : Fin n, ((aNode' n x)⁻¹ - aNode' n x) / (1 - aNode' n r * aNode' n x) *
            wVec n x.succ) =
      - ∑ j : Fin n, ((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ /
          (1 - aNode' n r * aNode' n j) := by
    have hcongr :
        (∑ x : Fin n, ((aNode' n x)⁻¹ - aNode' n x) / (1 - aNode' n r * aNode' n x) * wVec n x.succ) =
          ∑ j : Fin n, ((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ /
            (1 - aNode' n r * aNode' n j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hcongr]; ring
  rw [hsum_simp]
  let y : Fin n → ℂ := fun k => (aNode' n k)⁻¹
  have hy : Function.Injective y := fun a b h => aNode'_inj n hp (inv_injective h)
  let F : ℂ[X] := Mpoly n - Qmonic n
  have hn_pos : 0 < n := by have := hp.two_le; dsimp [p] at this; omega
  have hFdeg : F.natDegree < n := by
    by_cases h0 : F = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hn_pos
    · have hle : F.natDegree ≤ n :=
        le_trans (Polynomial.natDegree_sub_le (Mpoly n) (Qmonic n))
          (max_le (Mpoly_deg n).le (Qmonic_deg n).le)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hMc : (Mpoly n).coeff n = 1 := by simpa [Polynomial.leadingCoeff, Mpoly_deg n] using (Mpoly_monic n).leadingCoeff
      have hQc : (Qmonic n).coeff n = 1 := by simpa [Polynomial.leadingCoeff, Qmonic_deg n] using (Qmonic_monic n).leadingCoeff
      have hlc : F.coeff n = 0 := by simp only [F, Polynomial.coeff_sub, hMc, hQc, sub_self]
      have hne : F.coeff n ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hne hlc
  have har_not : ∀ k : Fin n, aNode' n r ≠ y k := fun k h => by
    have h1 : aNode' n r * aNode' n k = 1 := by
      rw [h]; exact inv_mul_cancel₀ (aNode'_ne_zero n hp k)
    exact one_sub_aNode_mul_ne_zero n hp (i := r.succ) (j := k.succ)
      (fun ⟨h0, _⟩ => Nat.succ_ne_zero r.val h0)
      (by change 1 - aNode' n r * aNode' n k = 0; rw [h1, sub_self])
  have h0_not : ∀ k : Fin n, (0 : ℂ) ≠ y k := fun k h =>
    inv_ne_zero (aNode'_ne_zero n hp k) h.symm
  have hLr := lagrange_eval y hy F hFdeg (aNode' n r) har_not
  have hL0 := lagrange_eval y hy F hFdeg 0 h0_not
  have hMr : (Mpoly n).eval (aNode' n r) = 0 := by
    simp only [Mpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
  have hQr_ne : (∏ k : Fin n, (aNode' n r - y k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (har_not k)
  have hLHSr : F.eval (aNode' n r) / ∏ k : Fin n, (aNode' n r - y k) = -1 := by
    have hq : (Qmonic n).eval (aNode' n r) = ∏ k : Fin n, (aNode' n r - y k) := by
      simp [Qmonic, Polynomial.eval_prod, y]
    simp only [F, Polynomial.eval_sub, hMr, zero_sub, hq, neg_div, div_self hQr_ne]
  have hM0 : (Mpoly n).eval 0 = - Δ n := by
    simp only [Mpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    have h1 : ∀ k : Fin n, - aNode' n k = (-1 : ℂ) * aNode' n k := fun _ => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_aNode'_eq_Δ, Odd.neg_one_pow (Nat.odd_iff.mpr (n_odd n hp4))]
    ring
  have hQ0 : (∏ k : Fin n, (0 - y k)) = - (Δ n)⁻¹ := by
    have h1 : ∀ k : Fin n, 0 - y k = (-1 : ℂ) * (aNode' n k)⁻¹ := fun _ => by simp [y]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, prod_aNode'_eq_Δ, Odd.neg_one_pow (Nat.odd_iff.mpr (n_odd n hp4))]
    ring
  have hLHS0 : F.eval 0 / ∏ k : Fin n, (0 - y k) = Δ n ^ 2 - 1 := by
    have hq : (Qmonic n).eval 0 = ∏ k : Fin n, (0 - y k) := by
      simp [Qmonic, Polynomial.eval_prod, y]
    simp only [F, Polynomial.eval_sub, hM0, hq, hQ0]
    field_simp [Δ_ne_zero n hp]; ring
  have hdiff :
      - Δ n ^ 2 = ∑ j : Fin n,
        (F.eval (y j) / ∏ k ∈ Finset.univ.erase j, (y j - y k)) *
          (1 / (aNode' n r - y j) - 1 / (0 - y j)) := by
    have hsub := congrArg₂ (· - ·) hLr hL0
    rw [hLHSr, hLHS0, ← Finset.sum_sub_distrib] at hsub
    have h1 : (-1 : ℂ) - (Δ n ^ 2 - 1) = - Δ n ^ 2 := by ring
    rw [h1] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => by
      rw [div_mul_eq_div_div, div_mul_eq_div_div]; ring
  have hres : ∀ j : Fin n,
      F.eval (y j) / ∏ k ∈ Finset.univ.erase j, (y j - y k) =
        - Δ n ^ 2 * ((aNode' n j)⁻¹ - aNode' n j) * (aNode' n j)⁻¹ ^ 2 * wVec n j.succ := by
    intro j
    have hQj : (Qmonic n).eval (y j) = 0 := by
      simp only [Qmonic, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, y]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    have hFj : F.eval (y j) = (Mpoly n).eval (y j) := by
      simp [F, hQj]
    rw [hFj, Mpoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hnum_fac : ∀ k ∈ Finset.univ.erase j,
        y j - aNode' n k = (aNode' n j)⁻¹ * (1 - aNode' n j * aNode' n k) := by
      intro k _; simp only [y]; field_simp [aNode'_ne_zero n hp j]
    have hden_fac : ∀ k ∈ Finset.univ.erase j,
        y j - y k = (-1 : ℂ) * (aNode' n j)⁻¹ * (aNode' n k)⁻¹ * (aNode' n j - aNode' n k) := by
      intro k _; simp only [y]; field_simp [aNode'_ne_zero n hp j, aNode'_ne_zero n hp k]; ring
    rw [Finset.prod_congr rfl hnum_fac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_congr rfl hden_fac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.prod_inv_distrib]
    have hcard_e : (Finset.univ.erase j).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    have heven : Even (n - 1) := by
      have := n_odd n hp4; exact ⟨(n - 1) / 2, by omega⟩
    have hprod_a : (∏ k ∈ Finset.univ.erase j, aNode' n k) = Δ n * (aNode' n j)⁻¹ := by
      have hΔ : aNode' n j * ∏ k ∈ Finset.univ.erase j, aNode' n k = Δ n := by
        rw [← prod_aNode'_eq_Δ]
        exact Finset.mul_prod_erase Finset.univ (aNode' n) (Finset.mem_univ j)
      field_simp [aNode'_ne_zero n hp j]
      linear_combination hΔ
    rw [hcard_e, Even.neg_one_pow heven, one_mul, hprod_a, wVec_succ, Finset.prod_div_distrib]
    have hpden : (∏ k ∈ Finset.univ.erase j, (aNode' n j - aNode' n k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hk).1 (aNode'_inj n hp h.symm)
    simp only [y]
    field_simp [aNode'_ne_zero n hp j, Δ_ne_zero n hp, hpden]
  have hterm_diff : ∀ j : Fin n,
      (F.eval (y j) / ∏ k ∈ Finset.univ.erase j, (y j - y k)) *
          (1 / (aNode' n r - y j) - 1 / (0 - y j)) =
        aNode' n r * Δ n ^ 2 *
          (((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ / (1 - aNode' n r * aNode' n j)) := by
    intro j
    rw [hres j]
    have h1m : 1 - aNode' n r * aNode' n j ≠ 0 :=
      one_sub_aNode_mul_ne_zero n hp (i := r.succ) (j := j.succ)
        (fun ⟨h0, _⟩ => Nat.succ_ne_zero r.val h0)
    have haj := aNode'_ne_zero n hp j
    have hdiff_frac : 1 / (aNode' n r - y j) - 1 / (0 - y j) =
        - aNode' n r * aNode' n j ^ 2 / (1 - aNode' n r * aNode' n j) := by
      simp only [y]
      have harj : aNode' n r - (aNode' n j)⁻¹ ≠ 0 := sub_ne_zero.mpr (har_not j)
      have hterm1 : 1 / (aNode' n r - (aNode' n j)⁻¹) =
          - aNode' n j / (1 - aNode' n r * aNode' n j) := by
        rw [div_eq_div_iff harj h1m]
        apply mul_right_cancel₀ haj
        rw [one_mul, mul_sub, sub_mul, neg_mul, neg_mul, mul_inv_cancel₀ haj]
        ring
      have hterm2 : 1 / (0 - (aNode' n j)⁻¹) = - aNode' n j := by
        rw [zero_sub, div_neg, one_div, inv_inv]
      rw [hterm1, hterm2, sub_neg_eq_add]
      apply mul_right_cancel₀ h1m
      rw [add_mul, div_mul_cancel₀ _ h1m, div_mul_cancel₀ _ h1m]
      ring
    rw [hdiff_frac]
    have hinv_sq : (aNode' n j)⁻¹ ^ 2 * aNode' n j ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ haj, one_pow]
    calc
      -Δ n ^ 2 * ((aNode' n j)⁻¹ - aNode' n j) * (aNode' n j)⁻¹ ^ 2 * wVec n j.succ *
          (-aNode' n r * aNode' n j ^ 2 / (1 - aNode' n r * aNode' n j))
        = aNode' n r * Δ n ^ 2 * (((aNode' n j)⁻¹ ^ 2 * aNode' n j ^ 2) *
            (((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ / (1 - aNode' n r * aNode' n j))) := by
          ring
      _ = _ := by rw [hinv_sq, one_mul]
  simp_rw [hterm_diff, ← Finset.mul_sum] at hdiff
  have hne : aNode' n r * Δ n ^ 2 ≠ 0 :=
    mul_ne_zero (aNode'_ne_zero n hp r) (pow_ne_zero 2 (Δ_ne_zero n hp))
  apply mul_left_cancel₀ hne
  calc
    aNode' n r * Δ n ^ 2 *
        (- ∑ j : Fin n, ((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ /
            (1 - aNode' n r * aNode' n j))
      = - (aNode' n r * Δ n ^ 2 *
          ∑ j : Fin n, ((aNode' n j)⁻¹ - aNode' n j) * wVec n j.succ /
            (1 - aNode' n r * aNode' n j)) := by ring
    _ = - (- Δ n ^ 2) := by rw [← hdiff]
    _ = aNode' n r * Δ n ^ 2 * (aNode' n r)⁻¹ := by
        rw [neg_neg, mul_comm (aNode' n r) (Δ n ^ 2), mul_assoc,
          mul_inv_cancel₀ (aNode'_ne_zero n hp r), mul_one]

private lemma Kmat_mulVec_wVec_zero (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    (Kmat n *ᵥ wVec n) 0 = 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hK00 : Kmat n 0 0 = 0 := by simp [Kmat, kMat]
  have hK0j : ∀ j : Fin n, Kmat n 0 j.succ = -1 := by
    intro j
    simp only [Kmat, kMat, Matrix.of_apply, if_neg (Fin.succ_ne_zero j).symm, kEntry,
      aNode_zero, one_mul]
    have hne : 1 - aNode' n j ≠ 0 := sub_ne_zero.mpr (aNode'_ne_one n hp j).symm
    change (aNode' n j - 1) / (1 - aNode' n j) = -1
    field_simp [hne]; ring
  rw [hK00, zero_mul, zero_add]
  simp_rw [hK0j, neg_one_mul, Finset.sum_neg_distrib]
  -- Prove ∑ j : Fin n, wVec n j.succ = -1 via Lagrange top coeff of X * Qpoly on {1, -1, aNode'}
  let y : Fin (n + 2) → ℂ := fun t =>
    if h0 : t.val = 0 then 1
    else if h1 : t.val = 1 then -1
    else aNode' n ⟨t.val - 2, by omega⟩
  have hy : Function.Injective y := by
    intro t1 t2 h
    simp only [y] at h
    split_ifs at h with h10 h20 h21 h11 h20' h21' h20'' h21''
    · exact Fin.ext (by omega)
    · norm_num at h
    · exact (aNode'_ne_one n hp _ h.symm).elim
    · norm_num at h
    · exact Fin.ext (by omega)
    · exact (aNode'_ne_neg_one n hp _ h.symm).elim
    · exact (aNode'_ne_one n hp _ h).elim
    · exact (aNode'_ne_neg_one n hp _ h).elim
    · have h' := aNode'_inj n hp h
      exact Fin.ext (by have := congrArg Fin.val h'; simp at this; omega)
  have hXQ_deg : (Polynomial.X * Qpoly n).natDegree < n + 2 := by
    rw [Qpoly_eq_neg_Δ_mul_Qmonic n hp hp4]
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X)
      (q := Polynomial.C (- Δ n) * Qmonic n)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (- Δ n)) (q := Qmonic n)
    rw [Polynomial.natDegree_X] at h1
    rw [Polynomial.natDegree_C, Qmonic_deg] at h2
    omega
  have hXQ_coeff : (Polynomial.X * Qpoly n).coeff (n + 1) = - Δ n := by
    have hQc : (Qmonic n).coeff n = 1 := by simpa [Polynomial.leadingCoeff, Qmonic_deg n] using (Qmonic_monic n).leadingCoeff
    rw [Polynomial.coeff_X_mul, Qpoly_eq_neg_Δ_mul_Qmonic n hp hp4, Polynomial.coeff_C_mul,
      hQc, mul_one]
  have hL := lagrange_top_coeff (by omega : 0 < n + 2) y hy (Polynomial.X * Qpoly n) hXQ_deg
  simp only [show n + 2 - 1 = n + 1 by omega, hXQ_coeff] at hL
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hL
  have h0_term :
      (Polynomial.X * Qpoly n).eval (y 0) /
        (∏ k ∈ Finset.univ.erase (0 : Fin (n + 2)), (y 0 - y k)) = (1 : ℂ) / 2 := by
    have hy0 : y 0 = 1 := rfl
    have hnum : (Polynomial.X * Qpoly n).eval 1 = ∏ m : Fin n, (1 - aNode' n m) := by
      simp [Qpoly, Polynomial.eval_prod]
    have hden : (∏ k ∈ Finset.univ.erase (0 : Fin (n + 2)), (1 - y k)) =
        2 * ∏ m : Fin n, (1 - aNode' n m) := by
      have herase : Finset.univ.erase (0 : Fin (n + 2)) =
          insert ⟨1, by omega⟩
            (Finset.univ.image fun m : Fin n => (⟨m.val + 2, by omega⟩ : Fin (n + 2))) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_insert,
          Finset.mem_image, ne_eq, Fin.ext_iff]
        have h0v : (0 : Fin (n + 2)).val = 0 := rfl
        rw [h0v]
        constructor
        · intro hk
          by_cases hk1 : k.val = 1
          · exact Or.inl hk1
          · exact Or.inr ⟨⟨k.val - 2, by omega⟩, by dsimp; omega⟩
        · rintro (h | ⟨m, hm⟩) <;> (dsimp at *; omega)
      rw [herase, Finset.prod_insert (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
        rintro ⟨m, hm⟩; omega)]
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))]
      have hy1 : y ⟨1, by omega⟩ = -1 := by simp [y]
      rw [hy1, sub_neg_eq_add, one_add_one_eq_two]
      congr 1
    have hpne : (∏ m : Fin n, (1 - aNode' n m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ => sub_ne_zero.mpr (aNode'_ne_one n hp m).symm
    rw [hy0, hnum, hden]
    field_simp [hpne]
  have h1_term :
      (Polynomial.X * Qpoly n).eval (y (Fin.succ 0)) /
        (∏ k ∈ Finset.univ.erase (Fin.succ (0 : Fin (n + 1))), (y (Fin.succ 0) - y k)) =
        - (1 : ℂ) / 2 := by
    have hy1 : y (Fin.succ 0) = -1 := by simp [y]
    have hnum : (Polynomial.X * Qpoly n).eval (-1) = - ∏ m : Fin n, (1 + aNode' n m) := by
      simp [Qpoly, Polynomial.eval_prod]
    have hden : (∏ k ∈ Finset.univ.erase (Fin.succ (0 : Fin (n + 1))), (-1 - y k)) =
        2 * ∏ m : Fin n, (1 + aNode' n m) := by
      have herase : Finset.univ.erase (Fin.succ (0 : Fin (n + 1))) =
          insert (0 : Fin (n + 2))
            (Finset.univ.image fun m : Fin n => (⟨m.val + 2, by omega⟩ : Fin (n + 2))) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_insert,
          Finset.mem_image, ne_eq, Fin.ext_iff]
        have h0v : (0 : Fin (n + 2)).val = 0 := rfl
        have h1v : (Fin.succ (0 : Fin (n + 1))).val = 1 := rfl
        rw [h0v, h1v]
        constructor
        · intro hk
          by_cases hk0 : k.val = 0
          · exact Or.inl hk0
          · exact Or.inr ⟨⟨k.val - 2, by omega⟩, by dsimp; omega⟩
        · rintro (h | ⟨m, hm⟩) <;> (dsimp at *; omega)
      rw [herase, Finset.prod_insert (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
        rintro ⟨m, hm⟩; omega)]
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))]
      have hy0 : y 0 = 1 := rfl
      rw [hy0]
      have hterm : ∀ m : Fin n, -1 - y ⟨m.val + 2, by omega⟩ = (-1 : ℂ) * (1 + aNode' n m) := by
        intro m
        have hym : y ⟨m.val + 2, by omega⟩ = aNode' n m := by
          simp only [y, show m.val + 2 ≠ 0 by omega, show m.val + 2 ≠ 1 by omega,
            dite_false, Nat.add_sub_cancel]
        rw [hym]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Odd.neg_one_pow (Nat.odd_iff.mpr (n_odd n hp4))]
      ring
    have hpne : (∏ m : Fin n, (1 + aNode' n m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ => fun h =>
        aNode'_ne_neg_one n hp m (by linear_combination h)
    rw [hy1, hnum, hden]
    field_simp [hpne]
  have hk_term : ∀ k : Fin n,
      (Polynomial.X * Qpoly n).eval (y k.succ.succ) /
        (∏ m ∈ Finset.univ.erase k.succ.succ, (y k.succ.succ - y m)) =
        Δ n * wVec n k.succ := by
    intro k
    have hyk : y k.succ.succ = aNode' n k := by
      simp only [y, Fin.val_succ, show k.val + 1 + 1 ≠ 0 by omega,
        show k.val + 1 + 1 ≠ 1 by omega, dite_false]
      congr 1
    have hnum : (Polynomial.X * Qpoly n).eval (aNode' n k) =
        aNode' n k * (1 - aNode' n k ^ 2) *
          ∏ m ∈ Finset.univ.erase k, (1 - aNode' n k * aNode' n m) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Qpoly, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hcomm : ∀ m ∈ Finset.univ.erase k,
          1 - aNode' n m * aNode' n k = 1 - aNode' n k * aNode' n m := fun _ _ => by ring
      rw [Finset.prod_congr rfl hcomm]; ring
    have hden : (∏ m ∈ Finset.univ.erase k.succ.succ, (aNode' n k - y m)) =
        - (1 - aNode' n k ^ 2) * ∏ m ∈ Finset.univ.erase k, (aNode' n k - aNode' n m) := by
      have herase : Finset.univ.erase k.succ.succ =
          insert (0 : Fin (n + 2))
            (insert (⟨1, by omega⟩ : Fin (n + 2))
              ((Finset.univ.erase k).image fun m : Fin n => m.succ.succ)) := by
        ext t
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_image, ne_eq, Fin.ext_iff]
        have h0v : (0 : Fin (n + 2)).val = 0 := rfl
        have hkv : k.succ.succ.val = k.val + 2 := rfl
        rw [h0v, hkv]
        constructor
        · intro ht
          by_cases ht0 : t.val = 0
          · exact Or.inl ht0
          · by_cases ht1 : t.val = 1
            · exact Or.inr (Or.inl ht1)
            · exact Or.inr (Or.inr ⟨⟨t.val - 2, by omega⟩, by dsimp; omega, by
                show (t.val - 2) + 2 = t.val; omega⟩)
        · rintro (h | h | ⟨m, hm, ht⟩)
          · dsimp at *; omega
          · dsimp at *; omega
          · have hmv : m.succ.succ.val = m.val + 2 := rfl
            rw [hmv] at ht; omega
      rw [herase, Finset.prod_insert (by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
        rintro (h | ⟨m, _, hm⟩) <;> omega)]
      rw [Finset.prod_insert (by
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Fin.ext_iff,
          Fin.val_succ]
        rintro ⟨m, _, hm⟩; omega)]
      rw [Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ (Fin.succ_injective _ h))]
      have hy0 : y 0 = 1 := rfl
      have hy1 : y ⟨1, by omega⟩ = -1 := by simp [y]
      rw [hy0, hy1]
      have htail : (∏ m ∈ Finset.univ.erase k, (aNode' n k - y m.succ.succ)) =
          ∏ m ∈ Finset.univ.erase k, (aNode' n k - aNode' n m) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        have hym : y m.succ.succ = aNode' n m := by
          simp only [y, Fin.val_succ, show m.val + 1 + 1 ≠ 0 by omega,
            show m.val + 1 + 1 ≠ 1 by omega, dite_false]
          congr 1
        rw [hym]
      rw [htail]; ring
    have h1sq : 1 - aNode' n k ^ 2 ≠ 0 := by
      rw [show aNode' n k ^ 2 = xNode n k.succ from aNode_sq n hp k.succ]
      exact sub_ne_zero.mpr fun h =>
        xNode_mul_ne_one n hp (i := k.succ) (j := k.succ) (fun ⟨h0, _⟩ => Nat.succ_ne_zero k.val h0)
          (by rw [← h, one_mul])
    have hpden : (∏ m ∈ Finset.univ.erase k, (aNode' n k - aNode' n m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hm).1 (aNode'_inj n hp h.symm)
    rw [hyk, hnum, hden, wVec_succ, Finset.prod_div_distrib]
    field_simp [h1sq, hpden, Δ_ne_zero n hp]
  rw [h0_term, h1_term, Finset.sum_congr rfl (fun k _ => hk_term k), ← Finset.mul_sum] at hL
  have hsum_w : (∑ k : Fin n, wVec n k.succ) = -1 := by
    apply mul_left_cancel₀ (Δ_ne_zero n hp)
    linear_combination -hL
  rw [hsum_w, neg_neg]

private lemma Kmat_mulVec_wVec (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    Kmat n *ᵥ wVec n = vNeg n := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [Kmat_mulVec_wVec_zero n hp hp4, vNeg, aNode_zero, inv_one]
  · intro r; exact Kmat_mulVec_wVec_succ n hp hp4 r

private lemma dotProduct_vPos_wVec (hp : (p n).Prime) (hp4 : (p n) % 4 = 3) :
    dotProduct (vPos n) (wVec n) = - τ n 1 := by
  have : NeZero (p n) := ⟨hp.ne_zero⟩
  rw [dotProduct, Fin.sum_univ_succ]
  have hv0 : vPos n 0 = 1 := aNode_zero n
  have hvs : ∀ k : Fin n, vPos n k.succ = aNode' n k := fun _ => rfl
  simp_rw [hv0, one_mul, wVec_zero, hvs]
  have hrew : - (∑ k : Fin n, (aNode' n k)⁻¹ * wVec n k.succ) +
      ∑ k : Fin n, aNode' n k * wVec n k.succ =
      ∑ k : Fin n, (aNode' n k - (aNode' n k)⁻¹) * wVec n k.succ := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  let F : ℂ[X] := Qpoly n + Polynomial.C (Δ n) * Mpoly n
  have hn_pos : 0 < n := by have := hp.two_le; dsimp [p] at this; omega
  have hFdeg : F.natDegree < n := by
    rw [show F = Polynomial.C (Δ n) * (Mpoly n - Qmonic n) by
      simp only [F, Qpoly_eq_neg_Δ_mul_Qmonic n hp hp4, map_neg]; ring]
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le (p := Polynomial.C (Δ n))
      (q := Mpoly n - Qmonic n)) ?_
    rw [Polynomial.natDegree_C, zero_add]
    by_cases h0 : Mpoly n - Qmonic n = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hn_pos
    · have hle : (Mpoly n - Qmonic n).natDegree ≤ n :=
        le_trans (Polynomial.natDegree_sub_le (Mpoly n) (Qmonic n))
          (max_le (Mpoly_deg n).le (Qmonic_deg n).le)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hMc : (Mpoly n).coeff n = 1 := by simpa [Polynomial.leadingCoeff, Mpoly_deg n] using (Mpoly_monic n).leadingCoeff
      have hQc : (Qmonic n).coeff n = 1 := by simpa [Polynomial.leadingCoeff, Qmonic_deg n] using (Qmonic_monic n).leadingCoeff
      have hlc : (Mpoly n - Qmonic n).coeff n = 0 := by rw [Polynomial.coeff_sub, hMc, hQc, sub_self]
      have hne : (Mpoly n - Qmonic n).coeff n ≠ 0 := by
        simpa [Polynomial.leadingCoeff, heq] using Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hne hlc
  have hFcoeff : F.coeff (n - 1) = Δ n * ∑ k : Fin n, ((aNode' n k)⁻¹ - aNode' n k) := by
    rw [show F = Polynomial.C (Δ n) * (Mpoly n - Qmonic n) by
      simp only [F, Qpoly_eq_neg_Δ_mul_Qmonic n hp hp4, map_neg]; ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    have hn0 : 0 < (Finset.univ : Finset (Fin n)).card := by simp; omega
    have hM := prod_X_sub_C_coeff_sub_one Finset.univ (aNode' n) hn0
    have hQ := prod_X_sub_C_coeff_sub_one Finset.univ (fun k => (aNode' n k)⁻¹) hn0
    simp only [Finset.card_univ, Fintype.card_fin] at hM hQ
    rw [Mpoly, Qmonic, hM, hQ, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
  have hsum_τ : (∑ k : Fin n, ((aNode' n k)⁻¹ - aNode' n k)) = - τ n 1 := by
    let S_lo : Finset (ZMod (p n)) :=
      Finset.univ.image fun k : Fin n => ((k.val + 1 : ℕ) : ZMod (p n))
    let S_hi : Finset (ZMod (p n)) :=
      Finset.univ.image fun k : Fin n => - ((k.val + 1 : ℕ) : ZMod (p n))
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S_lo, S_hi, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
      rcases hu1 with ⟨k1, rfl⟩
      rcases hu2 with ⟨k2, hk2⟩
      have h0 : ((k1.val + 1 + (k2.val + 1) : ℕ) : ZMod (p n)) = 0 := by
        rw [Nat.cast_add, ← hk2, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0; dsimp [p] at this; omega
    have hunion : (Finset.univ : Finset (ZMod (p n))).erase 0 = S_lo ∪ S_hi := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        S_lo, S_hi, Finset.mem_image, true_and]
      constructor
      · intro hu
        have hpos : 0 < u.val := Nat.pos_of_ne_zero fun hv => hu ((ZMod.val_eq_zero u).mp hv)
        have hlt : u.val < p n := u.val_lt
        by_cases hle : u.val ≤ n
        · left; refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          simp [Nat.sub_add_cancel hpos]
        · right; refine ⟨⟨p n - u.val - 1, by dsimp [p] at hlt ⊢; omega⟩, ?_⟩
          have h1 : p n - u.val - 1 + 1 = p n - u.val := by dsimp [p] at hlt ⊢; omega
          rw [h1]
          have hadd : ((p n - u.val : ℕ) : ZMod (p n)) + u = 0 := by
            calc
              ((p n - u.val : ℕ) : ZMod (p n)) + u
                = ((p n - u.val : ℕ) : ZMod (p n)) + (u.val : ZMod (p n)) := by
                  rw [ZMod.natCast_zmod_val]
              _ = ((p n - u.val + u.val : ℕ) : ZMod (p n)) := (Nat.cast_add _ _).symm
              _ = (p n : ZMod (p n)) := by rw [Nat.sub_add_cancel hlt.le]
              _ = 0 := ZMod.natCast_self (p n)
          rw [eq_neg_of_add_eq_zero_left hadd, neg_neg]
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · intro h; rw [ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
        · intro h; rw [neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
          have := Nat.le_of_dvd (by omega) h; dsimp [p] at this; omega
    rw [τ, hunion, Finset.sum_union hdisj]
    simp only [Int.cast_one, one_mul]
    have hinj : Function.Injective (fun k : Fin n => ((k.val + 1 : ℕ) : ZMod (p n))) := by
      intro k1 k2 h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega),
        ZMod.val_natCast_of_lt (by dsimp [p]; omega)] at this
      exact Fin.ext (by omega)
    have hlo : (∑ u ∈ S_lo, χ n (u.val : ℤ) * ζz n u) = ∑ k : Fin n, aNode' n k := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [aNode', aNode, Fin.val_succ, Nat.succ_ne_zero, if_false, ζz]
      rw [ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
    have hhi : (∑ u ∈ S_hi, χ n (u.val : ℤ) * ζz n u) = - ∑ k : Fin n, (aNode' n k)⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ h => hinj (neg_inj.mp h)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcast : ((- ((k.val + 1 : ℕ) : ℤ) : ℤ) : ZMod (p n)) =
          - ((k.val + 1 : ℕ) : ZMod (p n)) := by push_cast; rfl
      have hχ : χ n ((- ((k.val + 1 : ℕ) : ZMod (p n))).val : ℤ) =
          - χ n ((k.val + 1 : ℕ) : ℤ) := by
        rw [← hcast, χ_zmod_eq n hp, χ_neg n hp4]
      rw [hχ, ζz_neg n hp]
      have hndvd : ¬ ((p n : ℤ) ∣ ((k.val + 1 : ℕ) : ℤ)) := fun hd => by
        have := Int.le_of_dvd (by omega) hd; dsimp [p] at this; omega
      have hχsq := χ_sq_eq_one n hp ((k.val + 1 : ℕ) : ℤ) hndvd
      have hainv : (aNode' n k)⁻¹ = χ n ((k.val + 1 : ℕ) : ℤ) * (ζ n ^ (k.val + 1))⁻¹ := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        simp only [aNode', aNode, Fin.val_succ, Nat.succ_ne_zero, if_false]
        calc
          (χ n ((k.val + 1 : ℕ) : ℤ) * ζ n ^ (k.val + 1)) *
              (χ n ((k.val + 1 : ℕ) : ℤ) * (ζ n ^ (k.val + 1))⁻¹)
            = (χ n ((k.val + 1 : ℕ) : ℤ) ^ 2) *
                (ζ n ^ (k.val + 1) * (ζ n ^ (k.val + 1))⁻¹) := by ring
          _ = 1 := by
              rw [hχsq, mul_inv_cancel₀ (pow_ne_zero _ (ζ_ne_zero n)), one_mul]
      rw [hainv, ζz, ZMod.val_natCast_of_lt (by dsimp [p]; omega)]
      ring
    rw [hlo, hhi, neg_add, neg_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hL := lagrange_top_coeff hn_pos (aNode' n) (aNode'_inj n hp) F hFdeg
  rw [hFcoeff, hsum_τ] at hL
  have hterm : ∀ k : Fin n,
      F.eval (aNode' n k) / ∏ m ∈ Finset.univ.erase k, (aNode' n k - aNode' n m) =
        Δ n * ((aNode' n k - (aNode' n k)⁻¹) * wVec n k.succ) := by
    intro k
    have hMk : (Mpoly n).eval (aNode' n k) = 0 := by
      simp only [Mpoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hFk : F.eval (aNode' n k) =
        (1 - aNode' n k ^ 2) * ∏ m ∈ Finset.univ.erase k, (1 - aNode' n k * aNode' n m) := by
      simp only [F, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hMk,
        mul_zero, add_zero, Qpoly, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hcomm : ∀ m ∈ Finset.univ.erase k,
          1 - aNode' n m * aNode' n k = 1 - aNode' n k * aNode' n m := fun _ _ => by ring
      rw [Finset.prod_congr rfl hcomm]; ring
    have hpden : (∏ m ∈ Finset.univ.erase k, (aNode' n k - aNode' n m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hm).1 (aNode'_inj n hp h.symm)
    rw [hFk, wVec_succ, Finset.prod_div_distrib]
    field_simp [aNode'_ne_zero n hp k, Δ_ne_zero n hp, hpden]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum] at hL
  exact (mul_left_cancel₀ (Δ_ne_zero n hp) hL).symm

-- Main theorem via 3-line block-matrix Jacobi identity

private lemma main_proof (hn : 1 < n) (hp : (2 * n + 1).Prime) (hp4 : (2 * n + 1) % 4 = 3) :
    OMA.S_oeis_a372385.a n = 1 := by
  have hCdet : (Cmat n).det = 1 := det_Cmat_eq_one n hn hp hp4
  have hCunit : IsUnit (Cmat n).det := by rw [hCdet]; exact isUnit_one
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (Cmat n)⁻¹
  have hCW : Cmat n * W = 1 := Matrix.mul_nonsing_inv (Cmat n) hCunit
  have hWC : W * Cmat n = 1 := Matrix.nonsing_inv_mul (Cmat n) hCunit
  have hCskew : (Cmat n)ᵀ = - Cmat n := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Cmat, Matrix.of_apply]
    rw [show (i.val : ℤ) - (j.val : ℤ) = - ((j.val : ℤ) - (i.val : ℤ)) by ring, χ_neg n hp4]
  have hWskew : Wᵀ = - W := by
    have hWT_CT : Wᵀ * (Cmat n)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hCW, Matrix.transpose_one]
    have hCT_negW : (Cmat n)ᵀ * (- W) = 1 := by
      rw [hCskew, neg_mul_neg, hCW]
    calc
      Wᵀ = Wᵀ * 1 := (Matrix.mul_one _).symm
      _ = Wᵀ * ((Cmat n)ᵀ * (- W)) := by rw [hCT_negW]
      _ = (Wᵀ * (Cmat n)ᵀ) * (- W) := (Matrix.mul_assoc _ _ _).symm
      _ = - W := by rw [hWT_CT, Matrix.one_mul]
  have hWdiag : ∀ i : Fin (n + 1), W i i = 0 := by
    intro i
    have h := congrFun (congrFun hWskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : ℂ) * W i i = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hST_unit : IsUnit ((Smat n)ᵀ).det := by
    rw [Matrix.det_transpose]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hC0 : (Cmat n).det = 0 := by
      rw [Cmat_eq_factorization n hp hp4, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, h0]
      simp
    rw [hCdet] at hC0
    exact one_ne_zero hC0
  let u0 : Fin (n + 1) → ℂ := (lam n)⁻¹ • (((Smat n)ᵀ)⁻¹ *ᵥ ((- Δ n ^ 2) • wVec n))
  have hCu0 : Cmat n *ᵥ u0 = eVec n 0 := by
    rw [Cmat_eq_factorization n hp hp4]
    have hSS : (Smat n)ᵀ *ᵥ (((Smat n)ᵀ)⁻¹ *ᵥ ((- Δ n ^ 2) • wVec n)) =
        (- Δ n ^ 2) • wVec n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hST_unit, Matrix.one_mulVec]
    have hu0 : u0 = (lam n)⁻¹ • (((Smat n)ᵀ)⁻¹ *ᵥ ((- Δ n ^ 2) • wVec n)) := rfl
    rw [hu0, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ (lam_ne_zero n hp hp4), one_smul,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSS,
      Matrix.mulVec_smul, Kmat_mulVec_wVec n hp hp4, Smat_mulVec_vNeg n hp hp4]
  have hWe0 : W *ᵥ eVec n 0 = u0 := by
    rw [← hCu0, Matrix.mulVec_mulVec, hWC, Matrix.one_mulVec]
  let idxN : Fin (n + 1) := ⟨n, by omega⟩
  have hWn0 : W idxN 0 = (lam n)⁻¹ * Δ n ^ 2 * τ n 1 := by
    have hdot_e : dotProduct (eVec n idxN) (W *ᵥ eVec n 0) = W idxN 0 := by
      simp [dotProduct, Matrix.mulVec, eVec]
    rw [← hdot_e, hWe0, ← Smat_mulVec_vPos n hp]
    have htrans : dotProduct (Smat n *ᵥ vPos n) u0 = dotProduct (vPos n) ((Smat n)ᵀ *ᵥ u0) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [htrans]
    have hSu0 : (Smat n)ᵀ *ᵥ u0 = (lam n)⁻¹ • ((- Δ n ^ 2) • wVec n) := by
      simp only [u0, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hST_unit, Matrix.one_mulVec]
    rw [hSu0, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_vPos_wVec n hp hp4]
    ring
  have hWn0_sq : W idxN 0 ^ 2 = 1 := by
    rw [hWn0]
    have h1 : ((lam n)⁻¹ * Δ n ^ 2 * τ n 1) ^ 2 =
        (lam n ^ 2)⁻¹ * Δ n ^ 4 * (τ n 1) ^ 2 := by ring
    rw [h1, lam_sq n hp hp4, Δ_pow_four n hp hp4, τ_one_sq n hp hp4]
    have hpne : (p n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hζne : ζ n ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ (ζ_ne_zero n)
    field_simp [hpne, hζne]
  -- Block-matrix Jacobi identity on Fin (n - 1) ⊕ Fin 2 ≃ Fin (n + 1)
  have hn3 := n_ge_three n hn hp4
  let σ : Fin (n - 1) ⊕ Fin 2 ≃ Fin (n + 1) :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨k.val + 1, by omega⟩
        | Sum.inr t => if t.val = 0 then 0 else idxN
      invFun := fun i =>
        if hi0 : i.val = 0 then Sum.inr 0
        else if hin : i.val = n then Sum.inr 1
        else Sum.inl ⟨i.val - 1, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl k =>
          simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≠ n by omega,
            dite_false, Nat.add_sub_cancel]
        | inr t =>
          fin_cases t
          · simp
          · simp [idxN, show n ≠ 0 by omega]
      right_inv := fun i => by
        by_cases hi0 : i.val = 0
        · simp [hi0]; exact Fin.ext hi0.symm
        · by_cases hin : i.val = n
          · simp [hin, idxN, show n ≠ 0 by omega]; exact Fin.ext hin.symm
          · simp [hi0, hin]; exact Fin.ext (by dsimp; omega) }
  let C' : Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) ℂ := (Cmat n).submatrix σ σ
  let W' : Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) ℂ := W.submatrix σ σ
  have hC'W' : C' * W' = 1 := by
    ext r c
    simp only [Matrix.mul_apply, C', W', Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp σ (fun k => Cmat n (σ r) k * W k (σ c))]
    have h := congrFun (congrFun hCW (σ r)) (σ c)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]; simp [σ.injective.eq_iff]
  let H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := Matrix.toBlocks₁₁ C'
  let B1 : Matrix (Fin (n - 1)) (Fin 2) ℂ := Matrix.toBlocks₁₂ C'
  let B2 : Matrix (Fin 2) (Fin (n - 1)) ℂ := Matrix.toBlocks₂₁ C'
  let D1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.toBlocks₂₂ C'
  let W12 : Matrix (Fin (n - 1)) (Fin 2) ℂ := Matrix.toBlocks₁₂ W'
  let W22 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.toBlocks₂₂ W'
  have hblock_mul :
      C' * Matrix.fromBlocks (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) W12 0 W22 =
        Matrix.fromBlocks H 0 B2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hC'_fb : C' = Matrix.fromBlocks H B1 B2 D1 := (Matrix.fromBlocks_toBlocks C').symm
    have hW'_fb : W' = Matrix.fromBlocks (Matrix.toBlocks₁₁ W') W12 (Matrix.toBlocks₂₁ W') W22 :=
      (Matrix.fromBlocks_toBlocks W').symm
    have h12 : H * W12 + B1 * W22 = 0 := by
      have h := congrArg Matrix.toBlocks₁₂ hC'W'
      rw [hC'_fb, hW'_fb, Matrix.fromBlocks_multiply] at h
      have h0 : Matrix.toBlocks₁₂ (1 : Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) ℂ) = 0 := by
        ext i j; simp [Matrix.toBlocks₁₂]
      simpa [h0] using h
    have h22 : B2 * W12 + D1 * W22 = 1 := by
      have h := congrArg Matrix.toBlocks₂₂ hC'W'
      rw [hC'_fb, hW'_fb, Matrix.fromBlocks_multiply] at h
      have h1 : Matrix.toBlocks₂₂ (1 : Matrix (Fin (n - 1) ⊕ Fin 2) (Fin (n - 1) ⊕ Fin 2) ℂ) = 1 := by
        ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
      simpa [h1] using h
    rw [hC'_fb, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, h12, h22]
  have hdet_jacobi : C'.det * W22.det = H.det := by
    have h := congrArg Matrix.det hblock_mul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, one_mul, mul_one] at h
    exact h
  have hC'det : C'.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, hCdet]
  have hW22det : W22.det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : W22 0 0 = W 0 0 := rfl
    have h11 : W22 1 1 = W idxN idxN := rfl
    have h01 : W22 0 1 = W 0 idxN := rfl
    have h10 : W22 1 0 = W idxN 0 := rfl
    have hskew01 : W 0 idxN = - W idxN 0 := by
      have h := congrFun (congrFun hWskew idxN) 0
      simpa using h
    rw [h00, h11, h01, h10, hWdiag 0, hWdiag idxN, hskew01]
    linear_combination hWn0_sq
  have hHdet : H.det = 1 := by
    rw [← hdet_jacobi, hC'det, hW22det, mul_one]
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.of fun i j : Fin (n - 1) => jacobiSym ((i : ℤ) - (j : ℤ)) (2 * n + 1)
  have hMmap : M.map (Int.castRingHom ℂ) = (-1 : ℂ) • H := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply, eq_intCast, Matrix.smul_apply,
      smul_eq_mul, H, Matrix.toBlocks₁₁, C', Matrix.submatrix_apply, σ, Cmat, χ]
    have hsub : (((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ)) =
        - ((i.val : ℤ) - (j.val : ℤ)) := by push_cast; ring
    change χ n ((i.val : ℤ) - (j.val : ℤ)) =
      (-1 : ℂ) * χ n (((j.val + 1 : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ))
    rw [hsub, χ_neg n hp4]
    ring
  have hMdet_C : ((M.det : ℤ) : ℂ) = (1 : ℂ) := by
    have hmap_det : ((M.det : ℤ) : ℂ) = (M.map (Int.castRingHom ℂ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℂ) M)
    rw [hmap_det, hMmap, Matrix.det_smul, Fintype.card_fin, hHdet, mul_one]
    have heven : Even (n - 1) := by
      have := n_odd n hp4; exact ⟨(n - 1) / 2, by omega⟩
    exact Even.neg_one_pow heven
  have hMdet : M.det = 1 := Int.cast_injective (α := ℂ) (by simpa using hMdet_C)
  exact hMdet

end MainProof

end A372385Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372385.main :=
  fun n hn hp hp4 => A372385Proof.main_proof n hn hp hp4
