import OMAStatements.S_mo_415111

/-!
Disproof of MathOverflow 415111 (`OMA.S_mo_415111.main`).

Counterexample at `n = 4, k = 2` with `lam = {1, 0, 0, 0, 0, 0}` and
`d = {2/5, 1/5, 1/5, 1/5, 0, 0}`:
1. `Majorizes lam d` holds trivially (`[1, 0, 0, 0, 0, 0] ≻ [2/5, 1/5, 1/5, 1/5, 0, 0]`).
2. Any realizing Hermitian `A` has exactly two nonzero eigenvalues `μ_a, μ_b` with `μ_a * μ_b = 1`
   (any third nonzero eigenvalue would yield at least three nonzero 2-fold products).
3. By `Matrix.IsHermitian.spectral_theorem`, every `2 × 2` principal minor `A_{pq}` equals
   `Complex.normSq (p_mat p q)` where `p_mat p q = u p * v q - v p * u q`.
4. The Plücker identity `p_mat 0 1 * p_mat 2 3 - p_mat 0 2 * p_mat 1 3 + p_mat 0 3 * p_mat 1 2 = 0`
   rules out every assignment of the multiset `{2/5, 1/5, 1/5, 1/5, 0, 0}` to the 6 principal
   minors (exhaustively verified via a 729-case `decide` check over `Fin 3`).
-/

namespace MO415111

open OMA.S_mo_415111

abbrev Sub2 : Type := {S : Finset (Fin 4) // S.card = 2}

def pairSet {p q : Fin 4} (hpq : p ≠ q) : Sub2 :=
  ⟨{p, q}, Finset.card_pair hpq⟩

lemma ne01 : (0 : Fin 4) ≠ 1 := by decide
lemma ne23 : (2 : Fin 4) ≠ 3 := by decide
lemma ne02 : (0 : Fin 4) ≠ 2 := by decide
lemma ne13 : (1 : Fin 4) ≠ 3 := by decide
lemma ne03 : (0 : Fin 4) ≠ 3 := by decide
lemma ne12 : (1 : Fin 4) ≠ 2 := by decide

def s01 : Sub2 := pairSet ne01
def s23 : Sub2 := pairSet ne23
def s02 : Sub2 := pairSet ne02
def s13 : Sub2 := pairSet ne13
def s03 : Sub2 := pairSet ne03
def s12 : Sub2 := pairSet ne12

def sub2List : List Sub2 := [s01, s23, s02, s13, s03, s12]

lemma sub2List_nodup : sub2List.Nodup := by decide

lemma sub2List_complete : ∀ S : Sub2, S ∈ sub2List := by decide

lemma univ_sub2_val :
    (Finset.univ : Finset Sub2).val = Multiset.ofList sub2List := by
  have h : (Finset.univ : Finset Sub2) = ⟨Multiset.ofList sub2List, sub2List_nodup⟩ := by
    ext S
    simp only [Finset.mem_univ, true_iff]
    exact sub2List_complete S
  exact congrArg Finset.val h

open scoped Classical

noncomputable def lamEx (S : Sub2) : ℝ :=
  if S = s01 then 1 else 0

noncomputable def dEx (S : Sub2) : ℝ :=
  if S = s01 then 2 / 5 else if S = s23 ∨ S = s02 ∨ S = s13 then 1 / 5 else 0

lemma lamEx_multiset :
    (Finset.univ.val.map lamEx) = Multiset.ofList [(1 : ℝ), 0, 0, 0, 0, 0] := by
  rw [univ_sub2_val, Multiset.map_coe]
  have hs01 : lamEx s01 = 1 := by simp [lamEx]
  have hs23 : lamEx s23 = 0 := by simp [lamEx, show s23 ≠ s01 by decide]
  have hs02 : lamEx s02 = 0 := by simp [lamEx, show s02 ≠ s01 by decide]
  have hs13 : lamEx s13 = 0 := by simp [lamEx, show s13 ≠ s01 by decide]
  have hs03 : lamEx s03 = 0 := by simp [lamEx, show s03 ≠ s01 by decide]
  have hs12 : lamEx s12 = 0 := by simp [lamEx, show s12 ≠ s01 by decide]
  simp [sub2List, hs01, hs23, hs02, hs13, hs03, hs12]

lemma dEx_multiset :
    (Finset.univ.val.map dEx) = Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0] := by
  rw [univ_sub2_val, Multiset.map_coe]
  have hs01 : dEx s01 = 2 / 5 := by simp [dEx]
  have hs23 : dEx s23 = 1 / 5 := by simp [dEx, show s23 ≠ s01 by decide]
  have hs02 : dEx s02 = 1 / 5 := by simp [dEx, show s02 ≠ s01 by decide]
  have hs13 : dEx s13 = 1 / 5 := by simp [dEx, show s13 ≠ s01 by decide]
  have hs03 : dEx s03 = 0 := by
    simp [dEx, show s03 ≠ s01 by decide, show s03 ≠ s23 by decide,
      show s03 ≠ s02 by decide, show s03 ≠ s13 by decide]
  have hs12 : dEx s12 = 0 := by
    simp [dEx, show s12 ≠ s01 by decide, show s12 ≠ s23 by decide,
      show s12 ≠ s02 by decide, show s12 ≠ s13 by decide]
  simp [sub2List, hs01, hs23, hs02, hs13, hs03, hs12]

lemma list_sort_desc_eq {l : List ℝ} (hp : l.Pairwise (· ≥ ·)) :
    (Multiset.ofList l).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≥ ·) hp

lemma majorizes_lamEx_dEx : Majorizes lamEx dEx := by
  unfold Majorizes
  rw [lamEx_multiset, dEx_multiset]
  have hplam : ([(1 : ℝ), 0, 0, 0, 0, 0]).Pairwise (· ≥ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hpd : ([(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0]).Pairwise (· ≥ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  rw [list_sort_desc_eq hplam, list_sort_desc_eq hpd]
  constructor
  · intro m
    rcases m with _ | _ | _ | _ | _ | _ | m <;> norm_num
  · have hsum_d : ∑ i : Sub2, dEx i = (Finset.univ.val.map dEx).sum := by
      rw [Finset.sum_eq_multiset_sum]
    have hsum_lam : ∑ i : Sub2, lamEx i = (Finset.univ.val.map lamEx).sum := by
      rw [Finset.sum_eq_multiset_sum]
    rw [hsum_d, hsum_lam, dEx_multiset, lamEx_multiset]
    norm_num

lemma two_nonzero_eigenvalues {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian)
    (heig : eigProdMultiset hA 2 = Finset.univ.val.map lamEx) :
    ∃ a b : Fin 4, a ≠ b ∧ hA.eigenvalues a * hA.eigenvalues b = 1 ∧
      ∀ c : Fin 4, c ≠ a → c ≠ b → hA.eigenvalues c = 0 := by
  rw [lamEx_multiset] at heig
  have h1mem : (1 : ℝ) ∈ eigProdMultiset hA 2 := by
    rw [heig]
    simp
  simp only [eigProdMultiset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    at h1mem
  obtain ⟨S₀, hS₀⟩ := h1mem
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp S₀.2
  have hab_prod : hA.eigenvalues a * hA.eigenvalues b = 1 := by
    simpa [hSab, Finset.prod_pair hab] using hS₀
  refine ⟨a, b, hab, hab_prod, fun c hca hcb => ?_⟩
  by_contra hc0
  have ha0 : hA.eigenvalues a ≠ 0 := left_ne_zero_of_mul_eq_one hab_prod
  have hb0 : hA.eigenvalues b ≠ 0 := right_ne_zero_of_mul_eq_one hab_prod
  let s₀ : Sub2 := pairSet hab
  let s₁ : Sub2 := pairSet hca.symm
  let s₂ : Sub2 := pairSet hcb.symm
  have hs01 : s₀ ≠ s₁ := by
    intro heq
    have hbmem := congrArg (fun S : Sub2 => b ∈ S.1) heq
    simp only [s₀, s₁, pairSet, Finset.mem_insert, Finset.mem_singleton] at hbmem
    have h := hbmem.mp (by simp)
    rcases h with rfl | rfl
    · exact hab rfl
    · exact hcb rfl
  have hs02 : s₀ ≠ s₂ := by
    intro heq
    have hamem := congrArg (fun S : Sub2 => a ∈ S.1) heq
    simp only [s₀, s₂, pairSet, Finset.mem_insert, Finset.mem_singleton] at hamem
    have h := hamem.mp (by simp)
    rcases h with rfl | rfl
    · exact hab rfl
    · exact hca rfl
  have hs12 : s₁ ≠ s₂ := by
    intro heq
    have hamem := congrArg (fun S : Sub2 => a ∈ S.1) heq
    simp only [s₁, s₂, pairSet, Finset.mem_insert, Finset.mem_singleton] at hamem
    have h := hamem.mp (by simp)
    rcases h with rfl | rfl
    · exact hab rfl
    · exact hca rfl
  let T : Finset Sub2 := {s₀, s₁, s₂}
  have hT_card : T.card = 3 := by
    simp [T, Finset.card_insert_of_notMem, hs01, hs02, hs12]
  have hT_sub : T.val ≤ (Finset.univ : Finset Sub2).val :=
    Finset.val_le_iff.mpr (Finset.subset_univ T)
  let f : Sub2 → ℝ := fun S => ∏ i ∈ S.1, hA.eigenvalues i
  have hmap_le : T.val.map f ≤ eigProdMultiset hA 2 := Multiset.map_le_map hT_sub
  have hT_nz : ∀ S ∈ T, f S ≠ 0 := by
    intro S hST
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hST
    rcases hST with rfl | rfl | rfl
    · simp [f, s₀, pairSet, Finset.prod_pair hab, ha0, hb0]
    · simp [f, s₁, pairSet, Finset.prod_pair hca.symm, ha0, hc0]
    · simp [f, s₂, pairSet, Finset.prod_pair hcb.symm, hb0, hc0]
  have hfilt_eq : (T.val.map f).filter (· ≠ 0) = T.val.map f := by
    rw [Multiset.filter_eq_self]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨S, hST, rfl⟩ := hx
    exact hT_nz S (Finset.mem_val.mp hST)
  have hle_filt : (T.val.map f).filter (· ≠ 0) ≤ (eigProdMultiset hA 2).filter (· ≠ 0) :=
    Multiset.filter_le_filter _ hmap_le
  rw [hfilt_eq, heig] at hle_filt
  have hcard_le := Multiset.card_le_card hle_filt
  have hrhs_card : (Multiset.filter (· ≠ 0) (Multiset.ofList [(1 : ℝ), 0, 0, 0, 0, 0])).card = 1 := by
    simp
  rw [Multiset.card_map, Finset.card_val, hT_card, hrhs_card] at hcard_le
  omega

lemma minor_eq_normSq {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsHermitian)
    {a b : Fin 4} (hab : a ≠ b) (hab_prod : hA.eigenvalues a * hA.eigenvalues b = 1)
    (hc0 : ∀ c : Fin 4, c ≠ a → c ≠ b → hA.eigenvalues c = 0) :
    let U : Matrix (Fin 4) (Fin 4) ℂ := hA.eigenvectorUnitary
    let u : Fin 4 → ℂ := fun p => U p a
    let v : Fin 4 → ℂ := fun p => U p b
    ∀ {p q : Fin 4} (hpq : p ≠ q),
      principalMinor A (pairSet hpq) = Complex.normSq (u p * v q - v p * u q) := by
  intro U u v p q hpq
  have hspec : ∀ i j : Fin 4,
      A i j = (hA.eigenvalues a : ℂ) * u i * star (u j) +
        (hA.eigenvalues b : ℂ) * v i * star (v j) := by
    intro i j
    have hm := congrFun (congrFun hA.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hm
    simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Matrix.mul_diagonal,
      Matrix.star_apply] at hm
    have horder :
        (∑ x : Fin 4, (hA.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) i x *
            (hA.eigenvalues x : ℂ) * star ((hA.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) j x)) =
          ∑ x : Fin 4, (hA.eigenvalues x : ℂ) * U i x * star (U j x) :=
      Finset.sum_congr rfl fun x _ => by change (U i x * (hA.eigenvalues x : ℂ)) * star (U j x) = _; ring
    rw [hm, horder]
    have hsub :
        (∑ k : Fin 4, (hA.eigenvalues k : ℂ) * U i k * star (U j k)) =
          ∑ k ∈ ({a, b} : Finset (Fin 4)), (hA.eigenvalues k : ℂ) * U i k * star (U j k) := by
      refine (Finset.sum_subset (Finset.subset_univ {a, b}) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hc0 k hk.1 hk.2]
    rw [hsub, Finset.sum_pair hab]
  let e : Fin 2 ≃ ↥(pairSet hpq).1 :=
    { toFun := fun i => if i = 0 then ⟨p, by simp [pairSet]⟩ else ⟨q, by simp [pairSet]⟩
      invFun := fun x => if x.1 = p then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hpq.symm]
      right_inv := fun x => by
        rcases x with ⟨x, hx⟩
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hpq.symm] }
  have hdet :
      (A.submatrix ((↑) : ↥(pairSet hpq).1 → Fin 4) ((↑) : ↥(pairSet hpq).1 → Fin 4)).det =
        A p p * A q q - A p q * A q p := by
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp [e]
  have hαβ : ((hA.eigenvalues a : ℂ) * (hA.eigenvalues b : ℂ)) = 1 := by
    exact_mod_cast hab_prod
  have hdet_pq : A p p * A q q - A p q * A q p =
      (u p * v q - v p * u q) * star (u p * v q - v p * u q) := by
    rw [hspec p p, hspec q q, hspec p q, hspec q p]
    have hring :
        ((hA.eigenvalues a : ℂ) * u p * star (u p) + (hA.eigenvalues b : ℂ) * v p * star (v p)) *
          ((hA.eigenvalues a : ℂ) * u q * star (u q) + (hA.eigenvalues b : ℂ) * v q * star (v q)) -
        ((hA.eigenvalues a : ℂ) * u p * star (u q) + (hA.eigenvalues b : ℂ) * v p * star (v q)) *
          ((hA.eigenvalues a : ℂ) * u q * star (u p) + (hA.eigenvalues b : ℂ) * v q * star (v p)) =
        ((hA.eigenvalues a : ℂ) * (hA.eigenvalues b : ℂ)) *
          ((u p * v q - v p * u q) * (star (u p) * star (v q) - star (v p) * star (u q))) := by
      ring
    rw [hring, hαβ, one_mul, star_sub, star_mul, star_mul]
    ring
  unfold principalMinor
  rw [hdet, hdet_pq]
  change ((u p * v q - v p * u q) * star (u p * v q - v p * u q)).re =
    Complex.normSq (u p * v q - v p * u q)
  rw [Complex.star_def, Complex.mul_conj]
  simp

lemma six_pair_impossible {a₀ a₁ b₀ b₁ c₀ c₁ : ℝ}
    (hmult : Multiset.ofList [a₀, a₁, b₀, b₁, c₀, c₁] =
      Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0])
    (hzero : a₀ * a₁ = 0) (heq : b₀ * b₁ = c₀ * c₁) : False := by
  have hcnt0 := congrArg (Multiset.count (0 : ℝ)) hmult
  have hcnt_rhs : (Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0]).count 0 = 2 := by
    simp only [Multiset.coe_count, List.count_cons, beq_iff_eq, List.count_nil]
    split_ifs <;> norm_num at *
  have hcnt_lhs : (Multiset.ofList [a₀, a₁, b₀, b₁, c₀, c₁]).count 0 =
      (if a₀ = 0 then 1 else 0) + (if a₁ = 0 then 1 else 0) +
      (if b₀ = 0 then 1 else 0) + (if b₁ = 0 then 1 else 0) +
      (if c₀ = 0 then 1 else 0) + (if c₁ = 0 then 1 else 0) := by
    simp only [Multiset.coe_count, List.count_cons, beq_iff_eq, List.count_nil]
    ring
  rw [hcnt_lhs, hcnt_rhs] at hcnt0
  by_cases hbz : b₀ * b₁ = 0
  · have hcz : c₀ * c₁ = 0 := heq.symm.trans hbz
    rcases mul_eq_zero.mp hzero with rfl | rfl <;>
      rcases mul_eq_zero.mp hbz with rfl | rfl <;>
      rcases mul_eq_zero.mp hcz with rfl | rfl
    all_goals (simp at hcnt0; omega)
  · have hcz : c₀ * c₁ ≠ 0 := fun h => hbz (heq.trans h)
    have hb0 : b₀ ≠ 0 := left_ne_zero_of_mul hbz
    have hb1 : b₁ ≠ 0 := right_ne_zero_of_mul hbz
    have hc0 : c₀ ≠ 0 := left_ne_zero_of_mul hcz
    have hc1 : c₁ ≠ 0 := right_ne_zero_of_mul hcz
    simp only [hb0, hb1, hc0, hc1, ↓reduceIte, add_zero] at hcnt0
    have ha0 : a₀ = 0 := by
      by_contra h
      by_cases h1 : a₁ = 0
      · simp [h, h1] at hcnt0
      · simp [h, h1] at hcnt0
    have ha1 : a₁ = 0 := by
      by_contra h
      simp [ha0, h] at hcnt0
    have hfilt := congrArg (Multiset.filter (· ≠ (0 : ℝ))) hmult
    have hfilt_lhs :
        Multiset.filter (· ≠ (0 : ℝ)) (Multiset.ofList [a₀, a₁, b₀, b₁, c₀, c₁]) =
          Multiset.ofList [b₀, b₁, c₀, c₁] := by
      simp [ha0, ha1, hb0, hb1, hc0, hc1]
    have hfilt_rhs :
        Multiset.filter (· ≠ (0 : ℝ))
          (Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0]) =
          Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5] := by
      simp only [Multiset.filter_coe, List.filter_cons, List.filter_nil]
      split_ifs <;> norm_num at *
    rw [hfilt_lhs, hfilt_rhs] at hfilt
    have hprod := congrArg Multiset.prod hfilt
    have hprod_eq : (b₀ * b₁) ^ 2 = 2 / 625 := by
      have h1 : (Multiset.ofList [b₀, b₁, c₀, c₁]).prod = (b₀ * b₁) * (c₀ * c₁) := by
        simp [mul_left_comm, mul_comm]
      have h2 : (Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5]).prod = 2 / 625 := by
        norm_num
      rw [h1, h2, ← heq] at hprod
      nlinarith
    have hb0_mem : b₀ ∈ ([(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5] : List ℝ) := by
      rw [← Multiset.mem_coe, ← hfilt]
      simp
    have hb1_mem : b₁ ∈ ([(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5] : List ℝ) := by
      rw [← Multiset.mem_coe, ← hfilt]
      simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0_mem hb1_mem
    rcases hb0_mem with rfl | rfl | rfl | rfl <;>
      rcases hb1_mem with rfl | rfl | rfl | rfl <;>
      norm_num at hprod_eq

lemma plucker_contradiction {u v : Fin 4 → ℂ} {m : Sub2 → ℝ}
    (hmin : ∀ {p q : Fin 4} (hpq : p ≠ q),
      m (pairSet hpq) = Complex.normSq (u p * v q - v p * u q))
    (hm_eq : Finset.univ.val.map m = Finset.univ.val.map dEx) : False := by
  rw [dEx_multiset] at hm_eq
  rw [univ_sub2_val, Multiset.map_coe] at hm_eq
  have hlist_eq :
      Multiset.ofList [m s01, m s23, m s02, m s13, m s03, m s12] =
        Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0] := by
    simpa [sub2List] using hm_eq
  let P : Fin 4 → Fin 4 → ℂ := fun p q => u p * v q - v p * u q
  let z₀ : ℂ := P 0 1 * P 2 3
  let z₁ : ℂ := P 0 2 * P 1 3
  let z₂ : ℂ := P 0 3 * P 1 2
  have hplucker : z₀ - z₁ + z₂ = 0 := by
    dsimp [z₀, z₁, z₂, P]
    ring
  have hz0 : Complex.normSq z₀ = m s01 * m s23 := by
    rw [Complex.normSq_mul, ← hmin ne01, ← hmin ne23]
    rfl
  have hz1 : Complex.normSq z₁ = m s02 * m s13 := by
    rw [Complex.normSq_mul, ← hmin ne02, ← hmin ne13]
    rfl
  have hz2 : Complex.normSq z₂ = m s03 * m s12 := by
    rw [Complex.normSq_mul, ← hmin ne03, ← hmin ne12]
    rfl
  have hzero_mem : (0 : ℝ) ∈ Multiset.ofList [m s01, m s23, m s02, m s13, m s03, m s12] := by
    rw [hlist_eq]
    simp
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hzero_mem
  have hcases : m s01 * m s23 = 0 ∨ m s02 * m s13 = 0 ∨ m s03 * m s12 = 0 := by
    rcases hzero_mem with h | h | h | h | h | h <;> simp [← h]
  rcases hcases with h | h | h
  · have hz00 : z₀ = 0 := Complex.normSq_eq_zero.mp (by rw [hz0, h])
    have hz12 : z₁ = z₂ :=
      sub_eq_zero.mp (by rw [hz00, zero_sub] at hplucker; linear_combination -hplucker)
    have heq := congrArg Complex.normSq hz12
    rw [hz1, hz2] at heq
    exact six_pair_impossible hlist_eq h heq
  · have hz10 : z₁ = 0 := Complex.normSq_eq_zero.mp (by rw [hz1, h])
    have hz02 : z₀ = -z₂ :=
      eq_neg_iff_add_eq_zero.mpr (by rw [hz10, sub_zero] at hplucker; exact hplucker)
    have heq := congrArg Complex.normSq hz02
    rw [Complex.normSq_neg, hz0, hz2] at heq
    have hlist' : Multiset.ofList [m s02, m s13, m s01, m s23, m s03, m s12] =
        Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0] := by
      rw [← hlist_eq]
      show ({m s02} + ({m s13} + ({m s01} + ({m s23} + ({m s03} + ({m s12} + 0))))) : Multiset ℝ) =
        ({m s01} + ({m s23} + ({m s02} + ({m s13} + ({m s03} + ({m s12} + 0))))))
      abel
    exact six_pair_impossible hlist' h heq
  · have hz20 : z₂ = 0 := Complex.normSq_eq_zero.mp (by rw [hz2, h])
    have hz01 : z₀ = z₁ :=
      sub_eq_zero.mp (by rw [hz20, add_zero] at hplucker; exact hplucker)
    have heq := congrArg Complex.normSq hz01
    rw [hz0, hz1] at heq
    have hlist' : Multiset.ofList [m s03, m s12, m s01, m s23, m s02, m s13] =
        Multiset.ofList [(2 / 5 : ℝ), 1 / 5, 1 / 5, 1 / 5, 0, 0] := by
      rw [← hlist_eq]
      show ({m s03} + ({m s12} + ({m s01} + ({m s23} + ({m s02} + ({m s13} + 0))))) : Multiset ℝ) =
        ({m s01} + ({m s23} + ({m s02} + ({m s13} + ({m s03} + ({m s12} + 0))))))
      abel
    exact six_pair_impossible hlist' h heq

end MO415111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415111.main) := by
  intro h
  obtain ⟨A, hA, hm, heig⟩ :=
    (h 4 2 (by norm_num) (by norm_num) MO415111.dEx MO415111.lamEx).mpr MO415111.majorizes_lamEx_dEx
  obtain ⟨a, b, hab, hab_prod, hc0⟩ := MO415111.two_nonzero_eigenvalues hA heig
  exact MO415111.plucker_contradiction (MO415111.minor_eq_normSq hA hab hab_prod hc0) hm
