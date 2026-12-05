import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Tactic.Ring

/-! Count tuples using the dimension of the total-degree monomial space. -/

namespace E101TupleRank

/-- A square family annihilated by a nonzero functional has a vector
in the span of the vectors that precede it. -/
theorem pivot_of_kernel {κ : Type} [Fintype κ] {m : ℕ}
    (hm : m = Fintype.card κ) (v : Fin m → κ → ℝ)
    (L : (κ → ℝ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) (hzero : ∀ j, L (v j) = 0) :
    ∃ i : Fin m, v i ∈ Submodule.span ℝ (v '' {j | j < i}) := by
  classical
  have hli : ¬ LinearIndependent ℝ v := by
    intro hi
    have hspan : Submodule.span ℝ (Set.range v) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero j)
    have htop := hi.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hm])
    rw [htop, top_le_iff] at hspan
    exact hL (LinearMap.ker_eq_top.mp hspan)
  obtain ⟨g, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hli
  let J : Finset (Fin m) := Finset.univ.filter (fun j => g j ≠ 0)
  have hJ : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i := J.max' hJ
  have hi : i ∈ J := Finset.max'_mem J hJ
  have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
  refine ⟨i, ?_⟩
  let S := Submodule.span ℝ (v '' {j | j < i})
  let w : κ → ℝ := ∑ j ∈ Finset.univ.erase i, g j • v j
  have hw : w ∈ S := by
    apply S.sum_mem
    intro a ha
    by_cases hga : g a = 0
    · simp [hga]
    · have haJ : a ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hga⟩
      have hai : a < i := lt_of_le_of_ne (Finset.le_max' J a haJ) ((Finset.mem_erase.mp ha).1)
      exact S.smul_mem (g a) (Submodule.subset_span ⟨a, hai, rfl⟩)
  have hrel : g i • v i + w = 0 := by
    rw [add_comm, show w + g i • v i = ∑ j, g j • v j from
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hsum
  have hpivot : g i • v i ∈ S := by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact S.neg_mem hw
  have hp := S.smul_mem (g i)⁻¹ hpivot
  simpa only [smul_smul, inv_mul_cancel₀ hgi, one_smul] using hp

end E101TupleRank

open scoped BigOperators

namespace E101TupleRank

/-- The pair i < j indexes the monomial with exponents i and j - i - 1. -/
abbrev Exponent (d : ℕ) :=
  {p : Fin (d + 2) × Fin (d + 2) // p.1 < p.2}

theorem card_exponent_choose (d : ℕ) : Fintype.card (Exponent d) = (d + 2).choose 2 := by
  change Fintype.card {p : Fin (d + 2) × Fin (d + 2) // p.1 < p.2} = (d + 2).choose 2
  rw [Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_product_filter_lt (α := Fin (d + 2)))

theorem card_exponent (d : ℕ) : Fintype.card (Exponent d) = (d + 1) * (d + 2) / 2 := by
  rw [card_exponent_choose, Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega, Nat.mul_comm]

private def exponentAt {d : ℕ} (a : Exponent d) : Fin 2 → ℕ :=
  ![a.val.1.val, a.val.2.val - a.val.1.val - 1]

private noncomputable def exponentFinsupp (d : ℕ) : Exponent d ↪ (Fin 2 →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm (exponentAt a)
  inj' := by
    intro a b h
    have h₀ : a.val.1.val = b.val.1.val := DFunLike.congr_fun h 0
    have h₁ : a.val.2.val - a.val.1.val - 1 = b.val.2.val - b.val.1.val - 1 :=
      DFunLike.congr_fun h 1
    have ha : a.val.1.val < a.val.2.val := a.property
    have hb : b.val.1.val < b.val.2.val := b.property
    exact Subtype.ext (Prod.ext (Fin.ext h₀) (Fin.ext (by omega)))

noncomputable def evaluationVector (d : ℕ) (p : Fin 2 → ℝ) : Exponent d → ℝ :=
  fun a => ∏ i, p i ^ exponentAt a i

noncomputable def coefficientFunctional (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) :
    (Exponent d → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ a, F.coeff (exponentFinsupp d a) * v a
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem support_in_triangle (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hD : F.totalDegree ≤ d) :
    F.support ⊆ Finset.univ.map (exponentFinsupp d) := by
  intro s hs
  have h := (MvPolynomial.le_totalDegree hs).trans hD
  rw [Finsupp.sum_fintype s (fun _ n => n) (fun _ => rfl), Fin.sum_univ_two] at h
  let i : Fin (d + 2) := ⟨s 0, by omega⟩
  let j : Fin (d + 2) := ⟨s 0 + s 1 + 1, by omega⟩
  let a : Exponent d := ⟨(i, j), by change s 0 < s 0 + s 1 + 1; omega⟩
  refine Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ?_⟩
  ext k
  fin_cases k
  · rfl
  · change s 0 + s 1 + 1 - s 0 - 1 = s 1
    omega

theorem coefficientFunctional_evaluate (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hD : F.totalDegree ≤ d) (p : Fin 2 → ℝ) :
    coefficientFunctional d F (evaluationVector d p) = MvPolynomial.eval p F := by
  classical
  rw [MvPolynomial.eval_eq']
  change (∑ a : Exponent d, F.coeff (exponentFinsupp d a) * ∏ i, p i ^ exponentAt a i) = _
  calc
    _ = ∑ s ∈ Finset.univ.map (exponentFinsupp d), F.coeff s * ∏ i, p i ^ s i := by
      exact (Finset.sum_map Finset.univ (exponentFinsupp d)
        (fun s => F.coeff s * ∏ i, p i ^ s i)).symm
    _ = _ := (Finset.sum_subset (support_in_triangle d F hD) (by
      intro s _ hs
      simp [MvPolynomial.notMem_support_iff.mp hs])).symm

theorem coefficientFunctional_ne_zero (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hD : F.totalDegree ≤ d) : coefficientFunctional d F ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (support_in_triangle d F hD hs)
  intro h
  have hv := LinearMap.congr_fun h (fun b => if b = a then (1 : ℝ) else 0)
  apply MvPolynomial.mem_support_iff.mp hs
  simpa [coefficientFunctional, mul_ite, ha] using hv

end E101TupleRank

namespace E101TupleRank

open scoped BigOperators Classical

/-- If each bad tuple has a distinguished coordinate and every fiber of
that coordinate admits at most `b * n` local choices, a union bound over
coordinates gives at most `m * b * n^m` bad tuples. -/
theorem count_bad_tuples {α : Type} [DecidableEq α]
    (T : Finset α) (m n : ℕ) (b : ℝ) (hT : T.card ≤ n) (hb : 0 ≤ b)
    (Bad : (Fin m → α) → Prop) (Local : Fin m → (Fin m → α) → Prop)
    (hcover : ∀ t, Bad t → ∃ i, Local i t)
    (hlocal : ∀ i t, Local i t → ∃ U : Finset α, (U.card : ℝ) ≤ b * (n : ℝ) ∧
      ∀ s, (∀ j, s j ∈ T) → (∀ j, j ≠ i → s j = t j) → Local i s → s i ∈ U) :
    (((Fintype.piFinset (fun _ : Fin m => T)).filter Bad).card : ℝ) ≤
      (m : ℝ) * b * (n : ℝ)^m := by
  classical
  cases m with
  | zero =>
      have hempty : (Fintype.piFinset (fun _ : Fin 0 => T)).filter Bad = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t _ ht
        obtain ⟨i, _⟩ := hcover t ht
        exact Fin.elim0 i
      rw [hempty]
      simp
  | succ k =>
      let A : Finset (Fin (k + 1) → α) := Fintype.piFinset (fun _ => T)
      let B : Finset (Fin k → α) := Fintype.piFinset (fun _ => T)
      let S (i : Fin (k + 1)) := A.filter (Local i)
      have hcoverSet : A.filter Bad ⊆ Finset.univ.biUnion S := by
        intro t ht
        obtain ⟨hA,hbad⟩ := Finset.mem_filter.mp ht
        obtain ⟨i,hi⟩ := hcover t hbad
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hA,hi⟩⟩
      have hB : (B.card : ℝ) ≤ (n : ℝ)^k := by
        have hBn : B.card ≤ n^k := by
          rw [show B.card = T.card^k from Fintype.card_piFinset_const T k]
          exact Nat.pow_le_pow_left hT k
        exact_mod_cast hBn
      have hS (i : Fin (k + 1)) : ((S i).card : ℝ) ≤ b * (n : ℝ)^(k + 1) := by
        let proj (t : Fin (k + 1) → α) : Fin k → α := fun j => t (i.succAbove j)
        have hproj : (↑(S i) : Set (Fin (k + 1) → α)).MapsTo proj (↑B : Set (Fin k → α)) := by
          intro t ht
          change t ∈ A.filter (Local i) at ht
          exact Fintype.mem_piFinset.mpr fun j =>
            Fintype.mem_piFinset.mp (show t ∈ A from (Finset.mem_filter.mp ht).1) (i.succAbove j)
        have hF (u : Fin k → α) :
            (((S i).filter (fun t => proj t = u)).card : ℝ) ≤ b * (n : ℝ) := by
          let F := (S i).filter (fun t => proj t = u)
          change (F.card : ℝ) ≤ b * (n : ℝ)
          by_cases hne : F.Nonempty
          · obtain ⟨t,ht⟩ := hne
            have htF : t ∈ (S i).filter (fun s => proj s = u) := ht
            have htLocal : Local i t := (Finset.mem_filter.mp (Finset.mem_filter.mp htF).1).2
            obtain ⟨U,hU,hcapture⟩ := hlocal i t htLocal
            have hdata (s : Fin (k + 1) → α) (hs : s ∈ F) :
                (∀ j, s j ∈ T) ∧ Local i s ∧ ∀ j, j ≠ i → s j = t j := by
              have hsF : s ∈ (S i).filter (fun v => proj v = u) := hs
              obtain ⟨hsS,hsu⟩ := Finset.mem_filter.mp hsF
              obtain ⟨hsA,hsLocal⟩ := Finset.mem_filter.mp (show s ∈ A.filter (Local i) from hsS)
              refine ⟨Fintype.mem_piFinset.mp hsA,hsLocal,?_⟩
              intro j hj
              obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
              exact congrFun (hsu.trans (Finset.mem_filter.mp htF).2.symm) l
            have hcard : F.card ≤ U.card := by
              apply Finset.card_le_card_of_injOn (fun s => s i)
              · intro s hs
                obtain ⟨hsT,hsLoc,hsEq⟩ := hdata s hs
                exact hcapture s hsT hsEq hsLoc
              · intro x hx y hy he
                funext j
                by_cases hj : j = i
                · simpa only [hj] using he
                · exact ((hdata x hx).2.2 j hj).trans (((hdata y hy).2.2 j hj).symm)
            exact (Nat.cast_le.mpr hcard).trans hU
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simpa only [Finset.card_empty, Nat.cast_zero] using
              mul_nonneg hb (Nat.cast_nonneg n)
        rw [Finset.card_eq_sum_card_fiberwise hproj, Nat.cast_sum]
        calc
          _ ≤ ∑ _u ∈ B, b * (n : ℝ) := Finset.sum_le_sum fun u _ => hF u
          _ = (B.card : ℝ) * (b * (n : ℝ)) := by simp
          _ ≤ (n : ℝ)^k * (b * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hB (mul_nonneg hb (Nat.cast_nonneg n))
          _ = b * (n : ℝ)^(k + 1) := by rw [pow_succ]; ring
      have hsum : (A.filter Bad).card ≤ ∑ i : Fin (k + 1), (S i).card :=
        (Finset.card_le_card hcoverSet).trans Finset.card_biUnion_le
      change ((A.filter Bad).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * b * (n : ℝ)^(k + 1)
      calc
        _ ≤ ((∑ i : Fin (k + 1), (S i).card : ℕ) : ℝ) := Nat.cast_le.mpr hsum
        _ ≤ ∑ _i : Fin (k + 1), b * (n : ℝ)^(k + 1) := by
          rw [Nat.cast_sum]
          exact Finset.sum_le_sum fun i _ => hS i
        _ = _ := by simp [mul_assoc]

end E101TupleRank

open EuclideanGeometry MvPolynomial E101TupleRank
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1.H2 := by
  intro d a ha
  let m := (d + 1) * (d + 2) / 2
  have hcard : m = Fintype.card (Exponent d) := (card_exponent d).symm
  have hm : 0 < m := by
    rw [hcard, card_exponent_choose]
    exact Nat.choose_pos (by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let b := a / (2 * (m : ℝ))
  have hb : 0 < b := div_pos ha (mul_pos (by norm_num) hmR)
  refine ⟨b, hb, ?_⟩
  intro S hmany
  by_cases hz : S.card = 0
  · have he := Finset.card_eq_zero.mp hz
    subst S
    exact ⟨1, one_ne_zero, by simp, by simp⟩
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  by_contra hnone
  have hsmall (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hD : F.totalDegree ≤ d) :
      ((S.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < b * (S.card : ℝ) :=
    lt_of_not_ge (fun h => hnone ⟨F, hF, hD, h⟩)
  let Bad : (Fin m → S) → Prop := fun t =>
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ j, eval (fun i => (t j).val i) F = 0
  let vec : S → Exponent d → ℝ := fun p => evaluationVector d (fun i => p.val i)
  let Local : Fin m → (Fin m → S) → Prop := fun i t =>
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ j < i, eval (fun k => (t j).val k) F = 0) ∧
    vec (t i) ∈ Submodule.span ℝ ((fun j => vec (t j)) '' {j | j < i})
  have hcover : ∀ t, Bad t → ∃ i, Local i t := by
    intro t ht
    obtain ⟨F, hF, hD, hrows⟩ := ht
    let L := coefficientFunctional d F
    have hl (j : Fin m) : L (vec (t j)) = 0 := by
      rw [show L (vec (t j)) = eval (fun i => (t j).val i) F from
        coefficientFunctional_evaluate d F hD _]
      exact hrows j
    obtain ⟨i, hmem⟩ := pivot_of_kernel hcard (fun j => vec (t j)) L
      (coefficientFunctional_ne_zero d F hF hD) hl
    exact ⟨i, ⟨F, hF, hD, fun j _ => hrows j⟩, hmem⟩
  let T : Finset S := Finset.univ
  have hlocal : ∀ i t, Local i t → ∃ U : Finset S,
      (U.card : ℝ) ≤ b * (S.card : ℝ) ∧
      ∀ s, (∀ j, s j ∈ T) → (∀ j, j ≠ i → s j = t j) →
        Local i s → s i ∈ U := by
    intro i t ht
    obtain ⟨⟨F, hF, hD, hprefix⟩, _⟩ := ht
    let U := T.filter (fun p => eval (fun j => p.val j) F = 0)
    let e : S ↪ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : U.map e = S.filter (fun p => eval (fun j => p j) F = 0) := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_filter.mpr ⟨q.property, (Finset.mem_filter.mp hq).2⟩
      · intro hp
        obtain ⟨hpS, hzF⟩ := Finset.mem_filter.mp hp
        let q : S := ⟨p, hpS⟩
        exact Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hzF⟩, rfl⟩
    have hU : U.card = (S.filter (fun p => eval (fun j => p j) F = 0)).card := by
      rw [← hmap, Finset.card_map]
    refine ⟨U, by rw [hU]; exact (hsmall F hF hD).le, ?_⟩
    intro s hs hsame hlocal_s
    let L := coefficientFunctional d F
    have hspan : Submodule.span ℝ ((fun j => vec (s j)) '' {j | j < i}) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change j < i at hj
      apply LinearMap.mem_ker.mpr
      rw [show L (vec (s j)) = eval (fun k => (s j).val k) F from
        coefficientFunctional_evaluate d F hD _]
      rw [hsame j (ne_of_lt hj)]
      exact hprefix j hj
    have hz' := LinearMap.mem_ker.mp (hspan hlocal_s.2)
    rw [show L (vec (s i)) = eval (fun k => (s i).val k) F from
      coefficientFunctional_evaluate d F hD _] at hz'
    exact Finset.mem_filter.mpr ⟨hs i, hz'⟩
  have hT : T.card ≤ S.card := by simp [T]
  have hcount := count_bad_tuples T m S.card b hT hb.le Bad Local hcover hlocal
  have huniv : Fintype.piFinset (fun _ : Fin m => T) = Finset.univ := by
    ext t
    simp [T]
  rw [huniv] at hcount
  have hmany' : a * (S.card : ℝ)^m ≤ (((Finset.univ : Finset (Fin m → S)).filter Bad).card : ℝ) :=
    hmany
  have hb_eq : (m : ℝ) * b = a / 2 := by
    dsimp [b]
    field_simp [hmR.ne']
  rw [hb_eq] at hcount
  have hpow : 0 < (S.card : ℝ)^m := pow_pos hnpos _
  have hlt : a / 2 * (S.card : ℝ)^m < a * (S.card : ℝ)^m :=
    mul_lt_mul_of_pos_right (by linarith only [ha]) hpow
  exact (not_lt_of_ge hmany') (hcount.trans_lt hlt)
