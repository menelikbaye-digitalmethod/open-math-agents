import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H1_R1

-- Credit: @AmfixXx (Symetria)
-- Separate the elementary uniform quadratic-shell divisor estimate from
-- the packing problem with high weighted repeated-displacement budget.
open Finset
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1

private theorem weighted_fiber_count (U : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ) (g : ℤ × ℤ → ℤ) (L W : ℤ → ℕ)
    (hW : ∀ r ∈ U.image (g ∘ f), ((U.image f).filter fun v => g v = r).card ≤ W r)
    (hL : ∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (g v)) :
    U.card ≤ ∑ r ∈ U.image (g ∘ f), L r * W r := by
  classical
  rw [Finset.card_eq_sum_card_image (g ∘ f) U]
  apply Finset.sum_le_sum
  intro r hr
  let E := U.filter fun e => (g ∘ f) e = r
  let V := (U.image f).filter fun v => g v = r
  have hm : ∀ e ∈ E, f e ∈ V := by
    intro e he
    obtain ⟨heU, her⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f heU, her⟩
  have hc := Finset.card_le_mul_card_image_of_maps_to hm (L r) (by
    intro v hv
    obtain ⟨hvU, hvr⟩ := Finset.mem_filter.mp hv
    have hsub : (E.filter fun e => f e = v) ⊆ (U.filter fun e => f e = v) := by
      intro e he
      obtain ⟨heE, hev⟩ := Finset.mem_filter.mp he
      have heE' : e ∈ E := heE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heE').1, hev⟩
    have hvbound := hL v hvU
    rw [hvr] at hvbound
    exact (Finset.card_le_card hsub).trans hvbound)
  change E.card ≤ L r * W r
  exact hc.trans (Nat.mul_le_mul_left _ (hW r hr))

private theorem norm_pos (d : ℕ) (hd : 0 < d) (v : ℤ × ℤ) (hv : v ≠ 0) :
    0 < v.1^2 + (d : ℤ)*v.2^2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := by
      intro h
      apply hv
      exact Prod.ext hx h
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd' (sq_pos_of_ne_zero hy))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (mul_nonneg hd'.le (sq_nonneg _))

/-- Uniform in the positive squarefree parameter d: primitive solutions
are controlled by roots of -d modulo their primitive norm, with at most
four signed vectors per root. The CRT and square-divisor sum give 8*tau(r). -/
def H1 : Prop :=
  ∀ (d : ℕ), 0 < d → Squarefree d → ∀ (r : ℤ), 0 < r →
    ∀ V : Finset (ℤ × ℤ), (∀ v ∈ V, v.1^2 + (d : ℤ)*v.2^2 = r) →
      V.card ≤ 8 * r.natAbs.divisors.card

/-- Remaining case: even the optimal per-norm multiplicity bounds have
large divisor-weighted mass on ordered within-block displacements. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (d k : ℕ) (F : Finset (Finset (ℤ × ℤ))), 0 < d → Squarefree d → 0 < k →
    (F : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id →
    (∀ T ∈ F, T.card = k ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
    ((F.biUnion id).card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ G : Finset (Finset (ℤ × ℤ)), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    (let S := F.biUnion id
     (∀ A : Finset (ℤ × ℤ), A ⊆ S → S.card ≤ 2*A.card → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      let R := A.image (fun p : ℤ × ℤ => (a*p.1-(d:ℤ)*b*p.2, b*p.1+a*p.2))
      ∀ (g : ℤ) (o : ℤ × ℤ) (B : Finset (ℤ × ℤ)), 0 < g →
        B.image (fun z : ℤ × ℤ => (g*z.1+o.1,g*z.2+o.2)) = R →
        ∀ p ∈ B, ∀ t ∈ B, p.2 < t.2 →
        ∃ z ∈ B, ∃ u ∈ B, (d:ℤ)*(t.2-p.2)*k < (z.1-u.1)^2)) →
    (∀ (G : Finset (Finset (ℤ × ℤ))) (m : Finset (ℤ × ℤ) → ℕ),
      (∑ T ∈ G, max 1 (m T)) ≤ 2*k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ A B Q : Polynomial ℚ,
        A.natDegree ≤ m T ∧ B.natDegree ≤ m T ∧ Q.natDegree ≤ m T ∧
        ∀ x ∈ T, ∃ t : ℚ, Q.eval t ≠ 0 ∧ (x.1:ℚ)*Q.eval t = A.eval t ∧
          (x.2:ℚ)*Q.eval t = B.eval t) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    2 ≤ k →
    let q := fun z : ℤ × ℤ => z.1^2+(d:ℤ)*z.2^2
    let U := F.biUnion fun T => T.offDiag
    let f := fun xy : (ℤ × ℤ) × (ℤ × ℤ) => xy.1-xy.2
    let D := U.image (q ∘ f)
    (∀ L : ℤ → ℕ, (∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (q v)) →
      k^2*(D.card+1) < ∑ r ∈ D, L r * r.natAbs.divisors.card) →
    F.card ≤ C * (((F.biUnion id).offDiag.image fun xy => q (xy.1-xy.2)).card+1)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hshell hhard
  obtain ⟨C,hC⟩ := hhard
  refine ⟨max C 16, ?_⟩
  intro d k F hd hsq hk hdis blocks hcap hlines hwidth hcurves
  let S := F.biUnion id
  let U := F.biUnion fun T => T.offDiag
  let q := fun z : ℤ × ℤ => z.1^2+(d:ℤ)*z.2^2
  let f := fun xy : (ℤ × ℤ) × (ℤ × ℤ) => xy.1-xy.2
  let D := U.image (q ∘ f)
  let Dall := S.offDiag.image (q ∘ f)
  change F.card ≤ max C 16 * (Dall.card+1)
  have hS : S.card = F.card*k := by
    dsimp [S]
    rw [Finset.card_biUnion hdis]
    calc
      _ = ∑ T ∈ F, k := Finset.sum_congr rfl fun T hT => (blocks T hT).1
      _ = _ := by simp
  by_cases hk2 : 2 ≤ k
  · have hUsub : U ⊆ S.offDiag := by
      intro e he
      obtain ⟨T,hT,heT⟩ := Finset.mem_biUnion.mp he
      obtain ⟨he1,he2,hne⟩ := Finset.mem_offDiag.mp heT
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_biUnion.mpr ⟨T,hT,he1⟩,
        Finset.mem_biUnion.mpr ⟨T,hT,he2⟩,hne⟩
    have hDsub : D ⊆ Dall := Finset.image_subset_image hUsub
    have hDis : (F : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun T => T.offDiag) := by
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro e heA heB
      exact (Finset.disjoint_left.mp (hdis hA hB hne))
        (Finset.mem_offDiag.mp heA).1 (Finset.mem_offDiag.mp heB).1
    have hU : U.card = F.card*(k*k-k) := by
      dsimp [U]
      rw [Finset.card_biUnion hDis]
      calc
        _ = ∑ T ∈ F, (k*k-k) := Finset.sum_congr rfl fun T hT => by
          rw [Finset.offDiag_card T, (blocks T hT).1]
        _ = _ := by simp
    by_cases easy : ∃ L : ℤ → ℕ,
        (∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (q v)) ∧
        (∑ r ∈ D, L r * r.natAbs.divisors.card) ≤ k^2*(D.card+1)
    · obtain ⟨L,hL,hbudget⟩ := easy
      have hW : ∀ r ∈ D, ((U.image f).filter fun v => q v = r).card ≤
          8*r.natAbs.divisors.card := by
        intro r hr
        obtain ⟨e,he,her⟩ := Finset.mem_image.mp hr
        have he' := Finset.mem_offDiag.mp (hUsub he)
        have hf : f e ≠ 0 := by
          intro hz
          exact he'.2.2 (sub_eq_zero.mp hz)
        have hpos : 0 < r := by
          rw [← her]
          exact norm_pos d hd (f e) hf
        exact hshell d hd hsq r hpos _ fun v hv => (Finset.mem_filter.mp hv).2
      have hb := weighted_fiber_count U f q L (fun r => 8*r.natAbs.divisors.card) hW hL
      have hsum : (∑ r ∈ D, L r * (8*r.natAbs.divisors.card)) =
          8 * ∑ r ∈ D, L r * r.natAbs.divisors.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      have hUb : U.card ≤ 8*(k^2*(D.card+1)) := by
        change U.card ≤ ∑ r ∈ D, L r * (8*r.natAbs.divisors.card) at hb
        rw [hsum] at hb
        exact hb.trans (Nat.mul_le_mul_left 8 hbudget)
      have hkk : k ≤ k*k := by
        simpa using Nat.mul_le_mul_left k (show 1 ≤ k by omega)
      have h2kk : 2*k ≤ k*k := by
        calc
          2*k = k*2 := by ring
          _ ≤ k*k := Nat.mul_le_mul_left k hk2
      have hhalf : k^2 ≤ 2*(k*k-k) := by
        have hs := Nat.sub_add_cancel hkk
        rw [pow_two]
        omega
      have hcancel : F.card*k^2 ≤ (16*(D.card+1))*k^2 := calc
        _ ≤ F.card*(2*(k*k-k)) := Nat.mul_le_mul_left _ hhalf
        _ = 2*U.card := by rw [hU]; ring
        _ ≤ 2*(8*(k^2*(D.card+1))) := Nat.mul_le_mul_left _ hUb
        _ = _ := by ring
      have hF : F.card ≤ 16*(D.card+1) := by
        apply le_of_not_gt
        intro hlt
        exact (not_lt_of_ge hcancel) (mul_lt_mul_of_pos_right hlt (pow_pos hk 2))
      exact hF.trans (Nat.mul_le_mul (le_max_right C 16) (Nat.add_le_add_right (Finset.card_le_card hDsub) 1))
    · have hhigh : ∀ L : ℤ → ℕ,
          (∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (q v)) →
          k^2*(D.card+1) < ∑ r ∈ D, L r * r.natAbs.divisors.card := by
        intro L hL
        exact lt_of_not_ge (fun hle => easy ⟨L,hL,hle⟩)
      have hh := hC d k F hd hsq hk hdis blocks hcap hlines hwidth hcurves hk2 hhigh
      exact hh.trans (Nat.mul_le_mul_right _ (le_max_left C 16))
  · have hk1 : k = 1 := by omega
    have hsmall : (F.card : ℝ) ≤ Real.exp 1 := by
      change (S.card : ℝ) ≤ Real.exp ((k : ℝ)^2) at hcap
      simpa only [hS, hk1, Nat.mul_one, Nat.cast_one, one_pow] using hcap
    have hFlt : F.card < 3 := by exact_mod_cast (hsmall.trans_lt Real.exp_one_lt_three)
    have hp : 16 ≤ max C 16 * (Dall.card+1) := by
      calc
        16 = 16*1 := by simp
        _ ≤ _ := Nat.mul_le_mul (le_max_right C 16) (by omega)
    exact (by omega : F.card ≤ 16).trans hp

end OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1
