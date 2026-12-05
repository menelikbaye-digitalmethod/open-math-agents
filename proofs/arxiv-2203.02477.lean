import OMAStatements.S_arxiv_2203_02477
import Mathlib

open Polynomial OMA.S_arxiv_2203_02477

namespace MultiplicityCriteria

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}

lemma order_iff (f : K[X]) (hf : f ≠ 0) (x : K) (r : ℕ) :
    f.rootMultiplicity x = r ↔
      (∀ k < r, (derivative^[k] f).eval x = 0) ∧ (derivative^[r] f).eval x ≠ 0 := by
  constructor
  · rintro rfl
    refine ⟨fun _ hk => isRoot_iterate_derivative_of_lt_rootMultiplicity hk, ?_⟩
    rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero x hf)
  · rintro ⟨hl, hr⟩
    apply le_antisymm
    · exact le_of_not_gt (fun h => hr (isRoot_iterate_derivative_of_lt_rootMultiplicity h))
    · by_contra! h
      exact (by
        rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
        exact mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _))
          (eval_divByMonic_pow_rootMultiplicity_ne_zero x hf) :
        (derivative^[f.rootMultiplicity x] f).eval x ≠ 0) (hl _ h)

lemma derivative_nonzero (p : Bounded K n) (hp : p.1.coeff n ≠ 0) (j : Fin (n+1)) :
    derivative^[j.val] p.1 ≠ 0 := by
  intro he
  have h := congrArg (fun q : K[X] => q.coeff (n-j.val)) he
  rw [coeff_iterate_derivative, Nat.sub_add_cancel (by omega : j.val ≤ n), coeff_zero,
    nsmul_eq_mul] at h
  exact (mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega : j.val ≤ n))) hp) h

lemma jet_apply (p : Bounded K n) (x : K) (d : ℕ) :
    jet n x d p = (derivative^[d] p.1).eval x := by
  change ((derivative ^ d) p.1).eval x = _
  rw [Module.End.pow_apply]

lemma realize_iff (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Realizable x M ↔ ∃ p : zeroSpace x M, ∀ r, required x M r p.1 ≠ 0 := by
  constructor
  · rintro ⟨p, hp, hm⟩
    have h i j := (order_iff _ (derivative_nonzero p hp j) (x i) _).mp (hm i j)
    have hz : p ∈ zeroSpace x M := by
      simp only [zeroSpace, Submodule.mem_iInf, LinearMap.mem_ker, jet_apply]
      intro i j k
      simpa [Function.iterate_add_apply, Nat.add_comm j.val k.val] using (h i j).1 k.val k.isLt
    refine ⟨⟨p,hz⟩, ?_⟩
    rintro (_ | ⟨i,j⟩)
    · exact hp
    · change jet n (x i) (j.val + M i j) p ≠ 0
      simpa [jet_apply, Nat.add_comm j.val, Function.iterate_add_apply] using (h i j).2
  · rintro ⟨⟨p,hp⟩, hall⟩
    have hn : p.1.coeff n ≠ 0 := hall none
    refine ⟨p, hn, fun i j => (order_iff _ (derivative_nonzero p hn j) _ _).mpr ⟨?_, ?_⟩⟩
    · simp only [zeroSpace, Submodule.mem_iInf, LinearMap.mem_ker, jet_apply] at hp
      intro k hk
      simpa [Nat.add_comm j.val, Function.iterate_add_apply] using hp i j ⟨k,hk⟩
    · have h : jet n (x i) (j.val + M i j) p ≠ 0 := hall (some (i,j))
      simpa [jet_apply, Nat.add_comm j.val, Function.iterate_add_apply] using h

lemma rank_iff (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Realizable x M ↔ RankTest x M := by
  rw [realize_iff]
  let W := zeroSpace x M
  constructor
  · rintro ⟨p, hp⟩ r
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hm : p.val ∈ W ⊓ LinearMap.ker (required x M r) := by rw [he]; exact p.prop
    exact hp r hm.2
  · intro hr
    apply Module.Dual.exists_forall_ne_zero_of_forall_exists
      (M := ↥W) (K := K) (fun r => (required x M r).domRestrict W)
    intro r
    by_contra! h
    have he : W ⊓ LinearMap.ker (required x M r) = W :=
      inf_eq_left.mpr (fun p hp => h ⟨p,hp⟩)
    have hlt := hr r
    change Module.finrank K ↥(W ⊓ LinearMap.ker (required x M r)) < Module.finrank K W at hlt
    rw [he] at hlt
    exact (lt_irrefl _) hlt

lemma forbidden_case (x : Fin 2 → K) (hx : Function.Injective x) : ¬Realizable x forbidden := by
  rintro ⟨p, htop, hm⟩
  have h0 := (order_iff _ (derivative_nonzero p htop 0) (x 0) _).mp (hm 0 0)
  have h1 := (order_iff _ (derivative_nonzero p htop 0) (x 1) _).mp (hm 1 0)
  have h2 := (order_iff _ (derivative_nonzero p htop 2) (x 1) _).mp (hm 1 2)
  have ha : p.1.eval (x 0) = 0 := h0.1 0 (by decide)
  have ha' : p.1.derivative.eval (x 0) = 0 := h0.1 1 (by decide)
  have hb : p.1.eval (x 1) = 0 := h1.1 0 (by decide)
  have hb'' : p.1.derivative.derivative.eval (x 1) = 0 := h2.1 0 (by decide)
  let c := degreeLTEquiv K 4 p
  have hp : p.1 = ∑ i : Fin 4, monomial i (c i) :=
    congrArg Subtype.val ((degreeLTEquiv K 4).symm_apply_apply p).symm
  rw [hp] at ha ha' hb hb''
  simp [Fin.sum_univ_succ, eval_monomial] at ha ha' hb hb''
  have hz : (4 : K) * c 3 * (x 1 - x 0)^3 = 0 := by
    linear_combination 2 * ha - 2 * hb + 2 * (x 1 - x 0) * ha' + (x 1 - x 0)^2 * hb''
  have hlead : c 3 ≠ 0 := htop
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hlead)
    (pow_ne_zero _ (sub_ne_zero.mpr (fun he => (by decide : (1 : Fin 2) ≠ 0) (hx he))))) hz

end MultiplicityCriteria

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02477.main := by
  intro K _ _
  refine ⟨fun x M _ => MultiplicityCriteria.rank_iff x M, ?_, ?_,
    MultiplicityCriteria.forbidden_case⟩
  · intro m n M
    simp only [MultiplicityCriteria.rank_iff]
  · unfold Admissible
    decide
