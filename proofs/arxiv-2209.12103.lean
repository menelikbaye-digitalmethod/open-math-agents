import OMAStatements.S_arxiv_2209_12103

/-!
Write the steps of the Cayley graph as `(x, x ^ 3)` with `x ≠ 0`.

* A triangle gives `y = x + z` and `y ^ 3 = x ^ 3 + z ^ 3`, hence `3 x z (x + z) = 0`, which is
  impossible in `ZMod p` for a prime `p ≠ 3`.
* A common neighbour `w` of `u ≠ v` is `u + (x, x ^ 3)` where, with `(d, e) = v - u`, the number `x`
  satisfies `x ^ 3 - (x - d) ^ 3 = e`, i.e. `3 d x ^ 2 - 3 d ^ 2 x + d ^ 3 - e = 0`. Here `d ≠ 0`
  (otherwise `e = 0` and `u = v`), so this quadratic has at most two roots.
* The neighbours of `u` are the `p - 1` points `u + (x, x ^ 3)`, `x ≠ 0`.
-/

namespace Arxiv220912103

open OMA.S_arxiv_2209_12103 Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem three_ne (hp : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h3 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h3)

theorem cliqueFree (hp : p ≠ 3) : (cubicCayley p).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, ⟨x, hx, hab⟩, ⟨y, hy, hac⟩, ⟨z, hz, hbc⟩, -⟩ := hs
  have e : (y, y ^ 3) = (x, x ^ 3) + (z, z ^ 3) := by
    rw [← hac, ← hab, ← hbc]
    abel
  have e1 : y = x + z := congrArg Prod.fst e
  have e2 : y ^ 3 = x ^ 3 + z ^ 3 := congrArg Prod.snd e
  subst e1
  have key : 3 * (x * z * (x + z)) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp key with h | h
  · exact three_ne hp h
  · exact mul_ne_zero (mul_ne_zero hx hz) hy h

theorem common (hp : p ≠ 3) (u v : ZMod p × ZMod p) (huv : u ≠ v) :
    {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w}.ncard ≤ 2 := by
  by_cases hd : v.1 - u.1 = 0
  · have hempty : {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := hw
      have h1 : w.1 - u.1 = x := congrArg Prod.fst hx
      have h2 : w.2 - u.2 = x ^ 3 := congrArg Prod.snd hx
      have h3 : w.1 - v.1 = y := congrArg Prod.fst hy
      have h4 : w.2 - v.2 = y ^ 3 := congrArg Prod.snd hy
      have hxy : x = y := by linear_combination h3 - h1 + hd
      subst hxy
      apply huv
      ext
      · linear_combination -hd
      · linear_combination h4 - h2
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 2
  · have ha : (3 : ZMod p) * (v.1 - u.1) ≠ 0 := mul_ne_zero (three_ne hp) hd
    have hdeg := natDegree_quadratic (b := -(3 * (v.1 - u.1) ^ 2))
      (c := (v.1 - u.1) ^ 3 - (v.2 - u.2)) ha
    have hP : C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
        + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) ≠ (0 : (ZMod p)[X]) := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      exact absurd hdeg (by decide)
    have hsub : {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w}
        ⊆ (fun x : ZMod p => u + (x, x ^ 3)) ''
          ((C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
            + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) : (ZMod p)[X]).roots.toFinset : Set (ZMod p)) := by
      rintro w ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩
      have h1 : w.1 - u.1 = x := congrArg Prod.fst hx
      have h2 : w.2 - u.2 = x ^ 3 := congrArg Prod.snd hx
      have h3 : w.1 - v.1 = y := congrArg Prod.fst hy
      have h4 : w.2 - v.2 = y ^ 3 := congrArg Prod.snd hy
      have hy' : y = x - (v.1 - u.1) := by linear_combination h1 - h3
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [hy'] at h4
        linear_combination h4 - h2
      · show u + (x, x ^ 3) = w
        rw [← hx]
        abel
    calc {w | (cubicCayley p).Adj u w ∧ (cubicCayley p).Adj v w}.ncard
        ≤ ((fun x : ZMod p => u + (x, x ^ 3)) ''
          ((C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
            + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) : (ZMod p)[X]).roots.toFinset : Set (ZMod p))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ((C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
            + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) : (ZMod p)[X]).roots.toFinset : Set (ZMod p)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = (C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
            + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) : (ZMod p)[X]).roots.toFinset.card :=
          Set.ncard_coe_finset _
      _ ≤ Multiset.card (C (3 * (v.1 - u.1)) * X ^ 2 + C (-(3 * (v.1 - u.1) ^ 2)) * X
            + C ((v.1 - u.1) ^ 3 - (v.2 - u.2)) : (ZMod p)[X]).roots :=
          Multiset.toFinset_card_le _
      _ ≤ 2 := (card_roots' _).trans hdeg.le

theorem degree (u : ZMod p × ZMod p) : {w | (cubicCayley p).Adj u w}.ncard = p - 1 := by
  have hset : {w | (cubicCayley p).Adj u w}
      = (fun x : ZMod p => u + (x, x ^ 3)) '' ({0}ᶜ : Set (ZMod p)) := by
    ext w
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      show u + (x, x ^ 3) = w
      rw [← h]
      abel
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, add_sub_cancel_left _ _⟩
  have hinj : Function.Injective (fun x : ZMod p => u + (x, x ^ 3)) := by
    intro a b hab
    exact congrArg Prod.fst (add_left_cancel hab)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_zmod]

end Arxiv220912103

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_12103.main := by
  intro p _ hp
  exact ⟨Arxiv220912103.cliqueFree hp, fun u v huv => Arxiv220912103.common hp u v huv,
    fun u => Arxiv220912103.degree u⟩
