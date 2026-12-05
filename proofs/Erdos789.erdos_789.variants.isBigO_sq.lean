import FormalConjectures.ErdosProblems.«789»

/-!
Straus's bound (Straus 1966): `h n = O(√n)`. Take `A = {0, ..., n - 1}` and suppose `B ⊆ A` has at
least `3 q` elements, `q = 4 ⌊√n⌋`. With `e 0 < e 1 < ...` elements of `B`, for `u < q` and `t < q ^ 2`
let `T (u, t)` be the `(q + u)`-set `{e (r + ⌊(t + r) / q⌋) : r < q + u}`. For fixed `u` its sum is
strictly increasing in `t`, and for distinct `u` the sums differ by hypothesis, so `q ^ 3` distinct
sums lie in `[0, 2 q n]`, which is impossible.

Reused from the incumbent proof: testing on an interval of `n` consecutive integers; using that sums
of subsets of `B` of different sizes are distinct; having quadratically many distinct sums of
subsets of each fixed size (there by induction on `B`, deleting the maximum; here by the explicit
chain above); comparing the resulting cubic number of sums with an interval of length `O(q n)`; the
bound of a sum by size times `n`; and the opening reduction (`isBigO` with an explicit constant,
eventually `n ≥ 1`, norms removed).
-/

open Finset in
theorem OMA.solution : type_of% @Erdos789.erdos_789.variants.isBigO_sq := by
  refine .of_bound 12 ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Real.norm_natCast, Real.norm_of_nonneg (by simp)]
  refine (Nat.cast_le.2 (csSup_le' fun m hm => ?_ : _ ≤ 12 * n.sqrt)).trans
    (by push_cast; linarith [Real.nat_sqrt_le_real_sqrt (a := n)])
  obtain ⟨B, hA, hm, hB⟩ := hm (Ico 0 n) (by simp)
  by_contra!
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * n.sqrt := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (3 * q) ↪o ℤ, ∀ i, e i ∈ B := ⟨_, B.orderEmbOfCardLe_mem (by omega)⟩
  let T (p : Fin q × Fin (q * q)) := univ.map ((OrderEmbedding.ofStrictMono
    (fun r : Fin (q + p.1) => (⟨r + (p.2.1 + r) / q, by
      have : (p.2.1 + r) / q < q + 2 := Nat.div_lt_of_lt_mul (by nlinarith [p.2.2, r.2, p.1.2])
      omega⟩ : Fin (3 * q)))
    fun r s h => Nat.add_lt_add_of_lt_of_le h (Nat.div_le_div_right (Nat.add_le_add_left h.le _))).trans
      e).toEmbedding
  have hT p : T p ⊆ B := by simp [T, subset_iff, he]
  have hc p : #(T p) = q + p.1 := by simp [T]
  have h0 p : (T p).Nonempty := card_pos.1 (hc p ▸ Nat.add_pos_left p.1.pos _)
  have hI p x (h : x ∈ T p) := mem_Ico.1 (hA (hT p h))
  have key := card_le_card_of_injOn (s := univ) (t := Icc 0 ↑(2 * q * n))
    (∑ x ∈ T ·, x)
    (fun p _ => mem_Icc.2 ⟨sum_nonneg fun x h => (hI p x h).1,
      (sum_le_card_nsmul _ _ _ fun x h => (hI p x h).2.le).trans (by
        rw [hc, nsmul_eq_mul]; exact mod_cast Nat.mul_le_mul_right n (by omega))⟩)
    (by
      rintro ⟨u, t⟩ - ⟨v, s⟩ - h
      obtain rfl : u = v := Fin.ext (by simpa [hc] using hB _ (hT _) _ (hT _) (h0 _) (h0 _) h)
      refine congrArg _ (StrictMono.injective (f := fun t => ∑ x ∈ T (u, t), x) (fun t s h => ?_) h)
      have h : t.1 < s := h
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (Nat.lt_mul_div_succ t u.pos)
      simp only [T, sum_map]
      exact sum_lt_sum (fun r _ => e.monotone (add_le_add_right (Nat.div_le_div_right
        (Nat.add_le_add_right h.le _)) _)) ⟨⟨r, Nat.lt_add_right _ (by nlinarith [Nat.mul_div_le t q])⟩,
          mem_univ _, e.strictMono (add_lt_add_right ((Nat.div_lt_of_lt_mul hr.ge).trans_le
            ((Nat.le_div_iff_mul_le u.pos).2 (by linarith : (t / q + 1) * q ≤ _))) _)⟩)
  rw [Int.card_Icc, sub_zero, Int.toNat_natCast_add_one] at key
  simp at key
  have : 2 * n + 2 ≤ q * q := by nlinarith [n.sqrt_le_add, n.sqrt_pos.2 hn]
  nlinarith
