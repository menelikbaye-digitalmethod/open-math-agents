import FormalConjectures.ErdosProblems.«787»

/-!
Ruzsa's construction. Points are pairs `(i, x)` with layer `i` and `x` in an integer box,
embedded in `ℝ` by `2 ^ i • (1, x)` through an injective `ℚ`-linear map into `ℝ`. Two
distinct points of the same layer and same parity class sum to the point `(i + 1, midpoint)`,
which has strictly smaller weight `i + 2 * ‖x‖²`. A set of the required size squeezed between
two consecutive weight levels then has sum-avoiding subsets of size at most the number of
classes. Reused from the incumbent (credit @Genbox): the dyadic layer construction, the weight
`i + 2 * ‖x‖²`, the parity-class pigeonhole and the midpoint sum.
-/

open Finset Real

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.ruzsa := by
  classical
  have hw : ∀ {k} (x : Fin k → ℤ), 0 ≤ x ⬝ᵥ x := fun x => sum_nonneg fun _ _ => mul_self_nonneg _
  have key : ∀ n k : ℕ, n ≤ (4 ^ k) ^ k → Erdos787.g ℝ n ≤ 128 ^ k := by
    intro n k hn
    obtain ⟨f, hf⟩ := Module.le_rank_iff_exists_linearMap.1
      (show ((k + 1 : ℕ) : Cardinal) ≤ Module.rank ℚ ℝ by
        rw [rank_rat_real]; exact (Cardinal.nat_lt_continuum _).le)
    let φ : ℕ × (Fin k → ℤ) → ℝ := fun p => f ((2 : ℚ) ^ p.1 • Fin.cons 1 fun j => (p.2 j : ℚ))
    have hφ : φ.Injective := by
      rintro ⟨i, x⟩ ⟨l, y⟩ h
      have := hf h
      simp [funext_iff, Fin.forall_fin_succ] at this
      obtain ⟨rfl, h⟩ := this
      simpa [funext_iff] using h
    let w : ℕ × (Fin k → ℤ) → ℕ := fun p => p.1 + 2 * (p.2 ⬝ᵥ p.2).toNat
    let box := Fintype.piFinset fun _ : Fin k => Ico 0 ((4 ^ k : ℕ) : ℤ)
    let S : ℕ → Finset (ℕ × (Fin k → ℤ)) := fun j => (range (64 ^ k) ×ˢ box).filter (w · < j)
    have hb : ∀ x ∈ box, 2 * (x ⬝ᵥ x).toNat < 64 ^ k := fun x hx => by
      have h1 : (x ⬝ᵥ x).toNat ≤ k * 16 ^ k := Int.toNat_le.2 <|
        (sum_le_card_nsmul univ (fun j => x j * x j) ((16 ^ k : ℕ) : ℤ) fun j _ => by
          have := mem_Ico.1 (Fintype.mem_piFinset.1 hx j)
          exact (mul_le_mul this.2.le this.2.le this.1 (by positivity)).trans_eq
            (by push_cast; rw [← mul_pow]; norm_num)).trans_eq (by simp)
      have h2 : 2 * k * 16 ^ k < 64 ^ k := by
        have := Nat.lt_two_pow_self (n := 2 * k)
        rw [pow_mul] at this
        norm_num at this
        calc 2 * k * 16 ^ k < 4 ^ k * 16 ^ k := by gcongr
          _ = 64 ^ k := by rw [← mul_pow]; norm_num
      nlinarith
    have hR : n ≤ #(S (64 ^ k)) := hn.trans <| by
      calc (4 ^ k) ^ k = #box := by
            simp only [box, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
              prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card_of_injOn (Prod.mk 0)
          (fun x hx => mem_filter.2 ⟨mem_product.2 ⟨by simp, hx⟩, by simpa [w] using hb x hx⟩)
          fun _ _ _ _ h => (Prod.mk.inj h).2
    obtain ⟨j, hj, hmin⟩ := Nat.findX (p := fun j => n ≤ #(S j)) ⟨_, hR⟩
    have hj64 : j ≤ 64 ^ k := not_lt.1 fun h => hmin _ h hR
    obtain ⟨A, h1, h2, hA⟩ := exists_subsuperset_card_eq (s := S (j - 1)) (t := S j)
      (fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, by have := (mem_filter.1 hp).2; omega⟩)
      (by rcases j with _ | j; · simp [S]
          · simpa using (not_le.1 (hmin j (by omega))).le) hj
    refine csSup_le' fun m hm => ?_
    obtain ⟨B, hB, hmB, hd⟩ := hm (A.image φ) (by rw [card_image_of_injective _ hφ, hA])
    obtain ⟨C, hC, rfl⟩ := subset_image_iff.1 hB
    refine hmB.trans (card_image_le.trans (not_lt.1 fun hlt => ?_))
    obtain ⟨⟨i, x⟩, hp, ⟨l, y⟩, hq, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (t := range (64 ^ k) ×ˢ (univ : Finset (Fin k → ZMod 2))) (by simpa [← mul_pow] using hlt)
      (f := fun p => (p.1, fun j => (p.2 j : ZMod 2)))
      fun p hp => mem_product.2 ⟨(mem_product.1 (mem_filter.1 (h2 (hC hp))).1).1, mem_univ _⟩
    simp only [Prod.mk.injEq, funext_iff] at he
    obtain ⟨rfl, he⟩ := he
    choose u hu using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (he j)
    obtain rfl : y = x + u + u := funext fun j => by have := hu j; simp at this ⊢; omega
    have hu0 : u ⬝ᵥ u ≠ 0 := fun h => hne (by simp [dotProduct_self_eq_zero.1 h])
    have hid : x ⬝ᵥ x + (x + u + u) ⬝ᵥ (x + u + u) = 2 * ((x + u) ⬝ᵥ (x + u)) + 2 * (u ⬝ᵥ u) := by
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm u x]; ring
    have hp' := mem_filter.1 (h2 (hC hp))
    have hq' := mem_filter.1 (h2 (hC hq))
    simp only [mem_product, mem_range, Fintype.mem_piFinset, mem_Ico, Pi.add_apply, box, w]
      at hp' hq'
    have := hp'.2; have := hq'.2; have := hw x; have := hw (x + u + u); have := hw (x + u); have := hw u
    refine (Erdos787.disjoint_restrictedSumset_iff _ _).1 hd _ (mem_image_of_mem φ hp) _
      (mem_image_of_mem φ hq) (hφ.ne hne) (mem_image.2 ⟨(i + 1, x + u), h1 (mem_filter.2
        ⟨mem_product.2 ⟨mem_range.2 (by omega), Fintype.mem_piFinset.2 fun a => mem_Ico.2
          (by have := hp'.1.2 a; have := hq'.1.2 a; simp only [Pi.add_apply]; omega)⟩,
         show i + 1 + 2 * ((x + u) ⬝ᵥ (x + u)).toNat < j - 1 by omega⟩), ?_⟩)
    simp only [φ, ← map_add, ← smul_add]
    congr 1
    ext a
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [pow_succ] <;> ring

  refine ⟨254, by norm_num, ?_⟩
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn
  have h1 : (1 : ℝ) ≤ √(log n) := one_le_sqrt.2 hn
  have hk := Nat.le_ceil (√(log n))
  have ht := Nat.ceil_lt_add_one (sqrt_nonneg (log n))
  generalize ⌈√(log n)⌉₊ = k at hk ht
  have hk2 := (sqrt_le_left (Nat.cast_nonneg _)).1 hk
  have hn' : (n : ℝ) ≤ (4 ^ k) ^ k := calc
    (n : ℝ) ≤ exp (k * k) := (le_exp_log _).trans (exp_le_exp.2 (by nlinarith))
    _ = (exp 1 ^ k) ^ k := by rw [exp_one_pow, exp_nat_mul]
    _ ≤ (4 ^ k) ^ k := by gcongr; linarith [exp_one_lt_d9]
  calc (Erdos787.g ℝ n : ℝ) ≤ (128 : ℝ) ^ k := by exact_mod_cast key n k (by exact_mod_cast hn')
    _ ≤ exp 127 ^ k := by gcongr; linarith [add_one_le_exp (127 : ℝ)]
    _ = exp (k * 127) := (exp_nat_mul _ _).symm
    _ ≤ exp (254 * √(log n)) := exp_le_exp.2 (by linarith)
