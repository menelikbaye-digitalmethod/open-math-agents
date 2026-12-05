import FormalConjectures.ErdosProblems.«818»

/-!
Solymosi's geometric sum-product bound (Adv. Math. 2009):
reduce to positive elements `P ⊆ A`, bound `mulEnergy P P` by dyadic slope classes,
and inject consecutive-slope point sums into `(P + P) × (P + P)`.
-/

open Finset
open scoped Pointwise

private lemma energy (P : Finset ℤ) (hP : ∀ {x}, x ∈ P → (0 : ℚ) < x) (hP0 : P.Nonempty) :
    #P ^ 2 * #P ^ 2 ≤ #(P * P) * ((Nat.log 2 #P + 1) * (8 * #(P + P) ^ 2)) := by
  refine (le_card_mul_mul_mulEnergy P P).trans (Nat.mul_le_mul_left _ ?_)
  let L (l : ℚ) := {p ∈ P ×ˢ P | (p.2 : ℚ) / p.1 = l}
  let S := (P ×ˢ P).image fun p => (p.2 : ℚ) / p.1
  have hL {l p} (hp : p ∈ L l) : p.1 ∈ P ∧ p.2 ∈ P ∧ (p.2 : ℚ) = l * p.1 := by
    simp only [L, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, (hp.2 ▸ div_mul_cancel₀ _ (hP hp.1.1).ne').symm⟩
  have huniq {l p q} (hp : p ∈ L l) (hq : q ∈ L l) (h : p.1 = q.1) : p = q :=
    Prod.ext h <| Int.cast_injective <| by rw [(hL hp).2.2, (hL hq).2.2, h]
  have hcard (l : ℚ) : #(L l) ≤ #P :=
    card_le_card_of_injOn Prod.fst (fun _ hp => (hL hp).1) fun _ hp _ hq => huniq hp hq
  refine ((card_le_card_of_injOn (t := S.biUnion fun l => L l ×ˢ L l)
    (fun x => ((x.1.2, x.1.1), x.2)) (fun ⟨⟨a, b⟩, c, d⟩ hx => by
      simp [L, S] at hx ⊢
      rcases hx with ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
      exact ⟨⟨hb, ha⟩, ⟨hc, hd⟩, ⟨b, a, ⟨hb, ha⟩, rfl⟩,
        (div_eq_div_iff (hP hc).ne' (hP hb).ne').2 (by exact_mod_cast (mul_comm d b).trans h.symm)⟩)
    fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h => by cases h; rfl).trans card_biUnion_le).trans ?_
  simp only [card_product, ← sq]
  rw [← sum_fiberwise_of_maps_to (g := fun l => Nat.log 2 #(L l))
    (t := range (Nat.log 2 #P + 1))
    fun l _ => mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (hcard l)))]
  refine (sum_le_sum (g := fun _ => 8 * #(P + P) ^ 2) fun k _ => ?_).trans (by simp)
  set D := {l ∈ S | Nat.log 2 #(L l) = k}
  cases hD : #D with
  | zero => simp [card_eq_zero.1 hD]
  | succ m =>
    let e := D.orderEmbOfFin hD
    have hlo (j : Fin (m + 1)) : 2 ^ k ≤ #(L (e j)) := by
      obtain ⟨hS, h⟩ := mem_filter.1 (orderEmbOfFin_mem D hD j)
      obtain ⟨p, hp, hp'⟩ := mem_image.1 hS
      exact h ▸ Nat.pow_log_le_self 2 (card_pos.2 ⟨p, by simp [L, hp, hp']⟩).ne'
    have hsum : ∑ l ∈ D, #(L l) ^ 2 ≤ (m + 1) * (4 * (2 ^ k) ^ 2) :=
      (sum_le_sum (g := fun _ => 4 * (2 ^ k) ^ 2) fun l hl => by
        have := (mem_filter.1 hl).2 ▸ Nat.lt_pow_succ_log_self one_lt_two #(L l)
        rw [pow_succ] at this; nlinarith only [this]).trans (by simp [hD])
    have hst (i : Fin m) := e.strictMono i.castSucc_lt_succ
    have hcone : m * (2 ^ k) ^ 2 ≤ #(P + P) ^ 2 := by
      refine (show m * (2 ^ k) ^ 2 ≤ _ by
        simpa [sq] using sum_le_sum (s := univ) fun (i : Fin m) _ =>
          Nat.mul_le_mul (hlo i.castSucc) (hlo i.succ)).trans ?_
      let f : (i : Fin m) × L (e i.castSucc) × L (e i.succ) → (P + P) × (P + P) :=
        fun ⟨_, ⟨p, hp⟩, ⟨q, hq⟩⟩ =>
          (⟨p.1 + q.1, add_mem_add (hL hp).1 (hL hq).1⟩,
            ⟨p.2 + q.2, add_mem_add (hL hp).2.1 (hL hq).2.1⟩)
      simpa [sq] using Fintype.card_le_of_injective f
        fun ⟨i, ⟨p1, h1p⟩, ⟨q1, h1q⟩⟩ ⟨j, ⟨p2, h2p⟩, ⟨q2, h2q⟩⟩ heq => by
          simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at heq
          have hx : (p1.1 : ℚ) + q1.1 = p2.1 + q2.1 := by exact_mod_cast heq.1
          have hy : (p1.2 : ℚ) + q1.2 = p2.2 + q2.2 := by exact_mod_cast heq.2
          have ⟨hp1, _, e1⟩ := hL h1p; have ⟨hq1, _, f1⟩ := hL h1q
          have ⟨hp2, _, e2⟩ := hL h2p; have ⟨hq2, _, f2⟩ := hL h2q
          have hij : i = j := by
            by_contra h
            rcases lt_or_gt_of_ne h with h | h <;>
              nlinarith only [hx, hy, e1, f1, e2, f2, hP hp1, hP hq1, hP hp2, hP hq2, hst i, hst j,
                e.monotone (Fin.succ_le_castSucc_iff.2 h),
                congrArg (e i.succ * ·) hx, congrArg (e j.succ * ·) hx]
          subst hij
          have hp := huniq h1p h2p (Int.cast_injective (α := ℚ) <| by
            nlinarith only [hy, e1, f1, e2, f2, hst i, congrArg (e i.succ * ·) hx])
          have hq := huniq h1q h2q (by cases hp; omega)
          cases hp; cases hq; rfl
    have h1 := Nat.pow_le_pow_left ((hlo 0).trans ((hcard _).trans (card_le_card_add_left hP0))) 2
    linarith only [hsum, hcone, h1]

theorem OMA.solution : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨(1944 * K ^ 2)⁻¹, by positivity, fun A hA hAK => ?_⟩
  wlog hPN : #{x ∈ A | x < 0} ≤ #{x ∈ A | 0 < x} generalizing A
  · have h2 : #(-A + -A) = #(A + A) := by rw [← neg_add, card_neg]
    simpa [h2, neg_mul_neg] using this (-A) (by simpa) (by simpa [h2]) <| by
      rw [show {x ∈ -A | x < 0} = -{x ∈ A | 0 < x} by ext; simp,
          show {x ∈ -A | 0 < x} = -{x ∈ A | x < 0} by ext; simp, card_neg, card_neg]; omega
  set P := {x ∈ A | 0 < x}
  have hPA : P ⊆ A := filter_subset _ _
  have hAP : #A ≤ 3 * #P := by
    have h1 := (card_le_card (show A ⊆ P ∪ {x ∈ A | x < 0} ∪ {0} from fun _ h => by
      simp [P, h]; omega)).trans (card_union_le _ _)
    have := card_union_le P {x ∈ A | x < 0}
    simp at h1; omega
  have hcore := energy P (fun hx => Int.cast_pos.2 (mem_filter.1 hx).2) (card_pos.1 (by omega))
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hlog : (Nat.log 2 #P : ℝ) + 1 ≤ 3 * Real.log #A := by
    have hL := (Real.log_pow 2 _).symm ▸ Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ Nat.log 2 #P ≤ #A by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans (card_le_card hPA))
    have hl2 := Real.log_le_log (by norm_num) hA2
    nlinarith only [hL, hl2, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 #P)]
  rw [div_le_iff₀ (Real.log_pos (by linarith)), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (#A : ℝ) ^ 2)
  calc (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ (3 * (#P : ℝ)) ^ 4 := by
        rw [← pow_add]; gcongr; exact_mod_cast hAP
    _ = 81 * ((#P : ℝ) ^ 2 * (#P : ℝ) ^ 2) := by ring
    _ ≤ 81 * (#(P * P) * ((Nat.log 2 #P + 1) * (8 * #(P + P) ^ 2))) := by
        gcongr 81 * ?_; exact_mod_cast hcore
    _ ≤ 81 * (#(A * A) * (3 * Real.log #A * (8 * (K * #A) ^ 2))) := by
        gcongr; exact (Nat.cast_le.2 (by gcongr)).trans hAK
    _ = _ := by ring
