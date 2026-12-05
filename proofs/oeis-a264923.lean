import OMAStatements.S_oeis_a264923
import Mathlib
import Mathlib.RingTheory.PowerSeries.Expand

/-!
Proof for OEIS A264923: the number of multisets of positive triples `(r, g, b)` with total size
`n` is the coefficient of `x^n` in `1 / Product_{j>=0} (1 - x^(j+3))^((j+1)*(j+2)/2)`.

* `(1 - x^w)^(-1)` is the series `G w` whose coefficients are `1` on multiples of `w`.
* There are exactly `(j+1)*(j+2)/2` triples of positive integers of size `j + 3` (`card_F`), so the
  truncated product equals the product of `G (size t)` over the finite set `T n` of triples of size
  less than `n + 3`.
* By `PowerSeries.coeff_prod` the coefficient of `x^n` counts the functions `l` on `T n` with sum
  `n` and `size t ∣ l t`; these are in bijection with the multisets (`l t = count t * size t`).
-/

namespace OMA.A264923Proof

open PowerSeries OMA.S_oeis_a264923

/-- geometric series in `x^w` -/
noncomputable def G (w : ℕ) : ℚ⟦X⟧ := mk fun k => if w ∣ k then 1 else 0

theorem G_mul (w : ℕ) (hw : 0 < w) : G w * (1 - X ^ w) = 1 := by
  have h : expand w hw.ne' (mk 1 : ℚ⟦X⟧) = G w := by
    ext k
    simp [G, coeff_expand]
  simpa only [map_mul, map_sub, map_one, h, expand_X (R := ℚ) w hw.ne'] using
    congrArg (expand w hw.ne') (mk_one_mul_one_sub_eq_one ℚ)

theorem inv_eq (w : ℕ) (hw : 0 < w) : ((1 - X ^ w : ℚ⟦X⟧)⁻¹) = G w := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · exact G_mul w hw
  · simp [map_sub, hw.ne']

theorem coeff_G (w k : ℕ) : coeff k (G w) = if w ∣ k then 1 else 0 := coeff_mk _ _

def F (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.HasAntidiagonal.antidiagonal (m - 3)).sigma (fun p => Finset.HasAntidiagonal.antidiagonal p.2)).image
    (fun x => (x.1.1 + 1, x.2.1 + 1, x.2.2 + 1))

theorem card_F (j : ℕ) : (F (j + 3)).card = (j + 1) * (j + 2) / 2 := by
  rw [F, Finset.card_image_of_injOn]
  · rw [Finset.card_sigma]
    simp only [Finset.Nat.card_antidiagonal, Nat.add_sub_cancel]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => p.2 + 1)]
    simp only [Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => a + 1)]
    have h := Finset.sum_range_id (j + 2)
    rw [Finset.sum_range_succ', Nat.add_zero, show j + 2 - 1 = j + 1 by omega,
      Nat.mul_comm] at h
    simpa using h
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h' e
    simp at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have : a = a' := by omega
    have : c = c' := by omega
    have : d = d' := by omega
    have : b = b' := by omega
    subst_vars; rfl

theorem mem_F (m : ℕ) (hm : 3 ≤ m) (t : ℕ × ℕ × ℕ) : t ∈ F m ↔ IsPart t ∧ size t = m := by
  obtain ⟨x, y, z⟩ := t
  simp only [F, Finset.mem_image, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
    IsPart, size, Sigma.exists, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i, r, k, l, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨x - 1, y - 1 + (z - 1), y - 1, z - 1, ⟨by omega, rfl⟩, by omega, by omega, by omega⟩

/-- The colored parts of size at most `n + 2`. -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (Finset.range n).biUnion (fun j => F (j + 3))

theorem mem_T (n : ℕ) (t : ℕ × ℕ × ℕ) : t ∈ T n ↔ IsPart t ∧ size t < n + 3 := by
  simp only [T, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, ht⟩
    rw [mem_F _ (by omega)] at ht
    exact ⟨ht.1, by omega⟩
  · rintro ⟨h1, h2⟩
    have : 3 ≤ size t := by
      obtain ⟨x, y, z⟩ := t
      simp only [IsPart, size] at h1 ⊢
      omega
    refine ⟨size t - 3, by omega, ?_⟩
    rw [mem_F _ (by omega)]
    exact ⟨h1, by omega⟩

theorem size_pos_of_mem_T {n : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ T n) : 0 < size t := by
  rw [mem_T] at h
  obtain ⟨x, y, z⟩ := t
  simp only [IsPart, size] at h ⊢
  omega

theorem prod_eq (n : ℕ) :
    ∏ j ∈ Finset.range n, ((1 - X ^ (j + 3) : ℚ⟦X⟧)⁻¹) ^ ((j + 1) * (j + 2) / 2)
      = ∏ t ∈ T n, G (size t) := by
  rw [T, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [inv_eq _ (by omega), ← card_F j, ← Finset.prod_const]
    refine Finset.prod_congr rfl (fun t ht => ?_)
    rw [mem_F _ (by omega)] at ht
    rw [ht.2]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hi hj
    rw [mem_F _ (by omega)] at hi hj
    omega

theorem coeff_eq (n : ℕ) : a n =
    (((Finset.finsuppAntidiag (T n) n).filter (fun l => ∀ t ∈ T n, size t ∣ l t)).card : ℚ) := by
  rw [a, prod_eq, coeff_prod]
  simp only [coeff_G]
  simp only [Finset.prod_boole]
  rw [Finset.sum_boole]

/-- The multiset of parts read off from multiplicities `l t / size t`. -/
noncomputable def φ (n : ℕ) (l : (ℕ × ℕ × ℕ) →₀ ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  ∑ t ∈ T n, (l t / size t) • ({t} : Multiset (ℕ × ℕ × ℕ))

theorem count_φ (n : ℕ) (l : (ℕ × ℕ × ℕ) →₀ ℕ) (t : ℕ × ℕ × ℕ) :
    (φ n l).count t = if t ∈ T n then l t / size t else 0 := by
  rw [φ, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem sizeSum_φ (n : ℕ) (l : (ℕ × ℕ × ℕ) →₀ ℕ) :
    ((φ n l).map size).sum = ∑ t ∈ T n, (l t / size t) * size t := by
  let σ : Multiset (ℕ × ℕ × ℕ) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom size)
  have hσ : ∀ s : Multiset (ℕ × ℕ × ℕ), (s.map size).sum = σ s := fun _ => rfl
  rw [hσ, φ, map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [map_nsmul, ← hσ]
  simp

theorem count_eq (n : ℕ) : count n =
    ((Finset.finsuppAntidiag (T n) n).filter (fun l => ∀ t ∈ T n, size t ∣ l t)).card := by
  set L := (Finset.finsuppAntidiag (T n) n).filter (fun l => ∀ t ∈ T n, size t ∣ l t)
  have hS : {s : Multiset (ℕ × ℕ × ℕ) | (∀ t ∈ s, IsPart t) ∧ (s.map size).sum = n}
      = ((L.image (φ n) : Finset _) : Set _) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hp, hsum⟩
      have hT : ∀ t ∈ s, t ∈ T n := by
        intro t ht
        rw [mem_T]
        refine ⟨hp t ht, ?_⟩
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem size ht)
        omega
      let l : (ℕ × ℕ × ℕ) →₀ ℕ := Finsupp.onFinset (T n) (fun t => s.count t * size t)
        (by
          intro t ht
          apply hT
          by_contra h
          rw [Multiset.count_eq_zero.mpr h, zero_mul] at ht
          exact ht rfl)
      have hl : ∀ t, l t = s.count t * size t := fun t => rfl
      refine ⟨l, ?_, ?_⟩
      · simp only [L, Finset.mem_filter, Finset.mem_finsuppAntidiag]
        refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun t _ => ?_⟩
        · refine Eq.trans ?_ hsum
          rw [Finset.sum_multiset_map_count]
          simp only [hl, smul_eq_mul]
          symm
          apply Finset.sum_subset
          · intro t ht
            exact hT t (Multiset.mem_toFinset.mp ht)
          · intro t _ ht
            rw [Multiset.mem_toFinset] at ht
            rw [Multiset.count_eq_zero.mpr ht, zero_mul]
        · rw [hl]; exact dvd_mul_left _ _
      · ext t
        rw [count_φ]
        split_ifs with ht
        · rw [hl, Nat.mul_div_cancel _ (size_pos_of_mem_T ht)]
        · symm
          rw [Multiset.count_eq_zero]
          exact fun h => ht (hT t h)
    · rintro ⟨l, hl, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      obtain ⟨⟨hsum, hsupp⟩, hdvd⟩ := hl
      constructor
      · intro t ht
        rw [← Multiset.count_pos, count_φ] at ht
        split_ifs at ht with h
        · exact ((mem_T n t).mp h).1
        · omega
      · rw [sizeSum_φ]
        refine Eq.trans ?_ hsum
        refine Finset.sum_congr rfl (fun t ht => ?_)
        exact Nat.div_mul_cancel (hdvd t ht)
  rw [count, hS, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro l hl l' hl' e
  simp only [L, Finset.coe_filter, Finset.mem_finsuppAntidiag, Set.mem_ofPred_eq] at hl hl'
  ext t
  by_cases ht : t ∈ T n
  · have h1 := congrArg (Multiset.count t) e
    simp only [count_φ, if_pos ht] at h1
    rw [← Nat.div_mul_cancel (hl.2 t ht), ← Nat.div_mul_cancel (hl'.2 t ht), h1]
  · have a1 : t ∉ l.support := fun h => ht (hl.1.2 h)
    have a2 : t ∉ l'.support := fun h => ht (hl'.1.2 h)
    rw [Finsupp.notMem_support_iff] at a1 a2
    rw [a1, a2]

theorem main' : ∀ n : ℕ, (count n : ℚ) = a n := by
  intro n
  rw [coeff_eq, count_eq]

end OMA.A264923Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264923.main := OMA.A264923Proof.main'
