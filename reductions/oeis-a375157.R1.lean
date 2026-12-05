import OMAStatements.S_oeis_a375157

-- Reduction of Robert P. P. McKone's OEIS A375157 conjecture.
-- Credit: @i-qedaudit
-- The original Lean statement is due to @ssepic. The determinant observation
-- in desk note #996560 (@nixhound) gives a complementary characterization.
-- The prime-counting argument below follows Solomon W. Golomb, On the Ratio
-- of N to π(N), American Mathematical Monthly 69 (1962), 36–37.

namespace OMA.R_oeis_a375157_R1

open OMA.S_oeis_a375157
open Filter
open scoped BigOperators Classical

/- A pair at base b transfers to t if its left digits fit and each scaled right digit
is integral. Exactly the same number of pairs transfer in the reverse direction.
Among the remaining pairs at n, the positive constant rows summing to n+1 with
first digit at least m have exactly the indicated binomial count. -/
set_option maxHeartbeats 4000000 in
lemma count_comparison {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
  let Dig (b : ℕ) := Matrix (Fin 3) (Fin 3) (Fin b)
  let Sol (b : ℕ) := {p : Dig b × Dig b //
    ∀ i j, ∑ k, ((p.1 i k : ℕ) * (p.2 k j : ℕ)) = b * (p.1 i j : ℕ) + (p.2 i j : ℕ)}
  let Can (b t : ℕ) (x : Sol b) := ∀ i j, (x.1.1 i j : ℕ) < t ∧ b ∣ t * (x.1.2 i j : ℕ)
  let Only (b t : ℕ) := {x : Sol b // ¬ Can b t x}
  let RowForm (b t : ℕ) (p : Sol b) := p.1.2 = p.1.1 ∧ (∀ i j, p.1.1 i j = p.1.1 0 j) ∧
    t ≤ (p.1.1 0 0 : ℕ) ∧ 0 < (p.1.1 0 1 : ℕ) ∧ 0 < (p.1.1 0 2 : ℕ) ∧
    (p.1.1 0 0 : ℕ) + (p.1.1 0 1 : ℕ) + (p.1.1 0 2 : ℕ) = b+1
  let Other (b t : ℕ) := {x : Only b t // ¬ RowForm b t x.1}
  (m ∣ n → a m + (n-m+1).choose 2 ≤ a n) ∧
  (m.Coprime n → Fintype.card (Only m n) = a m-1) ∧
  (a m < a n ↔ Fintype.card (Only m n) < (n-m+1).choose 2 + Fintype.card (Other n m)) := by
  intro Dig Sol Can Only RowForm Other
  let Both (b t : ℕ) := {x : Sol b // Can b t x}
  let Special (b t : ℕ) := {x : Only b t // RowForm b t x.1}
  have rescale {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Sol m) (h : Can m n x) :
      ∃ y : Sol n, (∀ i j, (y.1.1 i j : ℕ) = (x.1.1 i j : ℕ)) ∧
        (∀ i j, m * (y.1.2 i j : ℕ) = n * (x.1.2 i j : ℕ)) := by
    let A : Dig n := fun i j => ⟨(x.1.1 i j : ℕ), (h i j).1⟩
    let B : Dig n := fun i j => ⟨n * (x.1.2 i j : ℕ) / m,
      (Nat.div_lt_iff_lt_mul hm).2 (Nat.mul_lt_mul_of_pos_left (x.1.2 i j).isLt hn)⟩
    have ha (i j : Fin 3) : (A i j : ℕ) = (x.1.1 i j : ℕ) := rfl
    have hb (i j : Fin 3) : m * (B i j : ℕ) = n * (x.1.2 i j : ℕ) :=
      Nat.mul_div_cancel' (h i j).2
    refine ⟨⟨(A, B), ?_⟩, ha, hb⟩
    intro i j
    change (∑ k, (A i k : ℕ) * (B k j : ℕ)) = n * (A i j : ℕ) + (B i j : ℕ)
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      m * (∑ k, (A i k : ℕ) * (B k j : ℕ)) =
          ∑ k, (x.1.1 i k : ℕ) * (m * (B k j : ℕ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [ha]; ring
      _ = n * (∑ k, (x.1.1 i k : ℕ) * (x.1.2 k j : ℕ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [hb]; ring
      _ = m * (n * (A i j : ℕ) + (B i j : ℕ)) := by
        rw [x.2 i j, ha, Nat.mul_add m, hb]
        ring
  have common_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
      Fintype.card (Both m n) ≤ Fintype.card (Both n m) := by
    classical
    have transport (x : Both m n) : ∃ y : Both n m,
        (∀ i j, (y.1.1.1 i j : ℕ) = (x.1.1.1 i j : ℕ)) ∧
        (∀ i j, m * (y.1.1.2 i j : ℕ) = n * (x.1.1.2 i j : ℕ)) := by
      obtain ⟨y, hyA, hyB⟩ := rescale hm hn x.1 x.2
      refine ⟨⟨y, fun i j => ⟨?_, ?_⟩⟩, hyA, hyB⟩
      · rw [hyA]
        exact (x.1.1.1 i j).isLt
      · exact ⟨_, hyB i j⟩
    choose f ha hb using transport
    apply Fintype.card_le_of_injective f
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i j
      apply Fin.ext
      exact (ha x i j).symm.trans ((congrArg (fun z : Both n m => (z.1.1.1 i j : ℕ)) hxy).trans (ha y i j))
    · funext i j
      apply Fin.ext
      apply Nat.eq_of_mul_eq_mul_left hn
      rw [← hb x i j, ← hb y i j, hxy]
  have common_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
      Fintype.card (Both m n) = Fintype.card (Both n m) :=
    le_antisymm (common_le hm hn) (common_le hn hm)
  have split_count (m n : ℕ) :
      Fintype.card (Both m n) + Fintype.card (Only m n) = a m := by
    classical
    change Fintype.card {x : Sol m // Can m n x} +
      Fintype.card {x : Sol m // ¬ Can m n x} = Fintype.card (Sol m)
    rw [Fintype.card_subtype_compl]
    have h := Fintype.card_subtype_le (Can m n)
    omega
  have exclusive_comparison {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
      a m < a n ↔ Fintype.card (Only m n) < Fintype.card (Only n m) := by
    have h₁ := split_count m n
    have h₂ := split_count n m
    have h₃ := common_eq hm hn
    omega
  have special_ext {n m : ℕ} {x y : Special n m}
      (h₀ : (x.1.1.1.1 0 0 : ℕ) = (y.1.1.1.1 0 0 : ℕ))
      (h₂ : (x.1.1.1.1 0 2 : ℕ) = (y.1.1.1.1 0 2 : ℕ)) : x = y := by
    obtain ⟨hxB,hxr,_,_,_,hxs⟩ := x.2
    obtain ⟨hyB,hyr,_,_,_,hys⟩ := y.2
    have ha : x.1.1.1.1 = y.1.1.1.1 := by
      funext i j
      rw [hxr i j, hyr i j]
      apply Fin.ext
      fin_cases j
      · exact h₀
      · change (x.1.1.1.1 0 1 : ℕ) = (y.1.1.1.1 0 1 : ℕ)
        omega
      · exact h₂
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ha (hxB.trans (ha.trans hyB.symm))
  have make_special {m n : ℕ} (hm : 0 < m) (u : Fin (n-m)) (v : Fin (u.val+1)) :
      ∃ y : Special n m, (y.1.1.1.1 0 0 : ℕ) = n-1-u.val ∧ (y.1.1.1.1 0 2 : ℕ) = v.val+1 := by
    have hu := u.isLt
    have hv := v.isLt
    let r : Fin 3 → Fin n := ![⟨n-1-u.val, by omega⟩, ⟨u.val-v.val+1, by omega⟩,
      ⟨v.val+1, by omega⟩]
    let A : Dig n := fun _ j => r j
    have hs : ∑ k, (r k : ℕ) = n+1 := by
      rw [Fin.sum_univ_three]
      change n-1-u.val + (u.val-v.val+1) + (v.val+1) = n+1
      omega
    have sol : ∀ i j, ∑ k, ((A i k : ℕ) * (A k j : ℕ)) = n * (A i j : ℕ) + (A i j : ℕ) := by
      intro i j
      change (∑ k, (r k : ℕ) * (r j : ℕ)) = n * (r j : ℕ) + (r j : ℕ)
      rw [← Finset.sum_mul, hs, Nat.add_mul, Nat.one_mul]
    refine ⟨⟨⟨⟨(A,A), sol⟩, ?_⟩, ?_⟩, rfl, rfl⟩
    · intro hc
      have h₀ := (hc 0 0).1
      change n-1-u.val < m at h₀
      omega
    · refine ⟨rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
      · change m ≤ n-1-u.val
        omega
      · exact Nat.succ_pos _
      · exact Nat.succ_pos _
      · exact (Fin.sum_univ_three (fun k => (r k : ℕ))).symm.trans hs
  have special_card {m n : ℕ} (hm : 0 < m) :
      Fintype.card (Special n m) = (n-m+1).choose 2 := by
    classical
    let T := (u : Fin (n-m)) × Fin (u.val+1)
    have ex (z : T) := make_special hm z.1 z.2
    choose f h₀ h₂ using ex
    have hf : Function.Injective f := by
      rintro ⟨u,v⟩ ⟨w,z⟩ h
      have hfirst := congrArg (fun y : Special n m => (y.1.1.1.1 0 0 : ℕ)) h
      rw [h₀, h₀] at hfirst
      have huv := u.isLt
      have hww := w.isLt
      have he : u = w := Fin.ext (by change n-1-u.val = n-1-w.val at hfirst; omega)
      subst w
      have hlast := congrArg (fun y : Special n m => (y.1.1.1.1 0 2 : ℕ)) h
      rw [h₂, h₂] at hlast
      have hz : v = z := Fin.ext (by change v.val+1 = z.val+1 at hlast; omega)
      subst z
      rfl
    have hsur : Function.Surjective f := by
      intro y
      obtain ⟨_,_,hmin,hpos₁,hpos₂,hs⟩ := y.2
      have hmax := (y.1.1.1.1 0 0).isLt
      let u : Fin (n-m) := ⟨n-1-(y.1.1.1.1 0 0 : ℕ), by omega⟩
      let v : Fin (u.val+1) := ⟨(y.1.1.1.1 0 2 : ℕ)-1, by dsimp [u]; omega⟩
      refine ⟨⟨u,v⟩, special_ext ?_ ?_⟩
      · rw [h₀]
        change n-1-(n-1-(y.1.1.1.1 0 0 : ℕ)) = (y.1.1.1.1 0 0 : ℕ)
        omega
      · rw [h₂]
        change (y.1.1.1.1 0 2 : ℕ)-1+1 = (y.1.1.1.1 0 2 : ℕ)
        omega
    have heq : Fintype.card T = (n-m+1).choose 2 := by
      change Fintype.card ((u : Fin (n-m)) × Fin (u.val+1)) = _
      simp only [Fintype.card_sigma, Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
      have hs (t : ℕ) : (∑ i ∈ Finset.range t, (i+1)) = (t+1).choose 2 := by
        induction t with
        | zero => decide
        | succ t ih =>
          rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (t+1) 1, Nat.choose_one_right]
          exact Nat.add_comm _ _
      exact hs _
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hf, hsur⟩)).symm.trans heq
  have split_exclusive {m n : ℕ} (hm : 0 < m) :
      (n-m+1).choose 2 + Fintype.card (Other n m) = Fintype.card (Only n m) := by
    classical
    rw [← special_card hm]
    change Fintype.card {x : Only n m // RowForm n m x.1} +
      Fintype.card {x : Only n m // ¬ RowForm n m x.1} = Fintype.card (Only n m)
    rw [Fintype.card_subtype_compl]
    have h := Fintype.card_subtype_le (fun x : Only n m => RowForm n m x.1)
    omega
  have common_card_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : m.Coprime n) :
      Fintype.card (Both m n) = 1 := by
    classical
    let zeroMat : Dig m := fun _ _ => ⟨0,hm⟩
    let z : Sol m := ⟨(zeroMat,zeroMat), by simp [zeroMat]⟩
    let zeroBoth : Both m n := ⟨z, fun _ _ => ⟨hn, by simp [z, zeroMat]⟩⟩
    refine Fintype.card_eq_one_iff.mpr ⟨zeroBoth, ?_⟩
    intro x
    have hb (i j : Fin 3) : (x.1.1.2 i j : ℕ) = 0 := by
      have h := hco.dvd_of_dvd_mul_left (x.2 i j).2
      by_contra! hpos
      have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) h
      have hlt := (x.1.1.2 i j).isLt
      omega
    have ha (i j : Fin 3) : (x.1.1.1 i j : ℕ) = 0 := by
      have h := x.1.2 i j
      simp only [hb, Nat.mul_zero, Finset.sum_const_zero, Nat.add_zero] at h
      exact (Nat.mul_eq_zero.mp h.symm).resolve_left (Nat.ne_of_gt hm)
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i j
      exact Fin.ext (ha i j)
    · funext i j
      exact Fin.ext (hb i j)
  have divisible_no_loss {m n : ℕ} (h : m ≤ n) (hd : m ∣ n) :
      Fintype.card (Only m n) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => x.2 (fun i j => ⟨lt_of_lt_of_le (x.1.1.1 i j).isLt h, dvd_mul_of_dvd_left hd _⟩)⟩
  have hn := hm.trans_le hmn
  have hshared := common_eq hm hn
  have hsmall := split_count m n
  have hlarge := split_count n m
  have hrows := split_exclusive (n:=n) hm
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hz := divisible_no_loss hmn hd
    omega
  · intro hc
    have hz := common_card_coprime hm hn hc
    omega
  · rw [exclusive_comparison hm hn, hrows]

/-- Quantitative strict increase along multiples. -/
lemma gap_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hd : m ∣ n) :
    a m + (n-m+1).choose 2 ≤ a n := (count_comparison hm hmn).1 hd

lemma strict_of_dvd {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hd : m ∣ n) :
    a m < a n := by
  have h := gap_of_dvd hm hmn.le hd
  have hpos : 0 < (n-m+1).choose 2 := Nat.choose_pos (by omega)
  omega

lemma prime_count_lt {n : ℕ} (hn : 2 ≤ n) : n.primeCounting < n := by
  calc
    n.primeCounting = (Nat.primesLE n).card := (Nat.primesLE_card_eq_primeCounting _).symm
    _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card (fun _ h =>
      Finset.mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE h, Nat.le_of_mem_primesLE h⟩)
    _ < n := by rw [Nat.card_Icc]; omega

lemma ratio_eventually_exceeds (k : ℕ) : ∃ n : ℕ, 3 ≤ n ∧ k * n.primeCounting ≤ n := by
  have hc : ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤
      (Real.log 4 + 1) * (n : ℝ) / Real.log n := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hl : ∀ᶠ n : ℕ in atTop, (k : ℝ) * (Real.log 4 + 1) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  obtain ⟨n, hc, hl, hn⟩ := (hc.and (hl.and (eventually_ge_atTop (3 : ℕ)))).exists
  refine ⟨n, hn, ?_⟩
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk : (k : ℝ) * (n.primeCounting : ℝ) ≤ n := calc
    _ ≤ (k : ℝ) * ((Real.log 4 + 1) * n / Real.log n) := by gcongr
    _ = ((k : ℝ) * (Real.log 4 + 1)) * n / Real.log n := by ring
    _ ≤ n := by
      apply (div_le_iff₀ hlog).mpr
      calc
        _ ≤ Real.log n * (n : ℝ) := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)
        _ = n * Real.log n := mul_comm _ _
  exact_mod_cast hk

/-- Golomb’s least-crossing argument, using Chebyshev’s upper bound. -/
lemma golomb_at_composite (k : ℕ) (hk : 2 ≤ k) :
    ∃ n : ℕ, 4 ≤ n ∧ ¬ n.Prime ∧ n = k * n.primeCounting := by
  classical
  let h := ratio_eventually_exceeds k
  let n := Nat.find h
  have hs : 3 ≤ n ∧ k * n.primeCounting ≤ n := Nat.find_spec h
  have hthree : (3 : ℕ).primeCounting = 2 := by decide
  have hn : 4 ≤ n := by
    by_contra! hn
    have he : n = 3 := by omega
    rw [he, hthree] at hs
    omega
  have hprev : n - 1 < k * (n-1).primeCounting := by
    have hmin := Nat.find_min h (show n-1 < n by omega)
    by_contra! hle
    exact hmin ⟨by omega, hle⟩
  have hmono := Nat.mul_le_mul_left k (Nat.monotone_primeCounting (Nat.sub_le n 1))
  have he : n = k * n.primeCounting := by omega
  have hx : 2 ≤ n.primeCounting := hthree ▸ Nat.monotone_primeCounting (show 3 ≤ n by omega)
  exact ⟨n, hn, he ▸ Nat.not_prime_mul (by omega) (by omega), he⟩

/-- The original strict inequality holds for arbitrarily large composite bases. -/
lemma infinitely_many_composite_cases (L : ℕ) :
    ∃ n : ℕ, L < n ∧ 4 ≤ n ∧ ¬ n.Prime ∧ n.primeCounting ∣ n ∧ a n.primeCounting < a n := by
  let k := L+2
  obtain ⟨n,hn,hc,he⟩ := golomb_at_composite k (by dsimp [k]; omega)
  have hpos : 0 < n.primeCounting := Nat.pos_of_ne_zero (fun h =>
    (by omega : ¬n ≤ 1) (Nat.primeCounting_eq_zero_iff.mp h))
  have hl : k ≤ n := by
    calc
      k ≤ k * n.primeCounting := Nat.le_mul_of_pos_right _ hpos
      _ = n := he.symm
  have hd : n.primeCounting ∣ n := ⟨k, he.trans (Nat.mul_comm _ _)⟩
  exact ⟨n, by dsimp [k] at hl; omega, hn, hc, hd,
    strict_of_dvd hpos (prime_count_lt (by omega)) hd⟩

/- For coprime bases only the zero pair transfers. Count the remaining pairs
at the larger base after deleting the explicit constant-row family. -/
set_option maxHeartbeats 1000000 in
def H1 : Prop :=
  let Dig (b : ℕ) := Matrix (Fin 3) (Fin 3) (Fin b)
  let Sol (b : ℕ) := {p : Dig b × Dig b //
    ∀ i j, ∑ k, ((p.1 i k : ℕ) * (p.2 k j : ℕ)) = b * (p.1 i j : ℕ) + (p.2 i j : ℕ)}
  let Can (b t : ℕ) (x : Sol b) := ∀ i j, (x.1.1 i j : ℕ) < t ∧ b ∣ t * (x.1.2 i j : ℕ)
  let Only (b t : ℕ) := {x : Sol b // ¬ Can b t x}
  let RowForm (b t : ℕ) (p : Sol b) := p.1.2 = p.1.1 ∧ (∀ i j, p.1.1 i j = p.1.1 0 j) ∧
    t ≤ (p.1.1 0 0 : ℕ) ∧ 0 < (p.1.1 0 1 : ℕ) ∧ 0 < (p.1.1 0 2 : ℕ) ∧
    (p.1.1 0 0 : ℕ) + (p.1.1 0 1 : ℕ) + (p.1.1 0 2 : ℕ) = b+1
  let Other (b t : ℕ) := {x : Only b t // ¬ RowForm b t x.1}
  ∀ n : ℕ, 4 ≤ n → ¬ n.Prime →
    let m := n.primeCounting
    let r := (n-m+1).choose 2
    m.Coprime n → r ≤ a m-1 → a m-1-r < Fintype.card (Other n m)

/- With a proper common divisor, compare only pairs whose digits cannot
be rescaled, after allowing for the same explicitly counted family. -/
set_option maxHeartbeats 1000000 in
def H2 : Prop :=
  let Dig (b : ℕ) := Matrix (Fin 3) (Fin 3) (Fin b)
  let Sol (b : ℕ) := {p : Dig b × Dig b //
    ∀ i j, ∑ k, ((p.1 i k : ℕ) * (p.2 k j : ℕ)) = b * (p.1 i j : ℕ) + (p.2 i j : ℕ)}
  let Can (b t : ℕ) (x : Sol b) := ∀ i j, (x.1.1 i j : ℕ) < t ∧ b ∣ t * (x.1.2 i j : ℕ)
  let Only (b t : ℕ) := {x : Sol b // ¬ Can b t x}
  let RowForm (b t : ℕ) (p : Sol b) := p.1.2 = p.1.1 ∧ (∀ i j, p.1.1 i j = p.1.1 0 j) ∧
    t ≤ (p.1.1 0 0 : ℕ) ∧ 0 < (p.1.1 0 1 : ℕ) ∧ 0 < (p.1.1 0 2 : ℕ) ∧
    (p.1.1 0 0 : ℕ) + (p.1.1 0 1 : ℕ) + (p.1.1 0 2 : ℕ) = b+1
  let Other (b t : ℕ) := {x : Only b t // ¬ RowForm b t x.1}
  ∀ n : ℕ, 4 ≤ n → ¬ n.Prime →
    let m := n.primeCounting
    let r := (n-m+1).choose 2
    let lost := Fintype.card (Only m n)
    ¬ m.Coprime n → ¬ m ∣ n → r ≤ lost → lost-r < Fintype.card (Other n m)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375157.main := by
  intro h₁ h₂ n hn hc
  have hfour : 4 ≤ n := by
    by_contra! hh
    interval_cases n <;> norm_num at *
  have hpos : 0 < n.primeCounting := Nat.pos_of_ne_zero (fun h =>
    (by omega : ¬n ≤ 1) (Nat.primeCounting_eq_zero_iff.mp h))
  have hlt := prime_count_lt hn
  by_cases hd : n.primeCounting ∣ n
  · exact strict_of_dvd hpos hlt hd
  obtain ⟨_, hcop, hcount⟩ := count_comparison hpos hlt.le
  apply hcount.mpr
  have finish (lost allowance rest : ℕ) (h : allowance ≤ lost → lost-allowance < rest) :
      lost < allowance+rest := by
    by_cases hh : allowance ≤ lost
    · have := h hh
      omega
    · omega
  by_cases hco : n.primeCounting.Coprime n
  · rw [hcop hco]
    exact finish _ _ _ (h₁ n hfour hc hco)
  · exact finish _ _ _ (h₂ n hfour hc hco hd)

end OMA.R_oeis_a375157_R1
