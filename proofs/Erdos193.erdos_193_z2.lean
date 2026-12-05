import FormalConjectures.ErdosProblems.«193»

/-!
# The planar case of Erdős Problem 193 (Gerver and Ramsey, 1979)

Suppose no three points of the walk are collinear. Then every nonzero integer form is at most
two-to-one on the points of the walk. A ray of distinct points with bounded steps is obtained as a
cluster point (in the compact space of sequences inside growing boxes) of shortest chains to far
points; shortest chains are injective. Along the ray every nonzero integer form eventually has a
fixed sign, the normalized ratio has a cluster point, Dirichlet approximation of it gives two
forms of opposite eventual sign, so one form grows sublinearly, which is too slow for a two-to-one
form along distinct points.

Reused from the incumbent proof (credit: @ysanatomic): the overall strategy (injective
bounded-step ray, sparsity of integer projections from non-collinearity, eventual signs of
projections, Dirichlet approximation of a limiting direction, final counting contradiction), the
bound on the steps from the finiteness of S, and the collinearity witness along a level line.
-/

open Filter Set Topology

namespace OMA

lemma cnt (u : ℕ → ℤ) (hu : ∀ i j k, u i = u j → u j = u k → i = j ∨ j = k ∨ i = k)
    (s : Finset ℕ) (c : ℤ) (hs : ∀ n ∈ s, |u n| ≤ c) : s.card ≤ 2 * (2 * c + 1).toNat := by
  have h1 := Finset.card_le_mul_card_image_of_maps_to
      (fun n hn => Finset.mem_Icc.2 (abs_le.1 (hs n hn))) 2 fun v _ => by
    by_contra! h
    obtain ⟨i, hi, j, hj, k, hk, h1, h2, h3⟩ := Finset.two_lt_card.1 h
    simp only [Finset.mem_filter] at hi hj hk
    rcases hu i j k (hi.2.trans hj.2.symm) (hj.2.trans hk.2.symm) with h | h | h <;> omega
  rw [Int.card_Icc] at h1
  omega

lemma sgn (u : ℕ → ℤ) (hu : ∀ i j k, u i = u j → u j = u k → i = j ∨ j = k ∨ i = k)
    (L : ℤ) (hL : ∀ n, |u (n + 1) - u n| ≤ L) :
    (∀ᶠ n in atTop, 0 < u n) ∨ ∀ᶠ n in atTop, u n < 0 := by
  have h0 := (abs_nonneg _).trans (hL 0)
  have : ∀ᶠ n in atTop, L < |u n| := by
    by_contra h
    obtain ⟨s, hs, hc⟩ := (Nat.frequently_atTop_iff_infinite.1 (not_eventually.1 h)).exists_subset_card_eq
      (2 * (2 * L + 1).toNat + 1)
    have := cnt u hu s L fun n hn => not_lt.1 (hs hn)
    omega
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  refine (lt_abs.1 (hN N le_rfl)).imp (fun h => eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    (fun h => eventually_atTop.2 ⟨N, fun n hn => ?_⟩) <;>
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have := lt_abs.1 (hN (n + 1) (by omega))
    have := abs_le.1 (hL n)
    omega

lemma grow (u : ℕ → ℤ) (L : ℤ) (hL : ∀ n, |u (n + 1) - u n| ≤ L) (n : ℕ) :
    |u n - u 0| ≤ n * L := by
  induction n with
  | zero => simp
  | succ n ih => have := abs_sub_le (u (n + 1)) (u n) (u 0); push_cast; linarith [hL n]

end OMA

theorem OMA.solution : type_of% @Erdos193.erdos_193_z2 := by
  intro S hS a ha hinf
  by_contra hno
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ n i, |a (n + 1) i - a n i| ≤ M := by
    obtain ⟨C, hC⟩ := (hS.image fun d : Fin 2 → ℤ => |d 0| + |d 1|).bddAbove
    exact ⟨C, fun n i => le_trans (by fin_cases i <;> simp) (hC ⟨_, ha n, rfl⟩)⟩
  have hM0 := (abs_nonneg _).trans (hM 0 0)
  obtain ⟨B, hBd⟩ : ∃ B : ℕ → Set (Fin 2 → ℤ), ∀ m y,
      y ∈ B m ↔ ∀ i, y i ∈ Icc (a 0 i - m * M) (a 0 i + m * M) := ⟨_, fun _ _ => Iff.rfl⟩
  have hB : ∀ m, (B m).Finite := fun m =>
    (Set.Finite.pi' fun i => finite_Icc (a 0 i - m * M) (a 0 i + m * M)).subset
      fun y hy => (hBd m y).1 hy
  have hBm : ∀ c : ℕ → Fin 2 → ℤ, c 0 = a 0 → (∀ n i, |c (n + 1) i - c n i| ≤ M) →
      ∀ m n, n ≤ m → c n ∈ B m := by
    intro c h0 hc m n hnm
    refine (hBd m _).2 fun i => ?_
    have h1 := abs_le.1 (OMA.grow (fun n => c n i) M (fun n => hc n i) n)
    have h2 : (n : ℤ) * M ≤ m * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hM0
    simp only [h0] at h1
    exact ⟨by linarith, by linarith⟩
  have hP : ∀ m, ∃ c : ℕ → Fin 2 → ℤ, c 0 = a 0 ∧ (∀ n, c n ∈ range a) ∧
      (∀ n i, |c (n + 1) i - c n i| ≤ M) ∧ ∀ n n', n ≤ m → n' ≤ m → c n = c n' → n = n' := by
    intro m
    obtain ⟨s, hs⟩ : ∃ s, a s ∉ B m := by
      by_contra! h
      exact hinf ((hB m).subset (range_subset_iff.2 h))
    have hex : ∃ t, ∃ c : ℕ → Fin 2 → ℤ, c 0 = a 0 ∧ (∀ n, c n ∈ range a) ∧
        (∀ n i, |c (n + 1) i - c n i| ≤ M) ∧ c t ∉ B m :=
      ⟨s, a, rfl, mem_range_self, hM, hs⟩
    obtain ⟨c, h0, hA, hc, ht⟩ := Nat.find_spec hex
    set t := Nat.find hex
    have hmt : m ≤ t := by
      by_contra! h
      exact ht (hBm c h0 hc m _ h.le)
    have sp : ∀ i j, i < j → j ≤ t → c i = c j → False := by
      intro i j hij hj e
      refine Nat.find_min hex (show t - (j - i) < t by omega)
        ⟨fun k => c (if k ≤ i then k else k + (j - i)), by simp [h0], fun k => hA _,
          fun k l => ?_, ?_⟩ <;> dsimp only
      · split_ifs <;>
        first
        | omega
        | exact hc k l
        | (rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]; exact hc _ l)
        | (rw [show k + 1 + (j - i) = j + 1 by omega, show k = i by omega, e]; exact hc j l)
      · split_ifs
        · rwa [show t - (j - i) = i by omega, e, show j = t by omega]
        · rwa [show t - (j - i) + (j - i) = t by omega]
    refine ⟨c, h0, hA, hc, fun n n' hn hn' e => ?_⟩
    rcases lt_trichotomy n n' with h | h | h
    · exact (sp n n' h (by omega) e).elim
    · exact h
    · exact (sp n' n h (by omega) e.symm).elim
  choose P hP0 hPA hPs hPi using hP
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun m => (hB m).isCompact).tendsto_subseq
    (x := P) fun m => mem_univ_pi.2 fun n => hBm (P m) (hP0 m) (hPs m) n n le_rfl
  have E : ∀ n, ∀ᶠ m in atTop, P (φ m) n = b n := fun n => by
    have := tendsto_pi_nhds.1 hlim n
    rwa [nhds_discrete, tendsto_pure] at this
  have hb1 : ∀ n, ((↑) ∘ b n : Fin 2 → ℚ) ∈ range fun n => (↑) ∘ a n := fun n => by
    obtain ⟨m, hm⟩ := (E n).exists
    obtain ⟨y, hy⟩ := hPA (φ m) n
    exact ⟨y, congrArg (fun v => ((↑) ∘ v : Fin 2 → ℚ)) (hy.trans hm)⟩
  have hb2 : ∀ n i, |b (n + 1) i - b n i| ≤ M := fun n i => by
    obtain ⟨m, h1, h2⟩ := ((E n).and (E (n + 1))).exists
    rw [← h1, ← h2]
    exact hPs _ _ _
  have hb3 : ∀ {n n'}, n ≠ n' → ((↑) ∘ b n : Fin 2 → ℚ) ≠ (↑) ∘ b n' := fun {n n'} h e => h <| by
    obtain ⟨m, h1, h2, h3⟩ := ((E n).and ((E n').and (eventually_ge_atTop (n + n')))).exists
    exact hPi _ n n' ((by omega : n ≤ m).trans (hφ.id_le m))
      ((by omega : n' ≤ m).trans (hφ.id_le m)) (h1.trans ((funext fun l => by simpa using congrFun e l).trans h2.symm))
  have hsp : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → ∀ u : ℕ → ℤ, (∀ n, u n = p * b n 0 + q * b n 1) →
      ∀ i j k, u i = u j → u j = u k → i = j ∨ j = k ∨ i = k := by
    intro p q hpq u hu i j k e1 e2
    by_contra! hd
    have hD : (p ^ 2 + q ^ 2 : ℚ) ≠ 0 := by rcases hpq with h | h <;> positivity
    have key : ∀ w, u w = u i →
        ∃ r : ℚ, ((↑) ∘ b w : Fin 2 → ℚ) = r • ![-(q : ℚ), p] +ᵥ (↑) ∘ b i := by
      intro w hw
      have h : (p : ℚ) * b w 0 + q * b w 1 = p * b i 0 + q * b i 1 := by
        exact_mod_cast (hu w).symm.trans (hw.trans (hu i))
      refine ⟨((b w 1 - b i 1) * p - (b w 0 - b i 0) * q) / (p ^ 2 + q ^ 2),
        funext fun l => ?_⟩
      fin_cases l
      · show (b w 0 : ℚ) = _ / _ * -(q : ℚ) + b i 0
        rw [← sub_eq_iff_eq_add, div_mul_eq_mul_div, eq_div_iff hD]
        linear_combination (p : ℚ) * h
      · show (b w 1 : ℚ) = _ / _ * (p : ℚ) + b i 1
        rw [← sub_eq_iff_eq_add, div_mul_eq_mul_div, eq_div_iff hD]
        linear_combination (q : ℚ) * h
    refine hno ⟨_, hb1 i, _, hb1 j, _, hb1 k, hb3 hd.1, hb3 hd.2.1, hb3 hd.2.2,
      (collinear_iff_of_mem (mem_insert _ _)).2 ⟨![-(q : ℚ), p], ?_⟩⟩
    rintro _ (rfl | rfl | rfl)
    exacts [key i rfl, key j e1.symm, key k (e1.trans e2).symm]
  have hd : ∀ p q : ℤ, ∀ u : ℕ → ℤ, (∀ n, u n = p * b n 0 + q * b n 1) →
      ∀ n, |u (n + 1) - u n| ≤ (|p| + |q|) * M := by
    intro p q u hu n
    rw [hu, hu, show p * b (n + 1) 0 + q * b (n + 1) 1 - (p * b n 0 + q * b n 1) =
      p * (b (n + 1) 0 - b n 0) + q * (b (n + 1) 1 - b n 1) by ring, add_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr <;> apply hb2)
  have hg : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → ∀ u : ℕ → ℤ, (∀ n, u n = p * b n 0 + q * b n 1) →
      (∀ᶠ n in atTop, 0 < u n) ∨ ∀ᶠ n in atTop, u n < 0 :=
    fun p q h u hu => OMA.sgn u (hsp p q h u hu) _ (hd p q u hu)
  have hs : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) →
      ∃ s : ℤ, s ≠ 0 ∧ ∀ᶠ n in atTop, 0 < s * (p * b n 0 + q * b n 1) := fun p q h =>
    (hg p q h _ fun n => rfl).elim (fun h => ⟨1, one_ne_zero, by simpa using h⟩)
      fun h => ⟨-1, by norm_num, h.mono fun n h => by linarith⟩
  obtain ⟨s0, hs0, hX⟩ := hs 1 0 (by norm_num)
  obtain ⟨s1, hs1, hY⟩ := hs 0 1 (by norm_num)
  simp only [one_mul, zero_mul, add_zero, zero_add] at hX hY
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ℕ → ℤ, ∀ n, Sq n = s0 * b n 0 + s1 * b n 1 := ⟨_, fun n => rfl⟩
  have hL0 := (abs_nonneg _).trans (hd s0 s1 Sq hSq 0)
  obtain ⟨A, hA⟩ := exists_nat_ge (|Sq 0| + (|s0| + |s1|) * M + 1)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ n, r n = ((s0 * b n 0 : ℤ) : ℝ) / Sq n := ⟨_, fun n => rfl⟩
  have h01 : ∀ᶠ n in atTop, r n ∈ Icc (0 : ℝ) 1 := (hX.and hY).mono fun n h => by
    have h1 : (0 : ℝ) < Sq n := by
      rw [hSq]; exact_mod_cast (by linarith [h.1, h.2] : 0 < s0 * b n 0 + s1 * b n 1)
    rw [hr, mem_Icc, le_div_iff₀ h1, div_le_one h1, zero_mul]
    constructor <;> norm_cast <;> linarith [hSq n, h.1, h.2]
  have hA1 : 0 < 16 * A := by
    have : (1 : ℤ) ≤ A := by linarith [abs_nonneg (Sq 0)]
    omega
  obtain ⟨θ, -, hθ⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently h01.frequently
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ (n := 16 * A) hA1
  have hθ1 : -1 < 8 * (A : ℝ) * (k * θ - j) ∧ 8 * (A : ℝ) * (k * θ - j) < 1 := by
    push_cast at hjk
    rw [le_div_iff₀ (by positivity)] at hjk
    rw [← abs_lt, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * A)]
    linarith [abs_nonneg ((k : ℝ) * θ - j)]
  have hfr : ∃ᶠ n in atTop, -1 < 8 * (A : ℝ) * (k * r n - j) ∧ 8 * (A : ℝ) * (k * r n - j) < 1 :=
    hθ.frequently (((by fun_prop : Continuous fun x : ℝ => 8 * (A : ℝ) * (k * x - j)).tendsto
      θ).eventually (Ioo_mem_nhds hθ1.1 hθ1.2))
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ n, f n = k * (s0 * b n 0) - j * Sq n := ⟨_, fun n => rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G : ℤ → ℕ → ℤ, ∀ e n, G e n = 8 * A * f n + e * Sq n :=
    ⟨_, fun _ _ => rfl⟩
  have hG : ∀ e : ℤ, (e = 1 ∨ e = -1) → (∀ᶠ n in atTop, 0 < G e n) ∨ ∀ᶠ n in atTop, G e n < 0 :=
    fun e he => hg ((8 * A * (k - j) + e) * s0) ((e - 8 * (A * j)) * s1)
      (Or.inr (mul_ne_zero (by omega) hs1)) (G e) fun n => by rw [hGd, hf, hSq]; ring
  have key : ∀ᶠ n in atTop, 0 < G 1 n ∧ G (-1) n < 0 := by
    rcases hG 1 (by norm_num) with h1 | h1 <;> rcases hG (-1) (by norm_num) with h2 | h2
    all_goals try exact h1.and h2
    all_goals
      obtain ⟨n, ⟨g1, g2⟩, ⟨hx, hy⟩, h1n, h2n⟩ :=
        (hfr.and_eventually ((hX.and hY).and (h1.and h2))).exists
      have hS : (0 : ℝ) < Sq n := by
        rw [hSq]; exact_mod_cast (by linarith : 0 < s0 * b n 0 + s1 * b n 1)
      have hRS : r n * Sq n = ((s0 * b n 0 : ℤ) : ℝ) := by
        rw [hr]; exact div_mul_cancel₀ _ hS.ne'
      rify at h1n h2n
      rw [hGd, hf] at h1n h2n
      push_cast at h1n h2n hRS
      have id1 : (A : ℝ) * k * (s0 * b n 0) = A * k * (r n * Sq n) := by rw [hRS]
      nlinarith [mul_pos hS (show (0 : ℝ) < 8 * A * (k * r n - j) + 1 by linarith),
        mul_pos hS (show (0 : ℝ) < 1 - 8 * A * (k * r n - j) by linarith)]
  have nzf : (k - j) * s0 ≠ 0 ∨ -j * s1 ≠ 0 := by
    rcases eq_or_ne j 0 with rfl | h
    · left; simp [hs0, hk.ne']
    · right; simp [h, hs1]
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hX.and hY).and key)
  have hc := OMA.cnt f (hsp _ _ nzf f fun n => by rw [hf, hSq]; ring) (Finset.Ico T (8 * T + 8)) T
    fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
      obtain ⟨-, hp, hm⟩ := hT n h1
      rw [hGd] at hp hm
      have h3 : |8 * (A : ℤ) * f n| < Sq n := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 8 * A)] at h3
      have h4 := (abs_le.1 (OMA.grow Sq _ (hd s0 s1 Sq hSq) n)).2
      by_contra! hc
      have := A.cast_nonneg (α := ℤ)
      linarith [le_abs_self (Sq 0), mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.1 hc) this,
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Sq 0)] : (|s0| + |s1|) * M ≤ A)
          (n.cast_nonneg (α := ℤ)),
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ 8 * T + 7) : (n : ℤ) ≤ 8 * T + 7) this]
  rw [Nat.card_Ico] at hc
  omega
