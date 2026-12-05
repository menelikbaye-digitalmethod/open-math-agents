import OMAStatements.S_oeis_a382357

namespace V2Proof

open OMA.S_oeis_a382357

/-- Adjacent to level `p`: valuation `p + 1` or `p - 1`. -/
def Adj (p x : ℕ) : Prop := padicValNat 2 x = p + 1 ∨ padicValNat 2 x + 1 = p

theorem v_form (j k : ℕ) : padicValNat 2 ((2 * j + 1) * 2 ^ k) = k := by
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  omega

theorem form_of_v (x : ℕ) (hx : 0 < x) : ∃ j, x = (2 * j + 1) * 2 ^ padicValNat 2 x := by
  obtain ⟨e, m, hm, hxe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.1 hx) 2
    (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  refine ⟨j, ?_⟩
  have e1 : x = (2 * j + 1) * 2 ^ e := by rw [hxe]; ring
  have e2 : padicValNat 2 x = e := by rw [e1]; exact v_form j e
  rw [e2]
  exact e1

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, a i ≠ x) ∧
    ∀ _h : 0 < n, (padicValNat 2 x = padicValNat 2 (a (n - 1)) + 1 ∨
      padicValNat 2 x + 1 = padicValNat 2 (a (n - 1)))}

theorem a_def (n : ℕ) : a n = sInf (Sset n) := by
  rw [a]
  rfl

theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem Sset_nonempty (n : ℕ) : (Sset n).Nonempty := by
  refine ⟨(2 * (∑ t ∈ Finset.range n, a t) + 1) * 2 ^ (padicValNat 2 (a (n - 1)) + 1),
    by positivity, ?_, ?_⟩
  · intro i hi
    have h1 := le_sum n i i.isLt
    have h2 : 1 ≤ 2 ^ (padicValNat 2 (a (n - 1)) + 1) := Nat.one_le_two_pow
    have h3 : (2 * (∑ t ∈ Finset.range n, a t) + 1) * 1 ≤
        (2 * (∑ t ∈ Finset.range n, a t) + 1) * 2 ^ (padicValNat 2 (a (n - 1)) + 1) :=
      Nat.mul_le_mul_left _ h2
    omega
  · intro _
    left
    exact v_form _ _

theorem a_mem (n : ℕ) : a n ∈ Sset n := by
  rw [a_def]
  exact Nat.sInf_mem (Sset_nonempty n)

theorem a_pos (n : ℕ) : 0 < a n := (a_mem n).1

theorem a_ne {i n : ℕ} (h : i < n) : a i ≠ a n := (a_mem n).2.1 ⟨i, h⟩

theorem a_inj : Function.Injective a := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne h1 h
  · exact a_ne h1 h.symm

theorem a_adj (n : ℕ) : Adj (padicValNat 2 (a n)) (a (n + 1)) := by
  have h := (a_mem (n + 1)).2.2 (Nat.succ_pos n)
  simpa [Adj] using h

theorem a_min (n x : ℕ) (hx : 0 < x) (hnew : ∀ i, i ≤ n → a i ≠ x)
    (hadj : Adj (padicValNat 2 (a n)) x) : a (n + 1) ≤ x := by
  rw [a_def]
  apply Nat.sInf_le
  refine ⟨hx, fun i => hnew i (by have := i.isLt; omega), fun _ => ?_⟩
  simpa [Adj] using hadj

/-- The level of the `n`-th term. -/
noncomputable def L (n : ℕ) : ℕ := padicValNat 2 (a n)

theorem a_zero : a 0 = 1 := by
  rw [a_def]
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨by norm_num, fun i => i.elim0, fun h => absurd h (lt_irrefl 0)⟩
  · have := a_pos 0
    rw [a_def] at this
    omega

theorem L_zero : L 0 = 0 := by
  unfold L
  rw [a_zero]
  simp

theorem L_step (n : ℕ) : L (n + 1) = L n + 1 ∨ L (n + 1) + 1 = L n := a_adj n

/-- If level `k` is visited infinitely often, every positive integer adjacent to it occurs. -/
theorem appears_of_inf (k : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k) (x : ℕ) (hx : 0 < x)
    (hadj : Adj k x) : ∃ n, a n = x := by
  by_contra hno
  push Not at hno
  have hS : {n | L n = k}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hL⟩ := hinf (B + 1)
    have := hB hL
    omega
  have hinj : Set.InjOn (fun n => a (n + 1)) {n | L n = k} := by
    intro i _ j _ hij
    have := a_inj hij
    omega
  have himg := hS.image hinj
  apply himg
  apply (Set.finite_Iio x).subset
  rintro y ⟨n, hn, rfl⟩
  have hLn : padicValNat 2 (a n) = k := hn
  have h1 : a (n + 1) ≤ x := a_min n x hx (fun i _ => hno i) (by rw [hLn]; exact hadj)
  have h2 := hno (n + 1)
  show a (n + 1) < x
  omega

theorem inf_of_appears (j : ℕ) (h : ∀ x, 0 < x → padicValNat 2 x = j → ∃ n, a n = x) :
    ∀ N, ∃ n, N ≤ n ∧ L n = j := by
  intro N
  obtain ⟨n, hn⟩ := h ((2 * (∑ t ∈ Finset.range N, a t) + 1) * 2 ^ j) (by positivity)
    (v_form _ _)
  refine ⟨n, ?_, ?_⟩
  · by_contra hc
    have h1 := le_sum N n (by omega)
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h3 : (2 * (∑ t ∈ Finset.range N, a t) + 1) * 1 ≤
        (2 * (∑ t ∈ Finset.range N, a t) + 1) * 2 ^ j := Nat.mul_le_mul_left _ h2
    omega
  · unfold L
    rw [hn]
    exact v_form _ _

theorem inf_up (k : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k) : ∀ N, ∃ n, N ≤ n ∧ L n = k + 1 :=
  inf_of_appears (k + 1) (fun x hx hv => appears_of_inf k hinf x hx (Or.inl hv))

theorem inf_down (k : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k + 1) : ∀ N, ∃ n, N ≤ n ∧ L n = k :=
  inf_of_appears k (fun x hx hv => appears_of_inf (k + 1) hinf x hx (Or.inr (by rw [hv])))

theorem inf_all (k0 : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k0) :
    ∀ j N, ∃ n, N ≤ n ∧ L n = j := by
  have h0 : ∀ N, ∃ n, N ≤ n ∧ L n = 0 := by
    induction k0 with
    | zero => exact hinf
    | succ k ih => exact ih (inf_down k hinf)
  intro j
  induction j with
  | zero => exact h0
  | succ j ih => exact inf_up j ih

/-- Up-crossings and down-crossings of the boundary between levels `k` and `k + 1`. -/
noncomputable def up (k N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => L n = k ∧ L (n + 1) = k + 1)

noncomputable def dn (k N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => L n = k + 1 ∧ L (n + 1) = k)

theorem cross (k N : ℕ) :
    (up k N).card = (dn k N).card + (if k < L N then 1 else 0) := by
  unfold up dn
  rw [Finset.card_filter, Finset.card_filter]
  induction N with
  | zero => simp [L_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hs := L_step N
    split_ifs <;> omega

theorem descent (u : ℕ → ℕ) (h1 : ∀ k, 1 ≤ u k)
    (h2 : ∀ m, 4 * u (m + 2) ≤ u m + u (m + 1) + 1) : False := by
  have key : ∀ j, u (2 * j) + j ≤ max (u 0) (u 1) ∧ u (2 * j + 1) + j ≤ max (u 0) (u 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simp, by simp⟩
    | succ j ih =>
      obtain ⟨ha, hb⟩ := ih
      have e1 := h2 (2 * j)
      have e2 := h2 (2 * j + 1)
      have e3 := h1 (2 * j + 2)
      have e4 := h1 (2 * j + 1 + 2)
      have i1 : 2 * (j + 1) = 2 * j + 2 := by ring
      rw [i1]
      have i3 : 2 * j + 1 + 1 = 2 * j + 2 := by ring
      rw [i3] at e2
      have i4 : 2 * j + 1 + 2 = 2 * j + 2 + 1 := by ring
      rw [i4] at e2 e4
      constructor <;> omega
  have h3 := (key (max (u 0) (u 1))).1
  have h4 := h1 (2 * max (u 0) (u 1))
  omega

/-- Some level is visited infinitely often. -/
theorem exists_inf : ∃ k, ∀ N, ∃ n, N ≤ n ∧ L n = k := by
  by_contra hno
  push Not at hno
  -- eventually above every level
  have habove : ∀ k, ∃ B, ∀ n, B ≤ n → k < L n := by
    intro k
    induction k with
    | zero =>
      obtain ⟨N, hN⟩ := hno 0
      exact ⟨N, fun n hn => Nat.pos_of_ne_zero (hN n hn)⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨N, hN⟩ := hno (k + 1)
      refine ⟨max B N, fun n hn => ?_⟩
      have h1 := hB n (le_trans (le_max_left _ _) hn)
      have h2 := hN n (le_trans (le_max_right _ _) hn)
      omega
  choose B hB using habove
  have hstable : ∀ k N, B k ≤ N → up k N = up k (B k) := by
    intro k N hN
    unfold up
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hc
      have := hB k n (by omega)
      omega
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by omega, h1, h2⟩
  have hu1 : ∀ k, 1 ≤ (up k (B k)).card := by
    intro k
    have h := cross k (B k)
    rw [if_pos (hB k (B k) (le_refl _))] at h
    omega
  apply descent (fun k => (up k (B k)).card) hu1
  intro m
  show 4 * (up (m + 2) (B (m + 2))).card ≤ (up m (B m)).card + (up (m + 1) (B (m + 1))).card + 1
  obtain ⟨N, hN⟩ : ∃ N, N = B m + B (m + 1) + B (m + 2) := ⟨_, rfl⟩
  rw [← hstable (m + 2) N (by omega), ← hstable m N (by omega), ← hstable (m + 1) N (by omega)]
  have hc1 := hu1 (m + 2)
  rw [← hstable (m + 2) N (by omega)] at hc1
  generalize hcd : (up (m + 2) N).card = c at hc1 ⊢
  -- (a) an up-step from level m+2 selecting a large value
  have hbig : ∃ n0 ∈ up (m + 2) N, (2 * c - 1) * 2 ^ (m + 3) ≤ a (n0 + 1) := by
    by_contra hcon
    push Not at hcon
    have hsub : (up (m + 2) N).image (fun n => a (n + 1)) ⊆
        (Finset.range (c - 1)).image (fun j => (2 * j + 1) * 2 ^ (m + 3)) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      have hlt := hcon n hn
      have hn' := hn
      unfold up at hn'
      rw [Finset.mem_filter] at hn'
      have hv : padicValNat 2 (a (n + 1)) = m + 3 := hn'.2.2
      obtain ⟨j, hj⟩ := form_of_v (a (n + 1)) (a_pos _)
      rw [hv] at hj
      rw [Finset.mem_image]
      refine ⟨j, ?_, hj.symm⟩
      rw [Finset.mem_range]
      rw [hj] at hlt
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
    have hcard : ((up (m + 2) N).image (fun n => a (n + 1))).card = c := by
      rw [Finset.card_image_of_injective _ (fun i j hij => by have := a_inj hij; omega)]
      exact hcd
    have h3 := Finset.card_le_card hsub
    have h4 : ((Finset.range (c - 1)).image (fun j => (2 * j + 1) * 2 ^ (m + 3))).card ≤ c - 1 := by
      have := Finset.card_image_le (s := Finset.range (c - 1))
        (f := fun j => (2 * j + 1) * 2 ^ (m + 3))
      simpa using this
    omega
  obtain ⟨n0, hn0, hy⟩ := hbig
  have hn0' := hn0
  unfold up at hn0'
  rw [Finset.mem_filter, Finset.mem_range] at hn0'
  obtain ⟨hn0N, hLn0, _⟩ := hn0'
  have hLn0' : padicValNat 2 (a n0) = m + 2 := hLn0
  -- (b) all small members of level m+1 are already used
  have hused : (Finset.range (4 * c - 2)).image (fun j => (2 * j + 1) * 2 ^ (m + 1)) ⊆
      ((Finset.range N).filter (fun n => L n = m + 1)).image a := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_range] at hj
    have hzlt : (2 * j + 1) * 2 ^ (m + 1) < a (n0 + 1) := by
      have e : (2 * c - 1) * 2 ^ (m + 3) = (4 * (2 * c - 1)) * 2 ^ (m + 1) := by
        rw [show m + 3 = (m + 1) + 2 from rfl, pow_add]
        ring
      have h5 : (2 * j + 1) * 2 ^ (m + 1) < (4 * (2 * c - 1)) * 2 ^ (m + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      omega
    have hex : ∃ i, i ≤ n0 ∧ a i = (2 * j + 1) * 2 ^ (m + 1) := by
      by_contra hcon
      push Not at hcon
      have := a_min n0 ((2 * j + 1) * 2 ^ (m + 1)) (by positivity) hcon
        (by rw [hLn0']; right; rw [v_form])
      omega
    obtain ⟨i, hi, hai⟩ := hex
    rw [Finset.mem_image]
    refine ⟨i, ?_, hai⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    unfold L
    rw [hai]
    exact v_form _ _
  have hcardz : ((Finset.range (4 * c - 2)).image (fun j => (2 * j + 1) * 2 ^ (m + 1))).card
      = 4 * c - 2 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    have hij' : (2 * i + 1) * 2 ^ (m + 1) = (2 * j + 1) * 2 ^ (m + 1) := hij
    have := Nat.eq_of_mul_eq_mul_right (by positivity) hij'
    omega
  have hW : 4 * c - 2 ≤ ((Finset.range N).filter (fun n => L n = m + 1)).card := by
    rw [← hcardz]
    exact le_trans (Finset.card_le_card hused) Finset.card_image_le
  -- (c) every visit to level m+1 is an arrival from level m or from level m+2
  have hWle : ((Finset.range N).filter (fun n => L n = m + 1)).card ≤
      (up m N ∪ dn (m + 1) N).card := by
    apply Finset.card_le_card_of_injOn (fun n => n - 1)
    · intro n hn
      have hn' := Finset.mem_coe.1 hn
      rw [Finset.mem_filter, Finset.mem_range] at hn'
      obtain ⟨hnN, hLn⟩ := hn'
      have hn0 : n ≠ 0 := by
        rintro rfl
        rw [L_zero] at hLn
        omega
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      have hs := L_step p
      rw [Finset.mem_coe, Finset.mem_union]
      unfold up dn
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel]
      rcases hs with hs | hs
      · left
        exact ⟨by omega, by omega, hLn⟩
      · right
        exact ⟨by omega, by omega, hLn⟩
    · intro i hi j hj hij
      have hi' := Finset.mem_coe.1 hi
      have hj' := Finset.mem_coe.1 hj
      rw [Finset.mem_filter] at hi' hj'
      have hi0 : i ≠ 0 := by
        rintro rfl
        have := hi'.2
        rw [L_zero] at this
        omega
      have hj0 : j ≠ 0 := by
        rintro rfl
        have := hj'.2
        rw [L_zero] at this
        omega
      have hij' : i - 1 = j - 1 := hij
      omega
  have hunion := Finset.card_union_le (up m N) (dn (m + 1) N)
  have hcr := cross (m + 1) N
  rw [if_pos (hB (m + 1) N (by omega))] at hcr
  omega

theorem surj : ∀ x : ℕ, 0 < x → ∃ n, a n = x := by
  intro x hx
  obtain ⟨k, hk⟩ := exists_inf
  have hall := inf_all k hk
  exact appears_of_inf (padicValNat 2 x + 1) (hall _) x hx (Or.inr rfl)

end V2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382357.main :=
  ⟨V2Proof.surj, V2Proof.a_inj⟩
