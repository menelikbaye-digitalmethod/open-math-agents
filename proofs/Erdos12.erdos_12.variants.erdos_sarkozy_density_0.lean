import FormalConjectures.ErdosProblems.«12»

/-! Shorter proof of the Erdős–Sárközy zero-density theorem (`Erdos12.erdos_12.variants.erdos_sarkozy_density_0`)
using elementary natural-number reflection modulo `L` to halve occupied residue classes. -/

open Finset Filter

theorem OMA.solution : type_of% @Erdos12.erdos_12.variants.erdos_sarkozy_density_0 := by
  classical
  intro A hA
  let Live (q r : ℕ) := ∀ M, ∃ a > M, a ∈ A ∧ a ≡ r [MOD q]
  let occ (q : ℕ) := (range q).filter (Live q)
  have henc {S R : Finset ℕ} {q m : ℕ} (hq : 0 < q) (hs : ∀ x ∈ S, x % q ∈ R ∧ x < m * q) :
      S.card ≤ R.card * m := by
    simpa using card_le_card_of_injOn (fun x => (x % q, x / q))
      (fun x hx => mem_product.2 ⟨(hs x hx).1, mem_range.2 ((Nat.div_lt_iff_lt_mul hq).2 (hs x hx).2)⟩)
      (fun x _ y _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [← Nat.mod_add_div x q, ← Nat.mod_add_div y q, h1, h2])
  have hper (k : ℕ) : ∃ q > 0, 2 ^ k * (occ q).card ≤ q := by
    induction k with
    | zero => exact ⟨1, by decide, by simpa [occ] using card_filter_le (range 1) (Live 1)⟩
    | succ k ih =>
      obtain ⟨q, hq, hcap⟩ := ih
      let R := occ q
      choose! a ha using fun r (hr : r ∈ R) => (mem_filter.1 hr).2 0
      let m := (R.sup a).factorial
      let L := m * q
      have hm : 0 < m := Nat.factorial_pos _
      have hL : 0 < L := Nat.mul_pos hm hq
      have dq : q ∣ L := dvd_mul_left _ _
      let S := occ L
      have hS {x} (hx : x ∈ S) : x < L ∧ Live L x := by simpa [S, occ] using hx
      have hdown {x} (hx : x ∈ S) : x % q ∈ R := mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hq), fun M => by
        obtain ⟨b, hb, hbA, he⟩ := (hS hx).2 M
        exact ⟨b, hb, hbA, (he.of_dvd dq).trans (Nat.mod_modEq _ _).symm⟩⟩
      let mir x := (2 * a (x % q) + (L - x)) % L
      have href {x} (hx : x < L) : x + mir x ≡ 2 * a (x % q) [MOD L] := by
        change (x + mir x) % L = (2 * a (x % q)) % L
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show x + (2 * a (x % q) + (L - x)) = 2 * a (x % q) + L by omega, Nat.add_mod_right]
      have hfix {x} (hx : x ∈ S) : mir x % q = x % q := by
        have haq : a (x % q) ≡ x [MOD q] := (ha _ (hdown hx)).2.2.trans (Nat.mod_modEq x q)
        exact Nat.ModEq.add_left_cancel' x (((href (hS hx).1).of_dvd dq).trans (by
          simpa [two_mul] using haq.add haq))
      have hinj : Set.InjOn mir (S : Set ℕ) := fun x hx y hy hxy => by
        have hq' : x % q = y % q := (hfix hx).symm.trans ((congrArg (· % q) hxy).trans (hfix hy))
        have he := Nat.ModEq.add_right_cancel' (mir x) ((href (hS hx).1).trans <|
          by rw [hq', hxy]; exact (href (hS hy).1).symm)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (hS hx).1, Nat.mod_eq_of_lt (hS hy).1] using he
      have hdisj : Disjoint S (S.image mir) := disjoint_left.2 fun y hy hy' => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy'
        obtain ⟨ht, htA, _⟩ := ha _ (hdown hx)
        have hd : a (x % q) ∣ L := (Nat.dvd_factorial ht (le_sup (hdown hx))).trans (dvd_mul_right m q)
        obtain ⟨b, hb, hbA, hbx⟩ := (hS hx).2 (a (x % q))
        obtain ⟨c, hc, hcA, hcy⟩ := (hS hy).2 b
        have hdiv : a (x % q) ∣ b + c :=
          (((hbx.add hcy).trans (href (hS hx).1)).dvd_iff hd).2 (dvd_mul_left _ 2)
        exact hc.ne' (hA.2 _ htA _ hbA _ hcA hdiv hb (hb.trans hc)).symm
      have hbnd := henc (S := S ∪ S.image mir) (R := R) hq fun x hx => by
        rcases mem_union.1 hx with h | h
        · exact ⟨hdown h, (hS h).1⟩
        · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
          exact ⟨hfix hz ▸ hdown hz, Nat.mod_lt _ hL⟩
      rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, ← two_mul] at hbnd
      exact ⟨L, hL, by
        rw [pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ hbnd).trans (by dsimp [L]; nlinarith)⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨q, hq, hcap⟩ := hper k
  have hev : ∀ᶠ x in atTop, ∀ r ∈ range q, x ∈ A → x ≡ r [MOD q] → Live q r :=
    (eventually_all_finset _).2 fun r _ => by
      by_cases h : Live q r
      · exact Eventually.of_forall fun _ _ _ => h
      · simp only [Live, not_forall, not_exists, not_and] at h
        obtain ⟨M, hM⟩ := h
        exact eventually_atTop.2 ⟨M + 1, fun x hx hxA hxr => (hM x (by omega) hxA hxr).elim⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (((M : ℝ) + (occ q).card) / (ε / 2))
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hM' : ((range n).filter (· ∈ A)).card ≤ M + (occ q).card * (n / q + 1) := by
    let S := (range n).filter fun x => x % q ∈ occ q
    have hsub : (range n).filter (· ∈ A) ⊆ range M ∪ S := fun x hx => by
      obtain ⟨hxn, hxA⟩ := mem_filter.1 hx
      by_cases hxM : x < M
      · exact mem_union_left _ (mem_range.2 hxM)
      · exact mem_union_right _ (mem_filter.2 ⟨hxn, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hq),
          hM x (by omega) _ (mem_range.2 (Nat.mod_lt _ hq)) hxA (Nat.mod_modEq _ _).symm⟩⟩)
    have hS := henc (S := S) (R := occ q) (m := n / q + 1) hq fun x hx => by
      obtain ⟨hx, hr⟩ := mem_filter.1 hx
      exact ⟨hr, (mem_range.1 hx).trans ((Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self _))⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at this; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₀ 1).trans hn
  have h1 : (M : ℝ) + (occ q).card < ε / 2 * n := by
    have := (div_lt_iff₀ (by positivity : 0 < ε / 2)).1
      (hn₀.trans_le (by exact_mod_cast (le_max_left n₀ 1).trans hn : (n₀ : ℝ) ≤ n))
    linarith
  have h2 : ((occ q).card : ℝ) ≤ ε / 2 * q := by
    have hp := (div_lt_iff₀ hε).1 hk
    have hcap' : (2 : ℝ) ^ k * (occ q).card ≤ q := by exact_mod_cast hcap
    nlinarith [mul_le_mul_of_nonneg_left hcap' hε.le,
      mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg (occ q).card)]
  have h3 : (((range n).filter (· ∈ A)).card : ℝ) ≤ M + (occ q).card * ((n / q : ℕ) + 1) := by
    exact_mod_cast hM'
  have h4 : ((n / q : ℕ) : ℝ) * q ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
  have heq : A ∩ Set.Iio n = (((range n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext x; simp [and_comm]
  change dist (A.partialDensity Set.univ n) 0 < ε
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, heq, Set.ncard_coe_finset,
    Nat.ncard_Iio, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn0.le)]
  rw [div_lt_iff₀ hn0]
  nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (n / q)),
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε / 2)]
