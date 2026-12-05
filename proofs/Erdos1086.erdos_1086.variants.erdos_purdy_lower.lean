import FormalConjectures.ErdosProblems.«1086»

open Finset Filter Asymptotics
open scoped EuclideanGeometry

private lemma bez1086 (x γ e : ℕ) : ∃ d0 b0 : ℤ, 0 < x → 0 < γ → Nat.Coprime x γ →
    0 ≤ d0 ∧ d0 < γ ∧ (x : ℤ) * d0 - γ * b0 = e ∧ -(e : ℤ) ≤ b0 ∧ b0 < x := by
  by_cases hh : 0 < x ∧ 0 < γ ∧ Nat.Coprime x γ
  · obtain ⟨hx, hγ, hc⟩ := hh
    have hb := Int.gcd_eq_gcd_ab (x : ℤ) (γ : ℤ)
    rw [show Int.gcd (x : ℤ) (γ : ℤ) = 1 by simpa [Int.gcd_natCast_natCast] using hc] at hb
    set a := Int.gcdA (x : ℤ) γ; set b := Int.gcdB (x : ℤ) γ; set d := (e : ℤ) * a
    have hγz : (0 : ℤ) < γ := by exact_mod_cast hγ
    refine ⟨d % γ, -(e : ℤ) * b - x * (d / γ), fun _ _ _ => ?_⟩
    have h1 : d % γ + γ * (d / γ) = d := by linarith [Int.mul_ediv_add_emod d γ]
    have h0 : 0 ≤ d % γ := Int.emod_nonneg _ hγz.ne'
    have h2 : d % γ < γ := Int.emod_lt_of_pos _ hγz
    have key : (x : ℤ) * (d % γ) - γ * (-(e : ℤ) * b - x * (d / γ)) = e := by
      have : (x : ℤ) * d - γ * (-(e : ℤ) * b) = e := by simp only [d]; linear_combination (e : ℤ) * hb.symm
      linear_combination this + (x : ℤ) * h1
    refine ⟨h0, h2, key, ?_, ?_⟩
    · set B := -(e : ℤ) * b - x * (d / γ)
      have : (γ : ℤ) * B ≥ -(e : ℤ) := by nlinarith [show (0 : ℤ) ≤ x by positivity]
      by_contra! hcon; nlinarith
    · set B := -(e : ℤ) * b - x * (d / γ)
      have : (γ : ℤ) * B < γ * x := by nlinarith [show (0 : ℤ) < x by exact_mod_cast hx, show (0 : ℤ) ≤ e by positivity]
      exact lt_of_mul_lt_mul_left this hγz.le
  · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh⟩

private lemma cop1086 (L : ℕ) : (L : ℝ) ^ 2 ≤ 4 * ((Ioc 0 L ×ˢ Ioc 0 L).filter fun z => Nat.Coprime z.1 z.2).card := by
  let copL := (Ioc 0 L ×ˢ Ioc 0 L).filter fun z => Nat.Coprime z.1 z.2
  let bad := (Icc 2 L).biUnion fun d => (Ioc 0 L).filter (d ∣ ·) ×ˢ (Ioc 0 L).filter (d ∣ ·)
  have hsub : (Ioc 0 L ×ˢ Ioc 0 L).filter (fun z => ¬Nat.Coprime z.1 z.2) ⊆ bad := fun z hz => by
    simp only [mem_filter, mem_product, mem_Ioc] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hc⟩ := hz
    simp only [bad, mem_biUnion, mem_Icc, mem_product, mem_filter, mem_Ioc]
    have hg : 0 < Nat.gcd z.1 z.2 := Nat.gcd_pos_of_pos_left _ h1
    exact ⟨Nat.gcd z.1 z.2, ⟨by have : Nat.gcd z.1 z.2 ≠ 1 := hc; omega, (Nat.gcd_le_left _ h1).trans h2⟩,
      ⟨⟨h1, h2⟩, Nat.gcd_dvd_left _ _⟩, ⟨h3, h4⟩, Nat.gcd_dvd_right _ _⟩
  have htot := card_filter_add_card_filter_not (s := Ioc 0 L ×ˢ Ioc 0 L) fun z : ℕ × ℕ => Nat.Coprime z.1 z.2
  rw [card_product, Nat.card_Ioc, Nat.sub_zero] at htot
  have hbad : (bad.card : ℝ) ≤ ∑ d ∈ Icc 2 L, ((L : ℝ) / d) ^ 2 := by
    have h1 : bad.card ≤ ∑ d ∈ Icc 2 L, (L / d) ^ 2 :=
      card_biUnion_le.trans <| le_of_eq <| sum_congr rfl fun d _ => by rw [card_product, Nat.Ioc_filter_dvd_card_eq_div, sq]
    refine (by exact_mod_cast h1 : (bad.card : ℝ) ≤ ∑ d ∈ Icc 2 L, ((L / d : ℕ) : ℝ) ^ 2).trans (sum_le_sum fun d hd => ?_)
    have : (0 : ℝ) < d := by simp at hd; exact_mod_cast (by omega : 0 < d)
    gcongr; exact Nat.cast_div_le
  have hsum : ∑ d ∈ Icc 2 L, ((L : ℝ) / d) ^ 2 ≤ 3 / 4 * (L : ℝ) ^ 2 := by
    rcases Nat.lt_or_ge L 2 with hL | hL; · rw [Icc_eq_empty (by omega)]; simp
    have hsq : ∑ d ∈ Icc 2 L, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (L : ℝ) := by
      suffices ∀ m : ℕ, 2 ≤ m → ∑ d ∈ Icc 2 m, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (m : ℝ) from this L hL
      intro m hm; induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega)]
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
    rw [show ∑ d ∈ Icc 2 L, ((L : ℝ) / d) ^ 2 = (L : ℝ) ^ 2 * ∑ d ∈ Icc 2 L, (1 : ℝ) / (d : ℝ) ^ 2 by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    nlinarith [sq_nonneg (L : ℝ), show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
  have htotR : (L : ℝ) * L = copL.card + ((Ioc 0 L ×ˢ Ioc 0 L).filter fun z => ¬Nat.Coprime z.1 z.2).card := by
    exact_mod_cast htot.symm
  have hb3 : (((Ioc 0 L ×ˢ Ioc 0 L).filter fun z => ¬Nat.Coprime z.1 z.2).card : ℝ) ≤ bad.card := by exact_mod_cast card_le_card hsub
  change (L : ℝ) ^ 2 ≤ 4 * copL.card; nlinarith

theorem OMA.solution : type_of% @Erdos1086.erdos_1086.variants.erdos_purdy_lower := by
  classical
  choose d0 b0 hdb using bez1086
  let cop (L : ℕ) := (Ioc 0 L ×ˢ Ioc 0 L).filter fun z => Nat.Coprime z.1 z.2
  have hcop := cop1086
  let cr (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1
  let emb (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ), (z.2 : ℝ)]
  have einj : Function.Injective emb := fun z w h => by
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; simp [emb] at h0 h1; exact Prod.ext h0 h1
  refine IsBigO.of_bound 1350000 ?_
  filter_upwards [eventually_ge_atTop 64] with n hn
  set M := Nat.sqrt n
  have hM1 : M * M ≤ n := Nat.sqrt_le n
  have hM2 : n < (M + 1) * (M + 1) := Nat.lt_succ_sqrt n
  have hM8 : 8 ≤ M := Nat.le_sqrt'.mpr (by omega)
  set K := (M - 1) / 3
  have hK2 : 2 ≤ K := by omega
  have hgrid : (3 * K + 1) ^ 2 ≤ n := by have : 3 * K + 1 ≤ M := (by omega); nlinarith only [this, hM1]
  have hnK : n ≤ 25 * K ^ 2 := by have : M + 1 ≤ 5 * K := (by omega); nlinarith only [this, hM2]
  set t := Nat.findGreatest (fun s => s.factorial < K) K
  have ht1 : 1 ≤ t := Nat.le_findGreatest (by omega) (by simp; omega)
  have htK : t.factorial < K := Nat.findGreatest_spec (P := fun s => s.factorial < K) (m := 1) (by omega) (by simp; omega)
  have hKt : K ≤ (t + 1).factorial := by
    by_contra! hc
    by_cases h : t + 1 ≤ K
    · exact Nat.findGreatest_is_greatest (P := fun s => s.factorial < K) (by omega) h hc
    · have : t ≤ K := Nat.findGreatest_le K; rw [show t = K by omega] at htK; exact absurd (Nat.self_le_factorial K) (by omega)
  set D := t.factorial
  let f : ℕ → (ℤ × ℤ) × (ℕ × ℕ) × ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) := fun h w =>
    (w.1, (w.1.1 + h * w.2.1.1, w.1.2 + h * w.2.1.2),
      (w.1.1 + b0 w.2.1.1 w.2.1.2 (D / h) + w.2.2 * w.2.1.1,
       w.1.2 + d0 w.2.1.1 w.2.1.2 (D / h) + w.2.2 * w.2.1.2))
  let box : Finset (ℤ × ℤ) := Icc (K : ℤ) (2 * K) ×ˢ Icc (K : ℤ) (2 * K)
  let dom (h : ℕ) := box ×ˢ cop (K / h) ×ˢ range h
  let A := (Icc 1 t).biUnion fun h => (dom h).image (f h)
  have hA : ∀ a ∈ A, a.1 ∈ Icc (0 : ℤ) (3 * K) ×ˢ Icc (0 : ℤ) (3 * K) ∧
      a.2.1 ∈ Icc (0 : ℤ) (3 * K) ×ˢ Icc (0 : ℤ) (3 * K) ∧
      a.2.2 ∈ Icc (0 : ℤ) (3 * K) ×ˢ Icc (0 : ℤ) (3 * K) ∧
      cr (a.2.1.1 - a.1.1, a.2.1.2 - a.1.2) (a.2.2.1 - a.1.1, a.2.2.2 - a.1.2) = D := by
    intro a ha; simp only [A, mem_biUnion, mem_image, mem_Icc] at ha
    obtain ⟨h, ⟨h1, ht'⟩, ⟨⟨p1, p2⟩, ⟨x, γ⟩, s⟩, hw, rfl⟩ := ha
    simp only [dom, box, cop, mem_product, mem_Icc, mem_filter, mem_Ioc, mem_range] at hw
    obtain ⟨⟨⟨hp1, hp1'⟩, hp2, hp2'⟩, ⟨⟨⟨hx, hxL⟩, hγ, hγL⟩, hc⟩, hs⟩ := hw
    obtain ⟨hd0, hd0', hkey, hb0, hb0'⟩ := hdb x γ (D / h) hx hγ hc
    have heK : ((D / h : ℕ) : ℤ) < K := by
      have : ((D / h : ℕ) : ℤ) ≤ D := by exact_mod_cast Nat.div_le_self D h
      have : (D : ℤ) < K := by exact_mod_cast htK
      omega
    have hLhz : (h : ℤ) * ((K / h : ℕ) : ℤ) ≤ K := by exact_mod_cast Nat.mul_div_le K h
    have hhx : (h : ℤ) * x ≤ K := (mul_le_mul_of_nonneg_left (by exact_mod_cast hxL) (by positivity)).trans hLhz
    have hhγ : (h : ℤ) * γ ≤ K := (mul_le_mul_of_nonneg_left (by exact_mod_cast hγL) (by positivity)).trans hLhz
    have hx1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
    have hγ1 : (1 : ℤ) ≤ γ := by exact_mod_cast hγ
    have hs1 : (s : ℤ) + 1 ≤ h := by exact_mod_cast hs
    have hsx : (s : ℤ) * x + x ≤ K := by nlinarith only [hs1, hhx, hx1]
    have hsγ : (s : ℤ) * γ + γ ≤ K := by nlinarith only [hs1, hhγ, hγ1]
    have h0sx : (0 : ℤ) ≤ s * x := by positivity
    have h0sγ : (0 : ℤ) ≤ s * γ := by positivity
    have h0hx : (0 : ℤ) ≤ h * x := by positivity
    have h0hγ : (0 : ℤ) ≤ h * γ := by positivity
    have h0K : (0 : ℤ) ≤ K := by positivity
    simp only [f, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩,
      ⟨⟨by omega, by omega⟩, by omega, by omega⟩,
      ⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    simp only [cr]
    have hm : (h : ℤ) * ((D / h : ℕ) : ℤ) = D := by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) ht')
    linear_combination (h : ℤ) * hkey + hm
  have hAcard : (K : ℝ) ^ 4 / 16 * (harmonic t : ℝ) ≤ A.card := by
    have hdisj : ((Icc 1 t : Finset ℕ) : Set ℕ).PairwiseDisjoint fun h => (dom h).image (f h) := fun h hh h' hh' hne =>
      disjoint_left.mpr fun a ha ha' => by
        obtain ⟨⟨⟨p1, p2⟩, ⟨x, γ⟩, s⟩, hw, rfl⟩ := mem_image.mp ha
        obtain ⟨⟨⟨p1', p2'⟩, ⟨x', γ'⟩, s'⟩, hw', heq⟩ := mem_image.mp ha'
        simp only [dom, box, cop, mem_product, mem_Icc, mem_filter, mem_Ioc, mem_range] at hw hw'
        simp only [f, Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, -⟩ := heq
        have e1 : h' * x' = h * x := by exact_mod_cast (by linarith : (h' : ℤ) * x' = h * x)
        have e2 : h' * γ' = h * γ := by exact_mod_cast (by linarith : (h' : ℤ) * γ' = h * γ)
        have hg : Nat.gcd (h * x) (h * γ) = Nat.gcd (h' * x') (h' * γ') := by rw [e1, e2]
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hw.2.1.2, hw'.2.1.2] at hg; exact hne (by simpa using hg)
    have hc : ∀ h ∈ Icc 1 t, ((dom h).image (f h)).card = (K + 1) ^ 2 * ((cop (K / h)).card * h) := fun h hh => by
      rw [card_image_of_injOn]
      · simp only [dom, box, card_product, Int.card_Icc, card_range, show (2 * (K : ℤ) + 1 - K).toNat = K + 1 by omega]; ring
      · rintro ⟨⟨p1, p2⟩, ⟨x, γ⟩, s⟩ hw ⟨⟨p1', p2'⟩, ⟨x', γ'⟩, s'⟩ hw' heq
        simp only [dom, box, cop, coe_product, Set.mem_prod, mem_coe, mem_product, mem_Icc, mem_filter, mem_Ioc, mem_range] at hw hw'
        simp only [f, Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, _, h4⟩ := heq
        have hh0 : (h : ℤ) ≠ 0 := by simp at hh; exact_mod_cast (by omega : h ≠ 0)
        have hx : x = x' := by exact_mod_cast mul_left_cancel₀ hh0 (by linarith : (h : ℤ) * x = h * x')
        have hγ : γ = γ' := by exact_mod_cast mul_left_cancel₀ hh0 (by linarith : (h : ℤ) * γ = h * γ')
        subst hx hγ
        have hs : s = s' := by exact_mod_cast mul_right_cancel₀ (by exact_mod_cast (by omega : γ ≠ 0) : (γ : ℤ) ≠ 0) (by linarith : (s : ℤ) * γ = s' * γ)
        subst hs; rfl
    rw [show A.card = ∑ h ∈ Icc 1 t, ((dom h).image (f h)).card from card_biUnion hdisj, sum_congr rfl hc]
    push_cast; rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
    refine sum_le_sum fun h hh => ?_; simp only [mem_Icc] at hh
    have hhK : h ≤ K := by have := Nat.self_le_factorial t; omega
    have hqr : (K : ℝ) ≤ 2 * ((K / h : ℕ) : ℝ) * h := by
      exact_mod_cast (by have := Nat.div_add_mod K h; have := Nat.mod_lt K (by omega : 0 < h)
                         have : 1 ≤ K / h := (Nat.one_le_div_iff (by omega)).mpr hhK; nlinarith : K ≤ 2 * (K / h) * h)
    have hc' := hcop (K / h)
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
    have e2 : (K : ℝ) ^ 2 ≤ 16 * (cop (K / h)).card * (h : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ K by positivity, show (0 : ℝ) ≤ ((K / h : ℕ) : ℝ) by positivity]
    have e3 : (K : ℝ) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith
    rw [show (K : ℝ) ^ 4 / 16 * (h : ℝ)⁻¹ = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 / (16 * h) by field_simp, div_le_iff₀ (by positivity)]
    have := mul_le_mul e3 e2 (by positivity) (by positivity); nlinarith
  set G : Finset (ℤ × ℤ) := Icc (0 : ℤ) (3 * K) ×ˢ Icc (0 : ℤ) (3 * K)
  have hG : (G.image emb).card = (3 * K + 1) ^ 2 := by
    rw [card_image_of_injective _ einj]; simp only [G, card_product, Int.card_Icc, show (3 * (K : ℤ) + 1 - 0).toNat = 3 * K + 1 by omega]; ring
  obtain ⟨P, hPsub, hPcard⟩ := Infinite.exists_superset_card_eq (G.image emb) n (hG ▸ hgrid)
  set a : ℝ := (D : ℝ) / 2
  let φ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Finset ℝ² := fun x => {emb x.1, emb x.2.1, emb x.2.2}
  have himg : A.image φ ⊆ (P.powersetCard 3).filter fun T => ∃ p q r : ℝ², T = {p, q, r} ∧ |EuclideanGeometry.triangle_area p q r| = a := by
    intro T hT; obtain ⟨x, hx, rfl⟩ := mem_image.mp hT; obtain ⟨h1, h2, h3, hc⟩ := hA x hx
    have hD0 : (D : ℤ) ≠ 0 := by positivity
    have d1 : x.1 ≠ x.2.1 := fun h => hD0 (by rw [← hc, h]; simp [cr])
    have d2 : x.1 ≠ x.2.2 := fun h => hD0 (by rw [← hc, h]; simp [cr])
    have d3 : x.2.1 ≠ x.2.2 := fun h => hD0 (by rw [← hc, h]; simp [cr]; ring)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun y hy => ?_, card_eq_three.mpr ⟨_, _, _, einj.ne d1, einj.ne d2, einj.ne d3, rfl⟩⟩,
      emb x.1, emb x.2.1, emb x.2.2, rfl, ?_⟩
    · simp only [φ, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact hPsub (mem_image_of_mem _ (by assumption))
    · rw [EuclideanGeometry.triangle_area_eq_det, show !![(emb x.1).ofLp 0, (emb x.2.1).ofLp 0, (emb x.2.2).ofLp 0;
          (emb x.1).ofLp 1, (emb x.2.1).ofLp 1, (emb x.2.2).ofLp 1; 1, 1, 1].det =
          (cr (x.2.1.1 - x.1.1, x.2.1.2 - x.1.2) (x.2.2.1 - x.1.1, x.2.2.2 - x.1.2) : ℝ) by
        simp [Matrix.det_fin_three, emb, cr]; ring, hc]
      simp only [a]; push_cast; rw [abs_of_nonneg (by positivity)]
  have hfib : A.card ≤ 27 * (A.image φ).card := card_le_mul_card_image _ 27 fun T hT => by
    obtain ⟨x, -, rfl⟩ := mem_image.mp hT
    calc (A.filter fun y => φ y = φ x).card ≤ (φ x ×ˢ φ x ×ˢ φ x).card :=
          card_le_card_of_injOn (fun y => (emb y.1, emb y.2.1, emb y.2.2))
            (fun y hy => by have he := (mem_filter.mp (mem_coe.mp hy)).2; simp [← he, φ])
            (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (einj h.1) (Prod.ext (einj h.2.1) (einj h.2.2)))
      _ = (φ x).card ^ 3 := by simp [card_product]; ring
      _ ≤ 3 ^ 3 := Nat.pow_le_pow_left card_le_three 3
      _ = 27 := by decide
  have ha0 : 0 < a := div_pos (by exact_mod_cast Nat.factorial_pos t) zero_lt_two
  have hg : Erdos1086.triangleAreaCount P a ≤ Erdos1086.g n :=
    le_csSup ⟨n.choose 3, fun _ ⟨Q, a', hQ, _, h⟩ => h ▸ hQ ▸ Erdos1086.triangleAreaCount_le Q a'⟩ ⟨P, a, hPcard, ha0, rfl⟩
  have h27 : (A.card : ℝ) ≤ 27 * Erdos1086.g n := by
    exact_mod_cast hfib.trans (Nat.mul_le_mul_left _ ((by unfold Erdos1086.triangleAreaCount; convert card_le_card himg : (A.image φ).card ≤ _).trans hg))
  clear_value M K t D
  have hll : Real.log (Real.log n) ≤ 5 * (harmonic t : ℝ) := by
    set s := t + 1; have hs2 : 2 ≤ s := by omega
    have hn7 : n ≤ s ^ (7 * s) := calc
      n ≤ 25 * K ^ 2 := hnK
      _ ≤ s ^ (5 * s) * (s ^ s) ^ 2 := Nat.mul_le_mul ((show 25 ≤ 2 ^ 5 by decide).trans ((Nat.pow_le_pow_left hs2 5).trans (Nat.pow_le_pow_right (by omega) (by omega))))
          (Nat.pow_le_pow_left (hKt.trans (Nat.factorial_le_pow s)) 2)
      _ = s ^ (7 * s) := by rw [← pow_mul, ← pow_add]; ring_nf
    have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have hlogn : Real.log n ≤ 7 * s * Real.log s := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn7 : (n : ℝ) ≤ (s : ℝ) ^ (7 * s))
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hls : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogn2 : Real.log n ≤ (s : ℝ) ^ 5 := by
      have h1 : 7 * (s : ℝ) * Real.log s ≤ 7 * s * s := mul_le_mul_of_nonneg_left hls (by linarith)
      have h2 : (8 : ℝ) ≤ (s : ℝ) ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hsR 3; norm_num at this; linarith
      nlinarith only [hlogn, h1, h2, hsR, sq_nonneg (s : ℝ)]
    have h5 : Real.log (Real.log n) ≤ 5 * Real.log s := by
      have := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlogn2
      rw [Real.log_pow] at this; push_cast at this; linarith only [this]
    have hh := log_add_one_le_harmonic t; push_cast at hh; push_cast [s] at h5; linarith only [hh, h5]
  have hll0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg <| (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))).mpr <| by
    have := Real.exp_one_lt_d9; have : (64 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
  have hnK' : (n : ℝ) ^ 2 ≤ 625 * (K : ℝ) ^ 4 := by have : (n : ℝ) ≤ 25 * (K : ℝ) ^ 2 := (by exact_mod_cast hnK); nlinarith only [this, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hll0), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ 2 * Real.log (Real.log n) ≤ (625 * (K : ℝ) ^ 4) * (5 * (harmonic t : ℝ)) := mul_le_mul hnK' hll hll0 (by positivity)
    _ ≤ 1350000 * (Erdos1086.g n : ℝ) := by nlinarith only [hAcard, h27]
