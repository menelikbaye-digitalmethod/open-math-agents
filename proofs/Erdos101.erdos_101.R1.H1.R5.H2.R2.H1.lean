import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R2
import Mathlib
namespace OMAProof74785H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma few_small (V : Finset ℝ) (k : ℕ) (y : ℝ) :
    (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card ≤ k := by
  have key : ∀ z z' : ℝ, z ∈ V → y < z → z < z' →
      (V.filter (fun v => y < v ∧ v < z)).card < (V.filter (fun v => y < v ∧ v < z')).card := by
    intro z z' hzV hyz hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨z, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1, lt_trans hw.2.2 hlt⟩
    · simp only [Finset.mem_filter]; exact ⟨hzV, hyz, hlt⟩
    · simp
  have h := Finset.card_le_card_of_injOn
    (s := V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k))
    (t := Finset.range k) (fun z => (V.filter (fun v => y < v ∧ v < z)).card) ?_ ?_
  · simpa using h
  · intro z hz
    have := (Finset.mem_filter.mp hz).2.2
    simpa using this
  · intro z hz z' hz' he
    have hz1 := Finset.mem_filter.mp hz
    have hz1' := Finset.mem_filter.mp hz'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd he (ne_of_lt (key z z' hz1.1 hz1.2.1 hlt))
    · exact absurd he (ne_of_gt (key z' z hz1'.1 hz1'.2.1 hlt))

lemma pair_small {ι : Type*} (Q : Finset ι) (V : Finset ℝ) (lo hi : ι → ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Q, lo q ∈ V ∧ hi q ∈ V ∧ lo q < hi q)
    (hinj : Set.InjOn (fun q => (lo q, hi q)) (Q : Set ι)) :
    (Q.filter (fun q => (V.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card ≤ V.card * k := by
  calc _ ≤ ((V ×ˢ V).filter (fun yz : ℝ × ℝ => yz.1 < yz.2 ∧
          (V.filter (fun v => yz.1 < v ∧ v < yz.2)).card < k)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (lo q, hi q))
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, b, c⟩ := hmem q hq1
          show (lo q, hi q) ∈ (V ×ˢ V).filter _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a, b⟩, c, hq2⟩
        · exact hinj.mono (fun q hq => (Finset.mem_filter.mp hq).1)
    _ = ∑ y ∈ V, (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_filter]
    _ ≤ ∑ y ∈ V, k := Finset.sum_le_sum (fun y _ => few_small V k y)
    _ = V.card * k := by rw [Finset.sum_const, smul_eq_mul]

lemma sweep {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 12 ≤ ρ * n)
    (Q : Finset ι) (V : Finset ℝ) (hV : V.card ≤ n) (x0 x1 x2 x3 : ι → ℝ)
    (hmem : ∀ q ∈ Q, x0 q ∈ V ∧ x1 q ∈ V ∧ x2 q ∈ V ∧ x3 q ∈ V ∧
      x0 q < x1 q ∧ x1 q < x2 q ∧ x2 q < x3 q)
    (h01 : Set.InjOn (fun q => (x0 q, x1 q)) (Q : Set ι))
    (h12 : Set.InjOn (fun q => (x1 q, x2 q)) (Q : Set ι))
    (h23 : Set.InjOn (fun q => (x2 q, x3 q)) (Q : Set ι))
    (hQ : ρ * (n : ℝ) ^ 2 ≤ Q.card) :
    ∃ a b c : ℝ, ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤
      ((Q.filter (fun q => x0 q < a ∧ a < x1 q ∧ x1 q < b ∧ b < x2 q ∧
        x2 q < c ∧ c < x3 q)).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < n := by
    by_contra h; push_neg at h; nlinarith
  set k := ⌊ρ * n / 6⌋₊ with hk
  have hk1 : ρ * n / 12 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * n / 6)
    rw [← hk] at this; linarith
  have hk2 : (k : ℝ) ≤ ρ * n / 6 := Nat.floor_le (by positivity)
  let g0 := fun q => (V.filter (fun v => x0 q < v ∧ v < x1 q)).card
  let g1 := fun q => (V.filter (fun v => x1 q < v ∧ v < x2 q)).card
  let g2 := fun q => (V.filter (fun v => x2 q < v ∧ v < x3 q)).card
  let Qg := Q.filter (fun q => k ≤ g0 q ∧ k ≤ g1 q ∧ k ≤ g2 q)
  have hB0 : (Q.filter (fun q => g0 q < k)).card ≤ V.card * k :=
    pair_small Q V x0 x1 k (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.2.2.1⟩) h01
  have hB1 : (Q.filter (fun q => g1 q < k)).card ≤ V.card * k :=
    pair_small Q V x1 x2 k (fun q hq => ⟨(hmem q hq).2.1, (hmem q hq).2.2.1,
      (hmem q hq).2.2.2.2.2.1⟩) h12
  have hB2 : (Q.filter (fun q => g2 q < k)).card ≤ V.card * k :=
    pair_small Q V x2 x3 k (fun q hq => ⟨(hmem q hq).2.2.1, (hmem q hq).2.2.2.1,
      (hmem q hq).2.2.2.2.2.2⟩) h23
  have hcov : Q ⊆ Qg ∪ (Q.filter (fun q => g0 q < k)) ∪ (Q.filter (fun q => g1 q < k)) ∪
      (Q.filter (fun q => g2 q < k)) := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_filter, Qg]
    by_cases a : k ≤ g0 q
    · by_cases b : k ≤ g1 q
      · by_cases c : k ≤ g2 q
        · exact Or.inl (Or.inl (Or.inl ⟨hq, a, b, c⟩))
        · exact Or.inr ⟨hq, by omega⟩
      · exact Or.inl (Or.inr ⟨hq, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hq, by omega⟩))
  have hcard : Q.card ≤ Qg.card + 3 * (V.card * k) := by
    have h := Finset.card_le_card hcov
    have u1 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k) ∪
      Q.filter (fun q => g1 q < k)) (Q.filter (fun q => g2 q < k))
    have u2 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k))
      (Q.filter (fun q => g1 q < k))
    have u3 := Finset.card_union_le Qg (Q.filter (fun q => g0 q < k))
    omega
  have hQg : ρ * (n : ℝ) ^ 2 / 2 ≤ (Qg.card : ℝ) := by
    have hc : (Q.card : ℝ) ≤ Qg.card + 3 * (V.card * k) := by exact_mod_cast hcard
    have hVk : (V.card : ℝ) * k ≤ n * (ρ * n / 6) :=
      mul_le_mul (by exact_mod_cast hV) hk2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  let P : ι → ℝ × ℝ × ℝ → Prop := fun q t => x0 q < t.1 ∧ t.1 < x1 q ∧ x1 q < t.2.1 ∧
    t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q
  have hsum : ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card =
      ∑ q ∈ Qg, ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∀ q ∈ Qg, k ^ 3 ≤ ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    intro q hq
    obtain ⟨-, a, b, c⟩ := Finset.mem_filter.mp hq
    have e : (V ×ˢ V ×ˢ V).filter (fun t => P q t) =
        (V.filter (fun v => x0 q < v ∧ v < x1 q)) ×ˢ (V.filter (fun v => x1 q < v ∧ v < x2 q)) ×ˢ
          (V.filter (fun v => x2 q < v ∧ v < x3 q)) := by
      ext ⟨t1, t2, t3⟩
      simp only [Finset.mem_filter, Finset.mem_product, P]
      tauto
    rw [e, Finset.card_product, Finset.card_product]
    calc k ^ 3 = k * (k * k) := by ring
      _ ≤ _ := Nat.mul_le_mul a (Nat.mul_le_mul b c)
  have hS : Qg.card * k ^ 3 ≤ ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card := by
    rw [hsum]
    calc Qg.card * k ^ 3 = ∑ q ∈ Qg, k ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hQpos : 0 < Q.card := by
    have : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQpos
  have hVne : (V ×ˢ V ×ˢ V).Nonempty := ⟨(x0 q0, x0 q0, x0 q0), by
    simp only [Finset.mem_product]; exact ⟨(hmem q0 hq0).1, (hmem q0 hq0).1, (hmem q0 hq0).1⟩⟩
  have hVpos : (0 : ℝ) < V.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (hmem q0 hq0).1⟩
  have hV3 : (V.card : ℝ) ^ 3 ≠ 0 := by positivity
  obtain ⟨t, -, hge⟩ := Finset.exists_le_of_sum_le hVne
    (f := fun _ => ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3)
    (g := fun t => ((Qg.filter (fun q => P q t)).card : ℝ)) (by
      rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]
      have e : ((V.card * (V.card * V.card) : ℕ) : ℝ) *
          (((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3) = (Qg.card : ℝ) * (k : ℝ) ^ 3 := by
        push_cast
        rw [mul_div_assoc', div_eq_iff hV3]; ring
      rw [e]
      exact_mod_cast hS)
  refine ⟨t.1, t.2.1, t.2.2, ?_⟩
  have hsub : (Qg.filter (fun q => P q t)).card ≤ (Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Qg, P] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  have h1 : ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 ≤
      ((Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card : ℝ) :=
    le_trans hge (by exact_mod_cast hsub)
  have h2 : ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤ ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hVn : (V.card : ℝ) ≤ n := by exact_mod_cast hV
    have hV3' : (V.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVn 3
    have hk3 : (ρ * n / 12) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk1 3
    calc ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (V.card : ℝ) ^ 3
        ≤ ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
      _ = (ρ * n ^ 2 / 2) * (ρ * n / 12) ^ 3 := by ring
      _ ≤ Qg.card * k ^ 3 := mul_le_mul hQg hk3 (by positivity) (Nat.cast_nonneg _)
  linarith

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R2.H1 := by
  intro δ hδ
  refine ⟨δ ^ 4 / 3456 / 4, by positivity, ⌈12 / δ⌉₊ + 1, ?_⟩
  intro α ι x S T E e hM hinjS hTS hEcard he hlin
  classical
  have hinjA : ∀ l ∈ E, Set.InjOn x ((e l : Finset α) : Set α) :=
    fun l hl p hp q hq h => hinjS ((he l hl).1 hp) ((he l hl).1 hq) h
  have hAcard : ∀ l ∈ E, ((e l).image x).card = 4 := by
    intro l hl
    rw [Finset.card_image_of_injOn (hinjA l hl)]
    exact (he l hl).2.1
  let xs : Fin 4 → ι → ℝ := fun i l =>
    if hl : ((e l).image x).card = 4 then ((e l).image x).orderEmbOfFin hl i else 0
  have hx : ∀ l (hl : l ∈ E), ∀ i, xs i l = ((e l).image x).orderEmbOfFin (hAcard l hl) i := by
    intro l hl i
    simp only [xs, dif_pos (hAcard l hl)]
  have hxmem : ∀ l ∈ E, ∀ i, xs i l ∈ (e l).image x := by
    intro l hl i; rw [hx l hl i]; exact Finset.orderEmbOfFin_mem _ _ _
  have hxlt : ∀ l ∈ E, ∀ i j : Fin 4, i < j → xs i l < xs j l := by
    intro l hl i j hij; rw [hx l hl, hx l hl]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  have hrange : ∀ l ∈ E, ∀ p ∈ e l, ∃ k : Fin 4, x p = xs k l := by
    intro l hl p hp
    have hm : x p ∈ (e l).image x := Finset.mem_image_of_mem _ hp
    rw [← Finset.image_orderEmbOfFin_univ _ (hAcard l hl)] at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    exact ⟨k, by rw [hx l hl k]; exact hk.symm⟩
  have hpair : ∀ i j : Fin 4, i < j →
      Set.InjOn (fun l => (xs i l, xs j l)) (E : Set ι) := by
    intro i j hij l hl l' hl' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp (hxmem l hl i)
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp (hxmem l hl j)
    obtain ⟨u2, hu2, hu2'⟩ := Finset.mem_image.mp (hxmem l' hl' i)
    obtain ⟨v2, hv2, hv2'⟩ := Finset.mem_image.mp (hxmem l' hl' j)
    have e1 : u = u2 := hinjS ((he l hl).1 hu) ((he l' hl').1 hu2) (by rw [hu', hu2', heq.1])
    have e2 : v = v2 := hinjS ((he l hl).1 hv) ((he l' hl').1 hv2) (by rw [hv', hv2', heq.2])
    have huv : u ≠ v := by
      intro h'
      have := hxlt l hl i j hij
      rw [← hu', ← hv', h'] at this
      exact lt_irrefl _ this
    subst e1; subst e2
    exact hlin l hl l' hl' u hu v hv huv hu2 hv2
  have hn12 : 12 ≤ δ * (S.card : ℝ) := by
    have h1 : (12 / δ : ℝ) ≤ ⌈12 / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈12 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hM
    push_cast at h2
    have : 12 / δ ≤ S.card := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hsubV : ∀ l ∈ E, ∀ i, xs i l ∈ S.image x := fun l hl i =>
    Finset.image_subset_image (he l hl).1 (hxmem l hl i)
  obtain ⟨a, b, c, habc⟩ := sweep δ hδ S.card hn12 E (S.image x) Finset.card_image_le
    (xs 0) (xs 1) (xs 2) (xs 3)
    (fun l hl => ⟨hsubV l hl 0, hsubV l hl 1, hsubV l hl 2, hsubV l hl 3,
      hxlt l hl 0 1 (by decide), hxlt l hl 1 2 (by decide), hxlt l hl 2 3 (by decide)⟩)
    (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide)) hEcard
  set D := E.filter (fun l => xs 0 l < a ∧ a < xs 1 l ∧ xs 1 l < b ∧ b < xs 2 l ∧
    xs 2 l < c ∧ c < xs 3 l) with hD
  have hSpos : (0 : ℝ) < S.card := by
    by_contra hh; push_neg at hh; nlinarith
  have hDpos : 0 < D.card := by
    have : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) habc
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hDpos
  have hmS := (Finset.mem_filter.mp hm).2
  have hab : a < b := lt_trans hmS.2.1 hmS.2.2.1
  have hbc : b < c := lt_trans hmS.2.2.2.1 hmS.2.2.2.2.1
  let r : ℝ → Fin 4 := fun y => if y < a then 0 else if y < b then 1 else if y < c then 2 else 3
  have hrmono : ∀ y y' : ℝ, y ≤ y' → r y ≤ r y' := by
    intro y y' hyy
    simp only [r]
    split_ifs <;> first | decide | (exfalso; linarith)
  have hall : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hrx : ∀ l ∈ D, ∀ i : Fin 4, r (xs i l) = i := by
    intro l hl i
    obtain ⟨-, s0, s1, s2, s3, s4, s5⟩ := Finset.mem_filter.mp hl
    rcases hall i with rfl | rfl | rfl | rfl
    · simp only [r, if_pos s0]
    · simp only [r, if_neg (not_lt.mpr s1.le), if_pos s2]
    · have : ¬ xs 2 l < a := by linarith
      simp only [r, if_neg this, if_neg (not_lt.mpr s3.le), if_pos s4]
    · have h1 : ¬ xs 3 l < a := by linarith
      have h2 : ¬ xs 3 l < b := by linarith
      simp only [r, if_neg h1, if_neg h2, if_neg (not_lt.mpr s5.le)]
  let Dk : Fin 4 → Finset ι := fun k => D.filter (fun l => ∃ p ∈ e l, p ∈ T ∧ r (x p) = k)
  have hcov : D ⊆ Dk 0 ∪ Dk 1 ∪ Dk 2 ∪ Dk 3 := by
    intro l hl
    have hlE := (Finset.mem_filter.mp hl).1
    obtain ⟨p, hpT, hpl⟩ := (he l hlE).2.2
    have hmem : ∀ k, r (x p) = k → l ∈ Dk k := fun k hk =>
      Finset.mem_filter.mpr ⟨hl, p, hpl, hpT, hk⟩
    simp only [Finset.mem_union]
    rcases hall (r (x p)) with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (hmem 0 h)))
    · exact Or.inl (Or.inl (Or.inr (hmem 1 h)))
    · exact Or.inl (Or.inr (hmem 2 h))
    · exact Or.inr (hmem 3 h)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, D.card ≤ 4 * (Dk j).card := by
    have h := Finset.card_le_card hcov
    have u1 := Finset.card_union_le (Dk 0 ∪ Dk 1 ∪ Dk 2) (Dk 3)
    have u2 := Finset.card_union_le (Dk 0 ∪ Dk 1) (Dk 2)
    have u3 := Finset.card_union_le (Dk 0) (Dk 1)
    by_contra hcon
    push_neg at hcon
    have := hcon 0; have := hcon 1; have := hcon 2; have := hcon 3
    omega
  let B : Fin 4 → Finset α := fun i => S.filter (fun p => r (x p) = i ∧ (i = j → p ∈ T))
  refine ⟨B, j, Dk j, fun i => Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2 rfl
  · intro i k hik p hp q hq
    have h1 := (Finset.mem_filter.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hq).2.1
    by_contra hle
    push_neg at hle
    have := hrmono _ _ hle
    rw [h1, h2] at this
    exact absurd hik (not_lt.mpr this)
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · have h1 : (D.card : ℝ) ≤ 4 * (Dk j).card := by exact_mod_cast hj
    have h2 := habc
    linarith
  · intro l hl i
    obtain ⟨hlD, p, hpl, hpT, hpr⟩ := Finset.mem_filter.mp hl
    have hlE := (Finset.mem_filter.mp hlD).1
    by_cases hij : i = j
    · subst hij
      exact ⟨p, Finset.mem_filter.mpr ⟨(he l hlE).1 hpl, hpr, fun _ => hpT⟩, hpl⟩
    · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp (hxmem l hlE i)
      refine ⟨q, Finset.mem_filter.mpr ⟨(he l hlE).1 hq, ?_, fun h => absurd h hij⟩, hq⟩
      rw [hq']; exact hrx l hlD i

end OMAProof74785H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R2.H1 := OMAProof74785H1.main
