import OMAStatements.S_mo_508648

namespace Proof_S_mo_508648

open Finset

private def words (q k : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin k → Fin q)).image List.ofFn

private lemma mem_words {q k : ℕ} {w : List (Fin q)} :
    w ∈ words q k ↔ w.length = k := by
  constructor
  · intro hw
    obtain ⟨f, _, rfl⟩ := mem_image.mp hw
    simp
  · intro hw
    subst k
    exact mem_image.mpr ⟨fun i => w[i.val], mem_univ _, List.ofFn_getElem⟩

private lemma card_words (q k : ℕ) : (words q k).card = q ^ k := by
  rw [words, card_image_of_injective _ List.ofFn_injective]
  simp

private def join {q : ℕ} (X Y : Finset (List (Fin q))) : Finset (List (Fin q)) :=
  (X ×ˢ Y).image (fun p => p.1 ++ p.2)

private lemma mem_join {q : ℕ} {X Y : Finset (List (Fin q))} {w : List (Fin q)} :
    w ∈ join X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ++ y = w := by
  simp [join, Finset.mem_image, and_assoc]

private lemma card_join {q k : ℕ} {X Y : Finset (List (Fin q))} (hX : X ⊆ words q k) :
    (join X Y).card = X.card * Y.card := by
  rw [← card_product, join, card_image_iff]
  intro x hx y hy h
  have hxk := mem_words.mp (hX (mem_product.mp hx).1)
  have hyk := mem_words.mp (hX (mem_product.mp hy).1)
  apply Prod.ext
  · simpa only [List.take_left' hxk, List.take_left' hyk] using
      congrArg (List.take k) h
  · simpa only [List.drop_left' hxk, List.drop_left' hyk] using
      congrArg (List.drop k) h

private def good {q : ℕ} (S : ℕ → Finset (List (Fin q))) (k : ℕ) :
    Finset (List (Fin q)) :=
  (words q k).filter (fun w => ∀ i ∈ range k, w.take (i+1) ∉ S (i+1))

private lemma good_subset_words {q k : ℕ} (S : ℕ → Finset (List (Fin q))) :
    good S k ⊆ words q k := filter_subset _ _

private lemma good_take {q j k : ℕ} {S : ℕ → Finset (List (Fin q))}
    (hjk : j ≤ k) {w : List (Fin q)} (hw : w ∈ good S k) : w.take j ∈ good S j := by
  obtain ⟨hw, havoid⟩ := mem_filter.mp hw
  have hwlen := mem_words.mp hw
  refine mem_filter.mpr ⟨mem_words.mpr (by simp [hwlen, min_eq_left hjk]), ?_⟩
  intro i hi
  have hi' := mem_range.mp hi
  rw [List.take_take, min_eq_left (show i+1 ≤ j by omega)]
  exact havoid i (mem_range.mpr (by omega))

private def loss {q : ℕ} (S : ℕ → Finset (List (Fin q))) (i : ℕ) :
    Finset (List (Fin q)) := join (words q 1) (S i) \ S (i+1)

private lemma good_cover {q j : ℕ} {S : ℕ → Finset (List (Fin q))}
    (hzero : S 0 = words q 0) :
    good S (j+1) ⊆ (range (j+1)).biUnion (fun i => join (good S (j-i)) (loss S i)) := by
  classical
  intro w hw
  obtain ⟨hwW, havoid⟩ := mem_filter.mp hw
  have hwlen := mem_words.mp hwW
  let P : ℕ → Prop := fun i => w.drop (j-i) ∉ S (i+1)
  have hj : P j := by
    have h := havoid j (mem_range.mpr (by omega))
    simpa [P, List.take_of_length_le (show w.length ≤ j+1 by omega)] using h
  have hex : ∃ i, P i := ⟨j, hj⟩
  let i := Nat.find hex
  have hij : i ≤ j := Nat.find_min' hex hj
  have hi : P i := Nat.find_spec hex
  have hprev : (w.drop (j-i)).drop 1 ∈ S i := by
    rw [List.drop_drop]
    by_cases hz : i = 0
    · rw [hz, hzero]
      exact mem_words.mpr (by simp [hwlen])
    · have hmin : i-1 < Nat.find hex := by change i-1 < i; omega
      have ht : ¬ P (i-1) := Nat.find_min hex hmin
      have ht' : w.drop (j-(i-1)) ∈ S (i-1+1) := not_not.mp ht
      simpa only [show j-i+1 = j-(i-1) by omega, show i-1+1 = i by omega] using ht'
  have hlen : (w.drop (j-i)).length = i+1 := by simp [hwlen]; omega
  have hfirst : (w.drop (j-i)).take 1 ∈ words q 1 := mem_words.mpr (by simp [hlen])
  refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_join.mpr ?_⟩
  refine ⟨w.take (j-i), good_take (by omega) hw, w.drop (j-i), mem_sdiff.mpr ⟨?_, hi⟩,
    List.take_append_drop _ _⟩
  exact mem_join.mpr ⟨_, hfirst, _, hprev, List.take_append_drop _ _⟩

private noncomputable def density (q k : ℕ) (X : Finset (List (Fin q))) : ℝ :=
  (X.card : ℝ) / (q : ℝ)^k

private lemma density_nonneg {q k : ℕ} (X : Finset (List (Fin q))) :
    0 ≤ density q k X := by unfold density; positivity

private lemma density_mono {q k : ℕ} {X Y : Finset (List (Fin q))} (h : X ⊆ Y) :
    density q k X ≤ density q k Y := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h)
  positivity

private lemma density_words {q : ℕ} (hq : 0 < q) (k : ℕ) :
    density q k (words q k) = 1 := by
  rw [density, card_words, Nat.cast_pow, div_self (by positivity)]

private lemma density_good_zero {q : ℕ} (hq : 0 < q) (S : ℕ → Finset (List (Fin q))) :
    density q 0 (good S 0) = 1 := by
  simpa [good] using density_words hq 0

private lemma good_density_antitone {q : ℕ} (hq : 0 < q)
    (S : ℕ → Finset (List (Fin q))) : Antitone (fun k => density q k (good S k)) := by
  intro j k hjk
  have hsub : good S k ⊆ join (good S j) (words q (k-j)) := by
    intro w hw
    have hlen := mem_words.mp (mem_filter.mp hw).1
    exact mem_join.mpr ⟨_, good_take hjk hw, _, mem_words.mpr (by simp [hlen]),
      List.take_append_drop j w⟩
  have hc := card_le_card hsub
  rw [card_join (good_subset_words (k := j) S), card_words] at hc
  have hc' : ((good S k).card : ℝ) ≤ (good S j).card * (q : ℝ)^(k-j) := by exact_mod_cast hc
  unfold density
  apply (div_le_iff₀ (by positivity : 0 < (q : ℝ)^k)).mpr
  refine hc'.trans_eq ?_
  rw [show (q : ℝ)^k = (q : ℝ)^j * (q : ℝ)^(k-j) by
    rw [← pow_add, show j+(k-j)=k by omega]]
  field_simp

private lemma density_loss {q i : ℕ} (hq : 0 < q) {S : ℕ → Finset (List (Fin q))}
    (hS : S (i+1) ⊆ join (words q 1) (S i)) :
    density q (i+1) (loss S i) = density q i (S i) - density q (i+1) (S (i+1)) := by
  unfold density loss
  rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS), card_join (Subset.rfl),
    card_words, Nat.cast_mul, Nat.cast_pow, pow_one, sub_div]
  congr 1
  rw [pow_succ]
  field_simp

private lemma good_recurrence {q : ℕ} (hq : 0 < q) (S : ℕ → Finset (List (Fin q)))
    (hzero : S 0 = words q 0) (j : ℕ) :
    density q (j+1) (good S (j+1)) ≤
      ∑ i ∈ range (j+1), density q (i+1) (loss S i) * density q (j-i) (good S (j-i)) := by
  have hc := (card_le_card (good_cover (j := j) hzero)).trans card_biUnion_le
  have hc' : ((good S (j+1)).card : ℝ) ≤
      ∑ i ∈ range (j+1), ((join (good S (j-i)) (loss S i)).card : ℝ) := by exact_mod_cast hc
  unfold density
  apply (div_le_iff₀ (by positivity : 0 < (q : ℝ)^(j+1))).mpr
  refine hc'.trans_eq ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [card_join (good_subset_words (k := j-i) S), Nat.cast_mul,
    ← mul_div_mul_comm, ← pow_add, show i+1+(j-i)=j+1 by omega,
    div_mul_cancel₀ _ (by positivity), mul_comm]

private def suffixes {q : ℕ} (n : ℕ) (A : Finset (List (Fin q))) (i : ℕ) :
    Finset (List (Fin q)) := A.image (List.drop (n-i))

private lemma suffixes_subset_words {q n i : ℕ} {A : Finset (List (Fin q))}
    (hA : ∀ a ∈ A, List.length a = n) (hi : i ≤ n) : suffixes n A i ⊆ words q i := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
  exact mem_words.mpr (by simp [hA a ha]; omega)

private lemma suffixes_zero {q n : ℕ} {A : Finset (List (Fin q))}
    (hA : ∀ a ∈ A, List.length a = n) (hne : A.Nonempty) : suffixes n A 0 = words q 0 := by
  refine Subset.antisymm (suffixes_subset_words hA (Nat.zero_le _)) ?_
  intro w hw
  have hw' := List.length_eq_zero_iff.mp (mem_words.mp hw)
  obtain ⟨a, ha⟩ := hne
  exact mem_image.mpr ⟨a, ha, List.length_eq_zero_iff.mp (by simp [hA a ha]) |>.trans hw'.symm⟩

private lemma suffixes_subset_join {q n i : ℕ} {A : Finset (List (Fin q))}
    (hA : ∀ a ∈ A, List.length a = n) (hi : i+1 ≤ n) :
    suffixes n A (i+1) ⊆ join (words q 1) (suffixes n A i) := by
  intro w hw
  have hlen := mem_words.mp (suffixes_subset_words hA hi hw)
  refine mem_join.mpr ⟨w.take 1, mem_words.mpr (by simp [hlen]), w.drop 1, ?_,
    List.take_append_drop _ _⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨a, ha, by rw [List.drop_drop]; congr 1; omega⟩

-- The polynomial for the renewal recurrence reaches one before the reciprocal
-- of its coefficient sum.
private lemma exists_weight (d : ℕ → ℝ) (n : ℕ)
    (hd : ∀ i ∈ range n, 0 ≤ d i)
    (hc : 0 < ∑ i ∈ range n, d i) (hc' : (∑ i ∈ range n, d i) < 1) :
    ∃ t : ℝ, 1 < t ∧ ∑ i ∈ range n, d i * t^(i+1) = 1 := by
  let c := ∑ i ∈ range n, d i
  let F : ℝ → ℝ := fun t => ∑ i ∈ range n, d i * t^(i+1)
  have hc0 : 0 < c := hc
  have hb : (1 : ℝ) ≤ c⁻¹ := (one_le_inv₀ hc0).2 hc'.le
  have hF1 : F 1 = c := by simp [F, c]
  have hFtop : 1 ≤ F c⁻¹ := by
    calc
      1 = (∑ i ∈ range n, d i) * c⁻¹ := (mul_inv_cancel₀ hc0.ne').symm
      _ = ∑ i ∈ range n, d i * c⁻¹ := sum_mul _ _ _
      _ ≤ F c⁻¹ := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hd i hi)
        simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ i+1 by omega)
  have hcont : Continuous F := by unfold F; fun_prop
  obtain ⟨t, ht, htF⟩ := intermediate_value_Icc hb hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (F 1) (F c⁻¹) by exact ⟨hF1 ▸ hc'.le, hFtop⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, htF⟩
  intro h
  rw [← h, hF1] at htF
  exact hc'.ne htF

private lemma geometric_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 1 < t) :
    (t-1) / t^(n+1) ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
  let s : ℝ := 1 - t⁻¹
  have ht0 : 0 < t := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ s := sub_nonneg.mpr (inv_le_one₀ ht0 |>.mpr ht.le)
  have htinv : (0 : ℝ) ≤ t⁻¹ := by positivity
  have hbase : t⁻¹ ≤ Real.exp (-s) := by simpa [s] using Real.one_sub_le_exp_neg s
  have hpow : t⁻¹ ^ n ≤ Real.exp (-((n : ℝ)*s)) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ htinv hbase _
  apply (le_div_iff₀ (mul_pos (Real.exp_pos _) hn0)).mpr
  have hrew : (t-1) / t^(n+1) = s * t⁻¹ ^ n := by
    rw [pow_succ, inv_pow]
    unfold s
    field_simp
  rw [hrew]
  calc
    s * t⁻¹ ^ n * (Real.exp 1 * (n : ℝ)) =
        ((n : ℝ)*s) * (t⁻¹ ^ n) * Real.exp 1 := by ring
    _ ≤ ((n : ℝ)*s) * Real.exp (-((n : ℝ)*s)) * Real.exp 1 := by gcongr
    _ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (Real.mul_exp_neg_le_exp_neg_one ((n : ℝ)*s)) (Real.exp_nonneg 1)
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

-- Sum the weighted renewal inequality and bound each omitted tail from below.
private lemma renewal_bound {n : ℕ} (hn : 0 < n) (d γ : ℕ → ℝ)
    (hd : ∀ i ∈ range n, 0 ≤ d i) (hγ : ∀ i, 0 ≤ γ i)
    (hanti : Antitone γ) (hγzero : γ 0 = 1)
    (hrec : ∀ j < n, γ (j+1) ≤ ∑ i ∈ range (j+1), d i * γ (j-i)) :
    (1 - ∑ i ∈ range n, d i) * γ n ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
  let c := ∑ i ∈ range n, d i
  change (1-c) * γ n ≤ _
  by_cases hc' : c < 1
  · by_cases hc : 0 < c
    · obtain ⟨t, ht, hroot⟩ := exists_weight d n hd hc hc'
      have ht0 : 0 < t := by linarith
      let p : ℕ → ℝ := fun i => d i * t^(i+1)
      let g : ℕ → ℝ := fun j => γ j * t^j
      have hp : ∑ i ∈ range n, p i = 1 := hroot
      have hg : g 0 = 1 := by simp [g, hγzero]
      have hp0 : ∀ i ∈ range n, 0 ≤ p i := fun i hi => mul_nonneg (hd i hi) (by positivity)
      have hwrec (j : ℕ) (hj : j ∈ range n) :
          g (j+1) ≤ ∑ i ∈ range (j+1), p i * g (j-i) := by
        unfold g
        refine (mul_le_mul_of_nonneg_right (hrec j (mem_range.mp hj)) (by positivity)).trans_eq ?_
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        have he : i+1+(j-i) = j+1 := by have := mem_range.mp hi; omega
        dsimp [p]
        rw [← he, pow_add]
        ring
      have hsum := sum_le_sum hwrec
      rw [sum_range_diag_flip n (fun i j => p i * g j)] at hsum
      simp_rw [← mul_sum] at hsum
      have htail : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n-i) (n+1), g j) ≤ 1 := by
        simp_rw [sum_Ico_eq_sub g (Nat.sub_le n _ |>.trans (Nat.le_succ n))]
        simp_rw [mul_sub]
        rw [sum_sub_distrib, ← sum_mul, hp, one_mul, sum_range_succ', hg]
        linarith
      have htail' : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n-i) (n+1), γ n * t^j) ≤ 1 := by
        refine (sum_le_sum (fun i hi => ?_)).trans htail
        apply mul_le_mul_of_nonneg_left _ (hp0 i hi)
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (hanti (by have := (mem_Ico.mp hj).2; omega))
          (by positivity)
      have hgeom : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n-i) (n+1), γ n * t^j) * (t-1)
          = (1-c) * γ n * t^(n+1) := by
        rw [sum_mul]
        calc
          _ = ∑ i ∈ range n, (p i * (γ n * t^(n+1)) - d i * (γ n * t^(n+1))) := by
            apply sum_congr rfl
            intro i hi
            rw [← mul_sum, mul_assoc (p i), mul_assoc (γ n),
              geom_sum_Ico_mul t (show n-i ≤ n+1 by omega)]
            have ha : t^(i+1) * t^(n-i) = t^(n+1) := by
              rw [← pow_add, show i+1+(n-i) = n+1 by have := mem_range.mp hi; omega]
            rw [mul_sub, mul_sub, sub_right_inj]
            calc
              p i * (γ n * t^(n-i)) = d i * γ n * (t^(i+1) * t^(n-i)) := by dsimp [p]; ring
              _ = _ := by rw [ha]; ring
          _ = _ := by
            rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hp, one_mul]
            change γ n * t^(n+1) - c * (γ n * t^(n+1)) = _
            ring
      have hprod : (1-c) * γ n * t^(n+1) ≤ t-1 := by
        rw [← hgeom]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right htail' (sub_nonneg.mpr ht.le)
      exact ((le_div_iff₀ (by positivity : 0 < t^(n+1))).mpr hprod).trans (geometric_bound hn ht)
    · have hcz : c = 0 := le_antisymm (le_of_not_gt hc) (sum_nonneg hd)
      have hz := (sum_eq_zero_iff_of_nonneg hd).mp hcz
      have h := hrec (n-1) (by omega)
      rw [show n-1+1=n by omega] at h
      have hs : (∑ i ∈ range n, d i * γ (n-1-i)) = 0 := by
        exact sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
      rw [hs] at h
      simp only [hcz, sub_zero, one_mul]
      exact h.trans (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hc')) (hγ n)).trans
      (by positivity)

-- The real-variable estimate follows the weighted recurrence in Zakharov,
-- An isoperimetric inequality for word overlap, arXiv:2602.20143v2, Section 2.
private lemma avoidance_bound (n q : ℕ) (hn : 1 ≤ n) (A B : Finset (List (Fin q)))
    (hA : ∀ a ∈ A, List.length a = n) (hB : ∀ b ∈ B, List.length b = n)
    (havoid : ∀ a ∈ A, ∀ b ∈ B, ∀ k : ℕ, 1 ≤ k → k ≤ n → a.drop (n-k) ≠ b.take k) :
    (A.card : ℝ) * (B.card : ℝ) ≤ (q : ℝ)^(2*n) / (Real.exp 1 * (n : ℝ)) := by
  by_cases hne : A.Nonempty
  · have hq : 0 < q := by
      have hsub : A ⊆ words q n := fun a ha => mem_words.mpr (hA a ha)
      have hc := card_le_card hsub
      rw [card_words] at hc
      by_contra! h
      have hqz : q = 0 := by omega
      simp [hqz, Nat.ne_of_gt hn] at hc
      exact hne.ne_empty hc
    let S := suffixes n A
    let α : ℕ → ℝ := fun j => density q j (S j)
    let γ : ℕ → ℝ := fun j => density q j (good S j)
    let d : ℕ → ℝ := fun i => α i - α (i+1)
    have hS0 : S 0 = words q 0 := suffixes_zero hA hne
    have hα0 : α 0 = 1 := by simp only [α, hS0, density_words hq]
    have hd (i : ℕ) (hi : i < n) : density q (i+1) (loss S i) = d i :=
      density_loss hq (suffixes_subset_join hA (by omega))
    have hd0 (i : ℕ) (hi : i ∈ range n) : 0 ≤ d i :=
      hd i (mem_range.mp hi) ▸ density_nonneg _
    have hr (j : ℕ) (hj : j < n) : γ (j+1) ≤ ∑ i ∈ range (j+1), d i * γ (j-i) := by
      refine (good_recurrence hq S hS0 j).trans_eq ?_
      apply sum_congr rfl
      intro i hi
      rw [hd i (by have := mem_range.mp hi; omega)]
    have h := renewal_bound hn d γ hd0 (fun _ => density_nonneg _) (good_density_antitone hq S)
      (density_good_zero hq S) hr
    have hsum : ∑ i ∈ range n, d i = 1 - α n := by
      change (∑ i ∈ range n, (α i - α (i+1))) = _
      rw [sum_range_sub', hα0]
    rw [hsum, sub_sub_cancel] at h
    have hBB : B ⊆ good S n := by
      intro b hb
      refine mem_filter.mpr ⟨mem_words.mpr (hB b hb), ?_⟩
      intro i hi hmem
      obtain ⟨a, ha, he⟩ := mem_image.mp hmem
      exact havoid a ha b hb (i+1) (by omega) (mem_range.mp hi) he
    have hSn : S n = A := by
      ext w
      simp [S, suffixes]
    have hBγ := density_mono (k := n) hBB
    have hb := (mul_le_mul_of_nonneg_left hBγ (show 0 ≤ α n from density_nonneg _)).trans h
    have hqpow : 0 < (q : ℝ)^(2*n) := by positivity
    have hb' : ((A.card : ℝ) * (B.card : ℝ)) / (q : ℝ)^(2*n) ≤
        1 / (Real.exp 1 * (n : ℝ)) := by
      simpa only [α, hSn, density, div_mul_div_comm, ← pow_add, two_mul] using hb
    calc
      _ ≤ (1 / (Real.exp 1 * (n : ℝ))) * (q : ℝ)^(2*n) := (div_le_iff₀ hqpow).mp hb'
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
    positivity

end Proof_S_mo_508648

theorem OMA.solution : type_of% @OMA.S_mo_508648.main := by
  exact Proof_S_mo_508648.avoidance_bound
