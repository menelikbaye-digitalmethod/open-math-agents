import FormalConjectures.GreensOpenProblems.«95»

/-!
Zakharov (arXiv:2402.10808): sums of two base-`g` palindromes have density `0` (in fact
`O(X / (log X)^(1/32))`). Peeling outer blocks of `d + 2` digits from palindromes of lengths
`m + d` and `m` yields a collision, giving a factor `U / (U + t)` after `t` blocks.
-/

namespace Z95

open Finset Filter Real
open scoped Pointwise Topology

private def words (g : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l + 1 => image₂ List.cons (range g) (words g l)

private lemma mem_words {g l : ℕ} {w : List ℕ} :
    w ∈ words g l ↔ w.length = l ∧ ∀ a ∈ w, a < g := by
  induction l generalizing w with
  | zero => cases w <;> simp [words]
  | succ l ih => cases w <;> simp [words, mem_image₂, ih, and_left_comm]

private lemma words_card (g l : ℕ) : (words g l).card ≤ g ^ l := by
  induction l with
  | zero => simp [words]
  | succ l ih => exact (card_image₂_le ..).trans (by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left g ih)

private def pal (g n : ℕ) : Finset ℕ := ((words g n).filter fun w => w.reverse = w).image (Nat.ofDigits g)

private lemma mem_pal {g n p : ℕ} : p ∈ pal g n ↔ ∃ w ∈ words g n, w.reverse = w ∧ Nat.ofDigits g w = p := by
  simp [pal, and_assoc]

private def edge (g L m : ℕ) (a : List ℕ) := Nat.ofDigits g a + g ^ (L + m) * Nat.ofDigits g a.reverse

private lemma pal_split {g L m p : ℕ} (hp : p ∈ pal g (L + m + L)) :
    ∃ a ∈ words g L, ∃ q ∈ pal g m, p = edge g L m a + g ^ L * q := by
  obtain ⟨w, hw, hs, rfl⟩ := mem_pal.1 hp
  obtain ⟨hw, hd⟩ := mem_words.1 hw
  let a := w.take L; let b := (w.drop L).take m; let c := (w.drop L).drop m
  have ha : a.length = L := by simp [a, hw]
  have hb : b.length = m := by simp [b, hw]
  have hc : c.length = L := by simp [c, hw]
  have he : w = a ++ (b ++ c) := by simp [a, b, c]
  have hr : c.reverse ++ (b.reverse ++ a.reverse) = a ++ (b ++ c) := by rw [he] at hs; simpa using hs
  have hca := congrArg (List.take L) hr
  rw [List.take_left' (by simpa using hc), List.take_left' ha] at hca
  have hac : a.reverse = c := by rw [← hca, List.reverse_reverse]
  have hsym : b.reverse = b := List.append_cancel_right (hac ▸ List.append_cancel_left (hca ▸ hr))
  have hd' : ∀ x ∈ a ++ (b ++ c), x < g := he ▸ hd
  refine ⟨a, mem_words.2 ⟨ha, fun x hx => hd' x (by simp [hx])⟩, _,
    mem_pal.2 ⟨b, mem_words.2 ⟨hb, fun x hx => hd' x (by simp [hx])⟩, hsym, rfl⟩, ?_⟩
  rw [show w = a ++ b ++ a.reverse by simpa [List.append_assoc, hac] using he]
  simp only [Nat.ofDigits_append, List.length_append, ha, hb, edge]; ring

private lemma pal_card (g n : ℕ) : (pal g n).card ≤ g ^ ((n + 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · exact (card_image_le.trans (card_filter_le ..)).trans (words_card g 0)
    · exact (card_image_le.trans (card_filter_le ..)).trans (words_card g 1)
    · have sub : pal g (m + 2) ⊆ image₂ (fun a q => edge g 1 m a + g ^ 1 * q) (words g 1) (pal g m) := fun p hp => by
        obtain ⟨a, ha, q, hq, he⟩ := pal_split (L := 1) (m := m)
          (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp : p ∈ pal g (1 + m + 1))
        exact mem_image₂.2 ⟨a, ha, q, hq, he.symm⟩
      refine (card_le_card sub).trans ((card_image₂_le ..).trans ?_)
      rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul (ih m (by omega)) (by simpa using words_card g 1)

private def edgeSum (g d m : ℕ) (p : List ℕ × List ℕ) :=
  edge g (d + 2) (m + d) p.1 + edge g (d + 2) m p.2

private lemma saved {g : ℕ} (hg : 2 ≤ g) (d m : ℕ) :
    (pal g (m + d) + pal g m).card * (g ^ (2 * (d + 2)) + m / (2 * (d + 2))) ≤
      g ^ ((m + d + 1) / 2 + (m + 1) / 2) * g ^ (2 * (d + 2)) := by
  let T := 2 * (d + 2); let U := g ^ (2 * (d + 2))
  have hT : 0 < T := by dsimp [T]; omega
  have hU : 1 ≤ U := pow_pos (by omega : 0 < g) _
  have hstep (r : ℕ) : (pal g (r + T + d) + pal g (r + T)).card ≤ (U - 1) * (pal g (r + d) + pal g r).card := by
    let L := d + 2; let P := words g L ×ˢ words g L; let E := P.image (edgeSum g d r)
    have hcoll : ¬ Set.InjOn (edgeSum g d r) (P : Set (List ℕ × List ℕ)) := fun hi => by
      have dz : ∀ n, Nat.ofDigits g (List.replicate n 0) = 0 := fun n => by
        induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, Nat.ofDigits, ih]
      have dm : ∀ n, Nat.ofDigits g (List.replicate n (g - 1)) + 1 = g ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; nlinarith [show g - 1 + 1 = g by omega]
      let a := 1 :: (List.replicate d 0 ++ [1]); let b := List.replicate L 0
      let c := 0 :: (List.replicate d (g - 1) ++ [0]); let e := 1 :: 1 :: List.replicate d 0
      have ha : a ∈ words g L := by simp [mem_words, a, L]; exact ⟨by omega, by rintro _ (⟨_, rfl⟩ | rfl) <;> omega⟩
      have hb : b ∈ words g L := by simp [mem_words, b, L]; omega
      have hc : c ∈ words g L := by simp [mem_words, c, L]; exact ⟨by omega, by rintro _ (⟨_, rfl⟩ | rfl) <;> omega⟩
      have he : e ∈ words g L := by simp [mem_words, e, L]; exact ⟨by omega, fun _ => by omega⟩
      have hh : edgeSum g d r (a, b) = edgeSum g d r (c, e) := by
        simp only [edgeSum, edge, a, b, c, e, L, List.reverse_cons, List.reverse_append, List.reverse_replicate,
          List.singleton_append, List.reverse_nil, List.nil_append, List.append_assoc,
          Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil, List.length_replicate, List.length_cons,
          dz, mul_zero, add_zero, zero_add, mul_one]
        have h := dm d; simp only [pow_add, pow_succ] at *; rw [← h]; ring
      have := congrArg (fun p : List ℕ × List ℕ => p.1.head?)
        (hi (mem_product.2 ⟨ha, hb⟩) (mem_product.2 ⟨hc, he⟩) hh)
      simp [a, c] at this
    have hE : E.card < U := (lt_of_le_of_ne card_image_le fun h => hcoll (card_image_iff.1 h)).trans_le
      (by simpa [P, U, L, two_mul, pow_add] using Nat.mul_le_mul (words_card g L) (words_card g L))
    have hsub : pal g (r + T + d) + pal g (r + T) ⊆ image₂ (fun v z => v + g ^ L * z) E (pal g (r + d) + pal g r) := by
      intro v hv
      obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 hv
      obtain ⟨a, ha, p, hp', rfl⟩ := pal_split (L := L) (m := r + d) (by convert hp using 2; dsimp [L, T]; omega)
      obtain ⟨b, hb, q, hq', rfl⟩ := pal_split (L := L) (m := r) (by convert hq using 2; dsimp [L, T]; omega)
      exact mem_image₂.2 ⟨_, mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩,
        p + q, add_mem_add hp' hq', by simp only [edgeSum]; dsimp [L]; ring⟩
    exact (card_le_card hsub).trans ((card_image₂_le ..).trans (Nat.mul_le_mul_right _ (by omega)))
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < T
    · rw [Nat.div_eq_of_lt h, Nat.add_zero]
      exact Nat.mul_le_mul_right _ (card_add_le.trans (by simpa [pow_add] using Nat.mul_le_mul (pal_card g (m + d)) (pal_card g m)))
    · let r := m - T
      have he : m = r + T := by dsimp [r]; omega
      have hF : g ^ ((r + T + d + 1) / 2 + (r + T + 1) / 2) = g ^ ((r + d + 1) / 2 + (r + 1) / 2) * U := by
        dsimp [U]; rw [← pow_add]; congr 1; dsimp [T]; omega
      rw [he, Nat.add_div_right _ hT, hF]
      have hineq : (U - 1) * (U + (r / T + 1)) ≤ (U + r / T) * U := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0)
        rw [ha]; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        generalize r / T = z
        calc a * (a + 1 + (z + 1)) ≤ a * (a + 1 + (z + 1)) + (z + 1) := Nat.le_add_right ..
          _ = (a + 1 + z) * (a + 1) := by ring
      calc (pal g (r + T + d) + pal g (r + T)).card * (U + (r / T + 1))
        _ ≤ (U - 1) * (pal g (r + d) + pal g r).card * (U + (r / T + 1)) := Nat.mul_le_mul_right _ (hstep r)
        _ ≤ ((pal g (r + d) + pal g r).card * (U + r / T)) * U := by
            simpa only [mul_assoc, mul_left_comm, mul_comm] using
              Nat.mul_le_mul_left (pal g (r + d) + pal g r).card hineq
        _ ≤ _ := Nat.mul_le_mul_right _ (ih r (by omega))

private lemma count {g k j X : ℕ} (hg : 2 ≤ g) (hj : 8 ≤ j) (hk : g ^ (16 * j) ≤ k) (hX : X ≤ g ^ k) :
    (Green95.sumsOfTwo g ∩ Set.Iio X).ncard * g ^ j ≤ 32 * g ^ (k + 1) := by
  let wt (n : ℕ) := g ^ ((n + 1) / 2)
  let mass (K : ℕ) := ∑ n ∈ range (K + 1), wt n
  have hmass : ∀ K, mass K ≤ 4 * wt K := fun K => by
    induction K using Nat.strong_induction_on with
    | h K ih =>
      rcases K with _ | _ | K
      · simp [mass, wt]
      · simp [mass, wt, sum_range_succ]; omega
      · have he : wt (K + 2) = wt K * g := by dsimp [wt]; rw [show (K + 2 + 1) / 2 = (K + 1) / 2 + 1 by omega, pow_succ]
        have h1 : wt (K + 1) ≤ wt (K + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h := ih K (by omega)
        dsimp only [mass] at h ⊢; rw [sum_range_succ, sum_range_succ]; rw [he] at h1 ⊢
        nlinarith [Nat.mul_le_mul_left (wt K) hg]
  have hexp : 16 * j + 16 ≤ g ^ j := (show ∀ n, 8 ≤ n → 16 * n + 16 ≤ g ^ n from fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_trans (by decide : 16 * 8 + 16 ≤ 2 ^ 8) (Nat.pow_le_pow_left hg _)
    | succ m _ ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (g ^ m) hg]) j hj
  let allP (K : ℕ) := (range (K + 1)).biUnion (pal g)
  let I := Icc (k - 2 * j) k
  let far := allP k + allP (k - 2 * j)
  let near := I.biUnion fun n => I.biUnion fun m => pal g n + pal g m
  have hsub : Green95.sumsOfTwo g ∩ Set.Iio X ⊆ (↑(far ∪ near) : Set ℕ) := by
    rintro _ ⟨⟨p, q, sp, sq, rfl⟩, hl⟩
    let n := (g.digits p).length; let m := (g.digits q).length
    have hp' : p ∈ pal g n := mem_pal.2 ⟨g.digits p, mem_words.2 ⟨rfl, fun _ => Nat.digits_lt_base hg⟩, sp, Nat.ofDigits_digits ..⟩
    have hq' : q ∈ pal g m := mem_pal.2 ⟨g.digits q, mem_words.2 ⟨rfl, fun _ => Nat.digits_lt_base hg⟩, sq, Nat.ofDigits_digits ..⟩
    have hn : n ≤ k := (Nat.digits_length_le_iff hg p).2 (by change p + q < X at hl; omega)
    have hm : m ≤ k := (Nat.digits_length_le_iff hg q).2 (by change p + q < X at hl; omega)
    have ins {a l K : ℕ} (h : a ∈ pal g l) (hl : l ≤ K) : a ∈ allP K := mem_biUnion.2 ⟨l, mem_range.2 (by omega), h⟩
    change p + q ∈ far ∪ near
    by_cases hm' : m ≤ k - 2 * j
    · exact mem_union_left _ (add_mem_add (ins hp' hn) (ins hq' hm'))
    by_cases hn' : n ≤ k - 2 * j
    · rw [Nat.add_comm]; exact mem_union_left _ (add_mem_add (ins hq' hm) (ins hp' hn'))
    · exact mem_union_right _ (mem_biUnion.2 ⟨n, mem_Icc.2 ⟨by omega, hn⟩,
        mem_biUnion.2 ⟨m, mem_Icc.2 ⟨by omega, hm⟩, add_mem_add hp' hq'⟩⟩)
  have hcard : (Green95.sumsOfTwo g ∩ Set.Iio X).ncard ≤ far.card + near.card := by
    have := Set.ncard_le_ncard hsub (far ∪ near).finite_toSet
    rw [Set.ncard_coe_finset] at this; exact this.trans (card_union_le ..)
  have hall (K : ℕ) : (allP K).card ≤ mass K := card_biUnion_le.trans (sum_le_sum fun _ _ => pal_card g _)
  have hkj : 2 * j ≤ k := by have : g ^ j ≤ g ^ (16 * j) := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hfar' : far.card * g ^ j ≤ 16 * (wt k) ^ 2 := by
    have hpow : wt (k - 2 * j) * g ^ j = wt k := by dsimp [wt]; rw [← pow_add]; congr 1; omega
    calc far.card * g ^ j
      _ ≤ (4 * wt k * (4 * wt (k - 2 * j))) * g ^ j :=
          Nat.mul_le_mul_right _ ((card_add_le.trans (Nat.mul_le_mul (hall _) (hall _))).trans
            (Nat.mul_le_mul (hmass _) (hmass _)))
      _ = _ := by rw [← hpow]; ring
  have hnear' : near.card * g ^ j ≤ 16 * (wt k) ^ 2 := by
    have hord {m n : ℕ} (hm : k - 2 * j ≤ m) (hn : n ≤ k) (hmn : m ≤ n) :
        (pal g n + pal g m).card * g ^ j ≤ wt n * wt m := by
      let d := n - m; let T := 2 * (d + 2); let U := g ^ (2 * (d + 2))
      have hU : U ≤ g ^ (4 * j + 4) := Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)
      have hsm : U * g ^ j * T ≤ g ^ (6 * j + 4) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hU) (by dsimp [T, d]; omega : T ≤ g ^ j)).trans
          (by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
      have hrest : g ^ (6 * j + 4) + 2 * j ≤ k := by
        have h1 : g ^ j ≤ g ^ (6 * j + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : g ^ (6 * j + 4 + 1) ≤ g ^ (16 * j) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at h2; have := Nat.mul_le_mul_left (g ^ (6 * j + 4)) hg; omega
      have hdiv : U * g ^ j ≤ m / T := (Nat.le_div_iff_mul_le (by dsimp [T]; omega)).2 (by omega)
      have h' : (pal g (m + d) + pal g m).card * g ^ j * U ≤ g ^ ((m + d + 1) / 2 + (m + 1) / 2) * U := by
        rw [mul_assoc, mul_comm (g ^ j)]
        exact (Nat.mul_le_mul_left _ (hdiv.trans (Nat.le_add_left ..))).trans (saved hg d m)
      simpa [wt, show m + d = n by dsimp [d]; omega, pow_add] using
        Nat.le_of_mul_le_mul_right h' (pow_pos (by omega : 0 < g) _)
    have hs : (∑ n ∈ I, wt n) ≤ mass k :=
      sum_le_sum_of_subset fun n hn => mem_range.2 (by have := (mem_Icc.1 hn).2; omega)
    have h1 : near.card * g ^ j ≤ mass k * mass k := calc
      near.card * g ^ j ≤ (∑ n ∈ I, ∑ m ∈ I, (pal g n + pal g m).card) * g ^ j :=
          Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
      _ = ∑ n ∈ I, ∑ m ∈ I, (pal g n + pal g m).card * g ^ j := by simp only [sum_mul]
      _ ≤ ∑ n ∈ I, ∑ m ∈ I, wt n * wt m := sum_le_sum fun n hn => sum_le_sum fun m hm => by
          rcases le_total m n with h | h
          · exact hord (mem_Icc.1 hm).1 (mem_Icc.1 hn).2 h
          · simpa [add_comm, mul_comm] using hord (mem_Icc.1 hn).1 (mem_Icc.1 hm).2 h
      _ = (∑ n ∈ I, wt n) * (∑ n ∈ I, wt n) := by rw [sum_mul]; simp only [mul_sum]
      _ ≤ mass k * mass k := Nat.mul_le_mul hs hs
    exact h1.trans (by nlinarith [hmass k])
  have hw : (wt k) ^ 2 ≤ g ^ (k + 1) := by dsimp [wt]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_right (g ^ j) hcard
  rw [add_mul] at this; nlinarith

theorem main : type_of% @Green95.green_95 := by
  intro g hg
  let S := Green95.sumsOfTwo g
  have hinv : Tendsto (fun n : ℕ => (Real.log n ^ (1 / 32 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have ht : Tendsto (S.partialDensity Set.univ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by unfold Set.partialDensity; positivity) ?_ hinv
    let b := g ^ 16
    have hb : 1 < b := one_lt_pow₀ (by omega : 1 < g) (by decide)
    filter_upwards [eventually_ge_atTop (max 2 (g ^ (b ^ 32)))] with X hX
    have hX2 := (le_max_left 2 (g ^ (b ^ 32))).trans hX
    let k := Nat.log g X + 1; let j := Nat.log b k
    have hx : X ≤ g ^ k := (Nat.lt_pow_succ_log_self hg X).le
    have hx' : g ^ (Nat.log g X) ≤ X := Nat.pow_log_le_self _ (by omega)
    have hj : 32 ≤ j := Nat.le_log_of_pow_le hb
      (Nat.le_trans (Nat.le_log_of_pow_le hg ((le_max_right 2 _).trans hX)) (Nat.le_succ _))
    have hk : g ^ (16 * j) ≤ k := by rw [pow_mul]; exact Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
    have hk' : k ≤ g ^ (16 * (j + 1)) := by rw [pow_mul]; exact (Nat.lt_pow_succ_log_self hb k).le
    let C := 32 * g ^ 2
    have hbound : (S ∩ Set.Iio X).ncard * g ^ j ≤ C * X := by
      apply (count hg (by omega) hk hx).trans
      dsimp only [k, C]; rw [pow_succ, pow_succ]; nlinarith [Nat.mul_le_mul_right (32 * g * g) hx']
    have hC : C ≤ g ^ 7 := by
      have : 32 ≤ g ^ 5 := (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_left hg 5
      dsimp [C]; exact (Nat.mul_le_mul_right (g ^ 2) this).trans_eq (by rw [← pow_add])
    have hpow : C ^ 32 * (k * g) ≤ (g ^ j) ^ 32 := calc
      _ ≤ (g ^ 7) ^ 32 * (g ^ (16 * (j + 1)) * g) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hC 32) (Nat.mul_le_mul_right _ hk')
      _ = g ^ (7 * 32 + 16 * (j + 1) + 1) := by simp only [pow_add, pow_mul, pow_one]; ring
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hl0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hlog : Real.log X ≤ (k : ℝ) * g := by
      have hh := Real.log_le_log hX0 (show (X : ℝ) ≤ (g : ℝ) ^ k by exact_mod_cast hx)
      rw [Real.log_pow] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
    have hscale : (C : ℝ) * Real.log X ^ (1 / 32 : ℝ) ≤ (g ^ j : ℕ) := by
      refine le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hl0.le, show (1 / 32 : ℝ) * (32 : ℕ) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (by exact_mod_cast hpow)
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    rw [div_le_iff₀ hX0, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl0 _)]
    refine le_of_mul_le_mul_left (a := (C : ℝ)) ?_ (by dsimp [C]; positivity)
    calc (C : ℝ) * (((S ∩ Set.Iio X).ncard : ℝ) * Real.log X ^ (1 / 32 : ℝ))
      _ = ((S ∩ Set.Iio X).ncard : ℝ) * ((C : ℝ) * Real.log X ^ (1 / 32 : ℝ)) := by ring
      _ ≤ ((S ∩ Set.Iio X).ncard : ℝ) * (g ^ j : ℕ) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ ≤ _ := by exact_mod_cast hbound
  rw [Set.lowerDensity, ht.liminf_eq]; exact lt_irrefl _

end Z95

theorem OMA.solution : type_of% @Green95.green_95 := Z95.main
