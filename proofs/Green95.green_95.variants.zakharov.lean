import FormalConjectures.GreensOpenProblems.«95»

open Finset Filter Real
open scoped Pointwise Topology

namespace Z95
private def words (g : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l + 1 => image₂ List.cons (range g) (words g l)
end Z95

open Z95

theorem OMA.solution : type_of% @Green95.green_95.variants.zakharov := by
  have mw {g l : ℕ} {w : List ℕ} : w ∈ words g l ↔ w.length = l ∧ ∀ a ∈ w, a < g := by
    induction l generalizing w with
    | zero => cases w <;> simp [words]
    | succ l ih => cases w with | nil => simp [words, mem_image₂] | cons a w => simp [words, mem_image₂, ih, and_left_comm]
  have wc (g l : ℕ) : (words g l).card ≤ g ^ l := by
    induction l with
    | zero => simp [words]
    | succ l ih => exact (card_image₂_le ..).trans (by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left g ih)
  let pal (g n : ℕ) := ((words g n).filter fun w => w.reverse = w).image (Nat.ofDigits g)
  have mpal {g n p : ℕ} : p ∈ pal g n ↔ ∃ w ∈ words g n, w.reverse = w ∧ Nat.ofDigits g w = p := by simp [pal, and_assoc]
  let edge (g L m : ℕ) (a : List ℕ) := Nat.ofDigits g a + g ^ (L + m) * Nat.ofDigits g a.reverse
  have psplit {g L m p : ℕ} (hp : p ∈ pal g (L + m + L)) : ∃ a ∈ words g L, ∃ q ∈ pal g m, p = edge g L m a + g ^ L * q := by
    obtain ⟨w, hw, hs, rfl⟩ := mpal.mp hp
    obtain ⟨hw, hd⟩ := mw.mp hw
    let a := w.take L; let b := (w.drop L).take m; let c := (w.drop L).drop m
    have ha : a.length = L := by simp [a, hw]
    have hb : b.length = m := by simp [b, hw]
    have hc : c.length = L := by simp [c, hw]
    have he : w = a ++ (b ++ c) := by simp [a, b, c]
    have hr : c.reverse ++ (b.reverse ++ a.reverse) = a ++ (b ++ c) := (by simp : _ = (a ++ (b ++ c)).reverse).trans (he ▸ hs)
    have hca := congrArg (List.take L) hr
    rw [List.take_left' (by simpa using hc), List.take_left' ha] at hca
    have hac : a.reverse = c := by rw [← hca, List.reverse_reverse]
    have hsym : b.reverse = b := by rw [hca] at hr; exact List.append_cancel_right (hac ▸ List.append_cancel_left hr)
    have hd' : ∀ x ∈ a ++ (b ++ c), x < g := he ▸ hd
    have haW : a ∈ words g L := mw.mpr ⟨ha, fun x hx => hd' x (by simp [hx])⟩
    have hbW : b ∈ words g m := mw.mpr ⟨hb, fun x hx => hd' x (by simp [hx])⟩
    refine ⟨a, haW, _, mpal.mpr ⟨b, hbW, hsym, rfl⟩, ?_⟩
    rw [show w = a ++ b ++ a.reverse by simpa [List.append_assoc, hac] using he]
    simp only [Nat.ofDigits_append, List.length_append, ha, hb, edge]; ring
  have pcard (g n : ℕ) : (pal g n).card ≤ g ^ ((n + 1) / 2) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · exact (card_image_le.trans (card_filter_le ..)).trans (wc g 0)
      · exact (card_image_le.trans (card_filter_le ..)).trans (wc g 1)
      · have sub : pal g (m + 2) ⊆ image₂ (fun a q => edge g 1 m a + g ^ 1 * q) (words g 1) (pal g m) := fun p hp => by
          obtain ⟨a, ha, q, hq, he⟩ := psplit (L := 1) (m := m) (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp : p ∈ pal g (1 + m + 1))
          exact mem_image₂.mpr ⟨a, ha, q, hq, he.symm⟩
        refine (card_le_card sub).trans ((card_image₂_le ..).trans ?_)
        rw [show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, pow_succ, mul_comm]
        exact Nat.mul_le_mul (ih m (by omega)) (by simpa using wc g 1)
  intro g hg
  have dz (d : ℕ) : Nat.ofDigits g (List.replicate d 0) = 0 := by
    induction d with | zero => rfl | succ d ih => simp [List.replicate_succ, Nat.ofDigits, ih]
  have dmax (d : ℕ) : Nat.ofDigits g (List.replicate d (g - 1)) + 1 = g ^ d := by
    induction d with | zero => simp | succ d ih => simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]; rw [← ih]; have : g - 1 + 1 = g := (by omega); nlinarith
  let wt (n : ℕ) := g ^ ((n + 1) / 2)
  let mass (k : ℕ) := ∑ n ∈ range (k + 1), wt n
  have hmass (k : ℕ) : mass k ≤ 4 * wt k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp [mass, wt]
      · simp [mass, wt, sum_range_succ]; omega
      · have h := ih k (by omega)
        have he : wt (k + 2) = wt k * g := by dsimp only [wt]; rw [show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ]
        have h1 : wt (k + 1) ≤ wt (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [mass]; rw [sum_range_succ, sum_range_succ]
        change mass k + wt (k + 1) + wt (k + 2) ≤ _; rw [he] at h1 ⊢
        nlinarith [Nat.mul_le_mul_left (wt k) hg]
  have hexp {j : ℕ} (hj : 8 ≤ j) : 16 * j + 16 ≤ g ^ j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_trans (by decide : 16 * 8 + 16 ≤ 2 ^ 8) (Nat.pow_le_pow_left hg _)
    | succ n _ ih => rw [pow_succ]; have := Nat.mul_le_mul_right (g ^ n) hg; nlinarith
  have hsaved (d m : ℕ) : (pal g (m + d) + pal g m).card * (g ^ (2 * (d + 2)) + m / (2 * (d + 2))) ≤
      g ^ ((m + d + 1) / 2 + (m + 1) / 2) * g ^ (2 * (d + 2)) := by
    let T := 2 * (d + 2); let U := g ^ T
    have hT : 0 < T := by omega
    have hU : 1 ≤ U := pow_pos (by omega : 0 < g) _
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m < T
      · rw [Nat.div_eq_of_lt h, Nat.add_zero]
        exact Nat.mul_le_mul_right _ (card_add_le.trans (by simpa [pow_add] using Nat.mul_le_mul (pcard g (m + d)) (pcard g m)))
      · let r := m - T; have he : m = r + T := by omega
        have hr := ih r (by omega)
        have hstep : (pal g (r + T + d) + pal g (r + T)).card ≤ (U - 1) * (pal g (r + d) + pal g r).card := by
          let L := d + 2; let P := words g L ×ˢ words g L
          let es (p : List ℕ × List ℕ) := edge g L (r + d) p.1 + edge g L r p.2
          let E := P.image es
          have hcol : ¬Set.InjOn es ↑P := fun hi => by
            let a := 1 :: (List.replicate d 0 ++ [1]); let b := List.replicate L 0
            let c := 0 :: (List.replicate d (g - 1) ++ [0]); let e := 1 :: 1 :: List.replicate d 0
            have ha : a ∈ words g L := mw.mpr ⟨by simp [a, L], fun x hx => by simp [a] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega⟩
            have hb : b ∈ words g L := mw.mpr ⟨by simp [b], fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega⟩
            have hc : c ∈ words g L := mw.mpr ⟨by simp [c, L], fun x hx => by simp [c] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega⟩
            have he' : e ∈ words g L := mw.mpr ⟨by simp [e, L], fun x hx => by simp [e] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega⟩
            have hh : es (a, b) = es (c, e) := by
              simp only [es, edge, a, b, c, e, L, List.reverse_cons, List.reverse_append, List.reverse_replicate,
                List.reverse_singleton, List.singleton_append, List.reverse_nil, List.nil_append, List.append_assoc,
                Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil, List.length_replicate, List.length_cons,
                List.length_nil, dz, mul_zero, add_zero, zero_add, one_mul, mul_one, pow_zero]
              have hd := dmax d; simp only [pow_add, pow_succ, pow_one] at *; rw [← hd]; ring
            have heq := hi (mem_product.mpr ⟨ha, hb⟩) (mem_product.mpr ⟨hc, he'⟩) hh
            have := congrArg (fun p : List ℕ × List ℕ => p.1.head?) heq; simp [a, c] at this
          have hE : E.card < U := (lt_of_le_of_ne card_image_le fun h => hcol (card_image_iff.mp h)).trans_le
            (by simpa [P, U, T, L, two_mul, pow_add] using Nat.mul_le_mul (wc g L) (wc g L))
          have hsub : pal g (r + T + d) + pal g (r + T) ⊆ image₂ (fun v z => v + g ^ L * z) E (pal g (r + d) + pal g r) := fun v hv => by
            obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hv
            obtain ⟨a, ha, p, hp', rfl⟩ := psplit (L := L) (m := r + d) (by convert hp using 2; dsimp only [L, T]; omega)
            obtain ⟨b, hb, q, hq', rfl⟩ := psplit (L := L) (m := r) (by convert hq using 2; dsimp only [L, T]; omega)
            exact mem_image₂.mpr ⟨_, mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩, p + q, add_mem_add hp' hq', by dsimp only [es, L]; ring⟩
          exact (card_le_card hsub).trans ((card_image₂_le ..).trans (Nat.mul_le_mul_right _ (by omega)))
        have hF : g ^ ((r + T + d + 1) / 2 + (r + T + 1) / 2) = g ^ ((r + d + 1) / 2 + (r + 1) / 2) * U := by
          dsimp only [U]; rw [← pow_add]; congr 1; dsimp only [T]; omega
        rw [he, Nat.add_div_right _ hT, hF]
        calc _ ≤ (U - 1) * (pal g (r + d) + pal g r).card * (U + (r / T + 1)) := Nat.mul_le_mul_right _ hstep
          _ ≤ (pal g (r + d) + pal g r).card * (U + r / T) * U := by
              have hq : (U - 1) * (U + (r / T + 1)) ≤ (U + r / T) * U := by
                obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0)
                rw [ha]; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; generalize r / T = z
                exact (Nat.le_add_right _ (z + 1)).trans_eq (by ring)
              convert Nat.mul_le_mul_left (pal g (r + d) + pal g r).card hq using 1 <;> ring
          _ ≤ _ := Nat.mul_le_mul_right _ hr
  refine ⟨1 / 32, by norm_num, ?_⟩
  let b := g ^ 16
  have hb : 1 < b := one_lt_pow₀ (by omega : 1 < g) (by decide)
  filter_upwards [eventually_ge_atTop (max 2 (g ^ (b ^ 32)))] with X hX
  have hX2 := (le_max_left 2 (g ^ (b ^ 32))).trans hX
  let k := Nat.log g X + 1; let j := Nat.log b k
  have hx : X ≤ g ^ k := (Nat.lt_pow_succ_log_self hg X).le
  have hx' : g ^ (Nat.log g X) ≤ X := Nat.pow_log_le_self _ (by omega)
  have hj : 32 ≤ j := Nat.le_log_of_pow_le hb ((Nat.le_log_of_pow_le hg ((le_max_right 2 (g ^ (b ^ 32))).trans hX)).trans (Nat.le_succ _))
  have hk : g ^ (16 * j) ≤ k := by rw [pow_mul]; exact Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have hk' : k ≤ g ^ (16 * (j + 1)) := by rw [pow_mul]; exact (Nat.lt_pow_succ_log_self hb k).le
  have hj8 : 8 ≤ j := by omega
  have hcnt : (Green95.sumsOfTwoPositive g ∩ Set.Iio X).ncard * g ^ j ≤ 32 * g ^ (k + 1) := by
    let allP (K : ℕ) := (range (K + 1)).biUnion (pal g)
    let far := allP k + allP (k - 2 * j)
    let I := Icc (k - 2 * j) k
    let near := I.biUnion fun n => I.biUnion fun m => pal g n + pal g m
    have hsub : Green95.sumsOfTwoPositive g ∩ Set.Iio X ⊆ (↑(far ∪ near) : Set ℕ) := by
      rintro s ⟨⟨p, q, hp, hq, sp, sq, rfl⟩, hl⟩
      change p + q < X at hl
      let n := (g.digits p).length; let m := (g.digits q).length
      have hp' : p ∈ pal g n := mpal.mpr ⟨g.digits p, mw.mpr ⟨rfl, fun _ => Nat.digits_lt_base hg⟩, sp, Nat.ofDigits_digits ..⟩
      have hq' : q ∈ pal g m := mpal.mpr ⟨g.digits q, mw.mpr ⟨rfl, fun _ => Nat.digits_lt_base hg⟩, sq, Nat.ofDigits_digits ..⟩
      have hn : n ≤ k := (Nat.digits_length_le_iff hg p).mpr (by omega)
      have hm : m ≤ k := (Nat.digits_length_le_iff hg q).mpr (by omega)
      have ins {a l K : ℕ} (h : a ∈ pal g l) (hl : l ≤ K) : a ∈ allP K := mem_biUnion.mpr ⟨l, mem_range.mpr (by omega), h⟩
      change p + q ∈ far ∪ near
      by_cases hm' : m ≤ k - 2 * j; · exact mem_union_left _ (add_mem_add (ins hp' hn) (ins hq' hm'))
      by_cases hn' : n ≤ k - 2 * j; · rw [Nat.add_comm]; exact mem_union_left _ (add_mem_add (ins hq' hm) (ins hp' hn'))
      exact mem_union_right _ (mem_biUnion.mpr ⟨n, mem_Icc.mpr ⟨by omega, hn⟩, mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨by omega, hm⟩, add_mem_add hp' hq'⟩⟩)
    have hcard := Set.ncard_le_ncard hsub (far ∪ near).finite_toSet; rw [Set.ncard_coe_finset] at hcard
    have hkj : 2 * j ≤ k := by have := hexp hj8; have : g ^ j ≤ g ^ (16 * j) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpow : wt (k - 2 * j) * g ^ j = wt k := by dsimp only [wt]; rw [← pow_add]; congr 1; omega
    have hac (K : ℕ) : (allP K).card ≤ mass K := card_biUnion_le.trans (sum_le_sum fun _ _ => pcard g _)
    have hfar' : far.card * g ^ j ≤ 16 * (wt k) ^ 2 :=
      (Nat.mul_le_mul_right _ ((card_add_le.trans (Nat.mul_le_mul (hac _) (hac _))).trans (Nat.mul_le_mul (hmass _) (hmass _)))).trans_eq (by rw [← hpow]; ring)
    have hno {m n : ℕ} (hm : k - 2 * j ≤ m) (hn : n ≤ k) (hmn : m ≤ n) : (pal g n + pal g m).card * g ^ j ≤ wt n * wt m := by
      let d := n - m; let T := 2 * (d + 2); let U := g ^ T
      have hJ := hexp hj8; have hT : T ≤ g ^ j := by dsimp only [T, d]; omega
      have hU : U ≤ g ^ (4 * j + 4) := Nat.pow_le_pow_right (by omega) (by dsimp only [T, d]; omega)
      have hsm : U * g ^ j * T ≤ g ^ (6 * j + 4) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hU) hT).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; omega)
      have hrest : g ^ (6 * j + 4) + 2 * j ≤ k := by
        have : g ^ j ≤ g ^ (6 * j + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : g ^ (6 * j + 4 + 1) ≤ g ^ (16 * j) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at h2; have := Nat.mul_le_mul_left (g ^ (6 * j + 4)) hg; omega
      have hdiv : U * g ^ j ≤ m / T := (Nat.le_div_iff_mul_le (by dsimp only [T]; omega)).mpr (by omega)
      have h' : (pal g (m + d) + pal g m).card * g ^ j * U ≤ g ^ ((m + d + 1) / 2 + (m + 1) / 2) * U := by
        rw [mul_assoc, mul_comm (g ^ j)]; exact (Nat.mul_le_mul_left _ (hdiv.trans (Nat.le_add_left ..))).trans (hsaved d m)
      have out := Nat.le_of_mul_le_mul_right h' (pow_pos (by omega : 0 < g) _)
      simpa [wt, show m + d = n by dsimp only [d]; omega, pow_add] using out
    have hnear' : near.card * g ^ j ≤ (4 * wt k) * (4 * wt k) := by
      have hs : ∑ n ∈ I, wt n ≤ mass k := sum_le_sum_of_subset fun n hn => mem_range.mpr (by have := (mem_Icc.mp hn).2; omega)
      have hnc : near.card * g ^ j ≤ mass k * mass k := calc
        _ ≤ (∑ n ∈ I, ∑ m ∈ I, (pal g n + pal g m).card) * g ^ j := Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
        _ = ∑ n ∈ I, ∑ m ∈ I, (pal g n + pal g m).card * g ^ j := by simp only [sum_mul]
        _ ≤ ∑ n ∈ I, ∑ m ∈ I, wt n * wt m := sum_le_sum fun n hn => sum_le_sum fun m hm =>
            (le_total m n).elim (hno (mem_Icc.mp hm).1 (mem_Icc.mp hn).2) fun h => by simpa [add_comm, mul_comm] using hno (mem_Icc.mp hn).1 (mem_Icc.mp hm).2 h
        _ = (∑ n ∈ I, wt n) * (∑ n ∈ I, wt n) := by rw [sum_mul]; simp only [mul_sum]
        _ ≤ _ := Nat.mul_le_mul hs hs
      exact hnc.trans (Nat.mul_le_mul (hmass k) (hmass k))
    have hw : (wt k) ^ 2 ≤ g ^ (k + 1) := by dsimp only [wt]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h := Nat.mul_le_mul_right (g ^ j) (hcard.trans (card_union_le ..)); rw [add_mul] at h; nlinarith
  let A := (Green95.sumsOfTwoPositive g ∩ Set.Iio X).ncard; let C := 32 * g ^ 2
  have hbd : A * g ^ j ≤ C * X := hcnt.trans <| by dsimp only [k, C]; rw [pow_succ, pow_succ]; nlinarith [Nat.mul_le_mul_right (32 * g * g) hx']
  have hC : C ≤ g ^ 7 := (Nat.mul_le_mul_right _ ((show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_left hg 5)).trans_eq (pow_add ..).symm
  have hpow : C ^ 32 * (k * g) ≤ (g ^ j) ^ 32 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hC 32) (Nat.mul_le_mul_right _ hk')).trans <| by
      rw [show (g ^ 7) ^ 32 * (g ^ (16 * (j + 1)) * g) = g ^ (7 * 32 + 16 * (j + 1) + 1) by simp only [pow_add, pow_mul, pow_one]; ring, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  have hl0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog : Real.log X ≤ (k : ℝ) * g := by
    have hh := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hx : (X : ℝ) ≤ (g : ℝ) ^ k)
    rw [Real.log_pow] at hh; exact hh.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
  have hscale : (C : ℝ) * Real.log X ^ (1 / 32 : ℝ) ≤ (g ^ j : ℕ) :=
    le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity) <| by
      rw [mul_pow, ← Real.rpow_mul_natCast hl0.le]; norm_num
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (by exact_mod_cast hpow)
  refine (le_div_iff₀ (Real.rpow_pos_of_pos hl0 _)).mpr <| le_of_mul_le_mul_left (a := (C : ℝ)) ?_ (by dsimp only [C]; positivity)
  calc (C : ℝ) * ((A : ℝ) * Real.log X ^ (1 / 32 : ℝ)) = (A : ℝ) * ((C : ℝ) * Real.log X ^ (1 / 32 : ℝ)) := by ring
    _ ≤ (A : ℝ) * (g ^ j : ℕ) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ _ := by exact_mod_cast hbd
