import OMAStatements.S_oeis_a383093
import Mathlib
open Finset Nat Set Multiset

namespace OMA.P_oeis_a383093
open OMA.S_oeis_a383093

def G (s : ℕ) (V : Multiset ℕ) : Multiset (Multiset ℕ) :=
  V.map (fun v => replicate (s / v) v)

def val (b : Multiset ℕ) : ℕ := b.sum / card b

lemma val_replicate {k v : ℕ} (hk : k ≠ 0) : val (Multiset.replicate k v) = v := by
  simp [val, Multiset.sum_replicate, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]

lemma G_sum (s : ℕ) (V : Multiset ℕ) :
    (G s V).sum = V.bind (fun v => replicate (s / v) v) := rfl

lemma count_bind_rep (m : ℕ → ℕ) (V : Multiset ℕ) (x : ℕ) :
    (V.bind (fun v => replicate (m v) v)).count x = V.count x * m x := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons b V ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.count_replicate,
      count_cons]
    by_cases h : b = x
    · subst h; simp; ring
    · simp [h, Ne.symm h]

lemma mem_bind_rep {m : ℕ → ℕ} {V : Multiset ℕ} (hm : ∀ v ∈ V, m v ≠ 0) (x : ℕ) :
    x ∈ V.bind (fun v => replicate (m v) v) ↔ x ∈ V := by
  rw [mem_bind]
  constructor
  · rintro ⟨v, hv, hx⟩
    rw [(mem_replicate.1 hx).2]; exact hv
  · intro hx
    exact ⟨x, hx, mem_replicate.2 ⟨hm x hx, rfl⟩⟩

lemma sum_sum_eq {P : Multiset (Multiset ℕ)} {s : ℕ} (hs : ∀ b ∈ P, b.sum = s) :
    P.sum.sum = card P * s := by
  have h1 := sum_join (S := P)
  simp only [join] at h1
  rw [h1, map_congr rfl hs, map_const', sum_replicate, smul_eq_mul]

lemma G_prop {s : ℕ} {V : Multiset ℕ} (hs : 0 < s) (hV : ∀ v ∈ V, 0 < v ∧ v ∣ s) :
    ConstBlocks (G s V) ∧ CommonSum (G s V) ∧ (∀ x ∈ (G s V).sum, 0 < x) ∧
    (G s V).sum.sum = card V * s ∧ (G s V).map val = V := by
  have key : ∀ v ∈ V, s / v ≠ 0 ∧ s / v * v = s := fun v hv =>
    ⟨(div_pos (le_of_dvd hs (hV v hv).2) (hV v hv).1).ne',
      Nat.div_mul_cancel (hV v hv).2⟩
  have hsum : ∀ b ∈ G s V, b.sum = s := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
    simp [sum_replicate, (key v hv).2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hb
    refine ⟨?_, v, by simp⟩
    intro h
    exact (key v hv).1 (by simpa using congrArg Multiset.card h)
  · intro b hb c hc; rw [hsum b hb, hsum c hc]
  · intro x hx
    rw [G_sum, mem_bind_rep (fun v hv => (key v hv).1)] at hx
    exact (hV x hx).1
  · rw [sum_sum_eq hsum]; simp [G]
  · rw [G, Multiset.map_map]
    conv_rhs => rw [← map_id V]
    exact map_congr rfl fun v hv => val_replicate (key v hv).1

lemma block_eq {b : Multiset ℕ} {s : ℕ} (hb : b ≠ 0 ∧ ∃ v, b = replicate (card b) v)
    (hpos : ∀ x ∈ b, 0 < x) (hs : b.sum = s) :
    0 < val b ∧ val b ∣ s ∧ b = replicate (s / val b) (val b) := by
  obtain ⟨hb0, v, hv⟩ := hb
  generalize card b = k at hv
  subst hv
  have hk : k ≠ 0 := by
    rintro rfl
    exact hb0 (replicate_zero v)
  rw [val_replicate hk]
  have hv : 0 < v := hpos v (mem_replicate.2 ⟨hk, rfl⟩)
  simp only [sum_replicate, smul_eq_mul] at hs
  subst hs
  exact ⟨hv, Dvd.intro_left k rfl, by rw [Nat.mul_div_cancel _ hv]⟩

lemma P_eq {P : Multiset (Multiset ℕ)} {s : ℕ} (hc : ConstBlocks P) (hpos : ∀ x ∈ P.sum, 0 < x)
    (hs : ∀ b ∈ P, b.sum = s) :
    (∀ v ∈ P.map val, 0 < v ∧ v ∣ s) ∧ G s (P.map val) = P := by
  have hb : ∀ b ∈ P, 0 < val b ∧ val b ∣ s ∧ b = replicate (s / val b) (val b) :=
    fun b hbP => block_eq (hc b hbP)
      (fun x hx => hpos x ((mem_join (S := P)).2 ⟨b, hbP, hx⟩)) (hs b hbP)
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨b, hbP, rfl⟩ := mem_map.1 hv
    exact ⟨(hb b hbP).1, (hb b hbP).2.1⟩
  · rw [G, Multiset.map_map]
    conv_rhs => rw [← map_id P]
    exact map_congr rfl fun b hbP => ((hb b hbP).2.2).symm


def Td (d : ℕ) : Set (Multiset ℕ) :=
  {V | V ≠ 0 ∧ (∀ v ∈ V, 0 < v) ∧ V.lcm * card V = d}

def T (n : ℕ) : Set (Multiset ℕ) :=
  {V | V ≠ 0 ∧ (∀ v ∈ V, 0 < v) ∧ V.lcm * card V ∣ n}

def H (V : Multiset ℕ) : Multiset ℕ := V.bind (fun v => replicate (V.lcm / v) v)

lemma lcm_pos {V : Multiset ℕ} (hV : ∀ v ∈ V, 0 < v) : 0 < V.lcm := by
  rcases Nat.eq_zero_or_pos V.lcm with h | h
  · exact absurd (hV 0 ((lcm_eq_zero_iff V).1 h)) (lt_irrefl 0)
  · exact h

lemma lcm_props {V : Multiset ℕ} (hV : ∀ v ∈ V, 0 < v) : ∀ v ∈ V, 0 < v ∧ v ∣ V.lcm :=
  fun v hv => ⟨hV v hv, dvd_lcm hv⟩

lemma H_eq (V : Multiset ℕ) : H V = (G V.lcm V).sum := rfl

lemma H_ne {V : Multiset ℕ} (hV : ∀ v ∈ V, 0 < v) : ∀ v ∈ V, V.lcm / v ≠ 0 := fun v hv =>
  (div_pos (le_of_dvd (lcm_pos hV) (dvd_lcm hv)) (hV v hv)).ne'

lemma lcm_congr {V W : Multiset ℕ} (h : ∀ x, x ∈ V ↔ x ∈ W) : V.lcm = W.lcm :=
  dvd_antisymm (lcm_dvd.2 fun b hb => dvd_lcm ((h b).1 hb))
    (lcm_dvd.2 fun b hb => dvd_lcm ((h b).2 hb))

lemma H_inj {V W : Multiset ℕ} (hV : ∀ v ∈ V, 0 < v) (hW : ∀ v ∈ W, 0 < v) (h : H V = H W) :
    V = W := by
  have hL : V.lcm = W.lcm := by
    have h1 : (H V).lcm = V.lcm := lcm_congr (mem_bind_rep (H_ne hV))
    have h2 : (H W).lcm = W.lcm := lcm_congr (mem_bind_rep (H_ne hW))
    rw [← h1, ← h2, h]
  ext x
  have hc := congrArg (count x) h
  unfold H at hc
  rw [count_bind_rep (fun v => V.lcm / v), count_bind_rep (fun v => W.lcm / v), hL] at hc
  by_cases hx : x ∈ V ∨ x ∈ W
  · have hpos : 0 < W.lcm / x := by
      rcases hx with hx | hx
      · rw [← hL]; exact pos_of_ne_zero (H_ne hV x hx)
      · exact pos_of_ne_zero (H_ne hW x hx)
    exact eq_of_mul_eq_mul_right hpos hc
  · rw [not_or] at hx
    rw [count_eq_zero.2 hx.1, count_eq_zero.2 hx.2]

lemma Td_props {d : ℕ} {V : Multiset ℕ} (hV : V ∈ Td d) :
    ConstBlocks (G V.lcm V) ∧ CommonSum (G V.lcm V) ∧ (∀ x ∈ H V, 0 < x) ∧ (H V).sum = d := by
  obtain ⟨_, hp, hd⟩ := hV
  obtain ⟨h1, h2, h3, h4, _⟩ := G_prop (lcm_pos hp) (lcm_props hp)
  refine ⟨h1, h2, h3, ?_⟩
  rw [H_eq, h4, ← hd, mul_comm]

def mkH {d : ℕ} (V : Multiset ℕ) (hV : V ∈ Td d) : Nat.Partition d :=
  ⟨H V, fun hx => (Td_props hV).2.2.1 _ hx, (Td_props hV).2.2.2⟩

lemma a_eq {d : ℕ} (hd : 1 ≤ d) : a d = (Td d).ncard := by
  classical
  unfold a
  rw [← ncard_coe_finset]
  symm
  apply ncard_congr (fun V hV => mkH V hV)
  · intro V hV
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨G V.lcm V, rfl, (Td_props hV).1, (Td_props hV).2.1⟩
  · intro V W hV hW h
    exact H_inj hV.2.1 hW.2.1 (congrArg Nat.Partition.parts h)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨P, hPs, hc, hcs⟩ := hp
    have hP0 : P ≠ 0 := by
      rintro rfl
      have := p.parts_sum
      rw [← hPs] at this
      simp at this
      omega
    obtain ⟨b0, hb0⟩ := exists_mem_of_ne_zero hP0
    have hs : ∀ b ∈ P, b.sum = b0.sum := fun b hb => hcs b hb b0 hb0
    have hpos : ∀ x ∈ P.sum, 0 < x := by rw [hPs]; exact fun x hx => p.parts_pos hx
    have hdsum : d = card P * b0.sum := by rw [← p.parts_sum, ← hPs, sum_sum_eq hs]
    obtain ⟨hV0, hG⟩ := P_eq hc hpos hs
    have hL0 : (P.map val).lcm ∣ b0.sum := lcm_dvd.2 fun v hv => (hV0 v hv).2
    obtain ⟨t, ht⟩ := hL0
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      rw [ht, mul_zero] at hdsum
      omega
    have hmem : ∀ x, x ∈ t • P.map val ↔ x ∈ P.map val := fun x => mem_nsmul_of_ne_zero ht0
    have hLV : (t • P.map val).lcm = (P.map val).lcm := lcm_congr hmem
    have hV0ne : P.map val ≠ 0 := by simpa using hP0
    refine ⟨t • P.map val, ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv⟩ := exists_mem_of_ne_zero hV0ne
      intro h
      have := (hmem v).2 hv
      rw [h] at this
      simp at this
    · exact fun v hv => (hV0 v ((hmem v).1 hv)).1
    · rw [hLV, Multiset.card_nsmul, hdsum, ht, Multiset.card_map]; ring
    · apply Nat.Partition.ext
      show H (t • P.map val) = p.parts
      rw [← hPs]
      conv_rhs => rw [← hG, G_sum]
      ext x
      unfold H
      rw [count_bind_rep (fun v => (t • P.map val).lcm / v), count_bind_rep (fun v => b0.sum / v),
        hLV, count_nsmul]
      by_cases hx : x ∈ P.map val
      · obtain ⟨c, hc⟩ := dvd_lcm hx
        have hxpos := (hV0 x hx).1
        rw [ht, hc, Nat.mul_div_cancel_left _ hxpos, Nat.mul_assoc x c t, Nat.mul_div_cancel_left _ hxpos]
        ring
      · rw [count_eq_zero.2 hx]; simp

end OMA.P_oeis_a383093

namespace OMA.P_oeis_a383093
open OMA.S_oeis_a383093

lemma T_props {n : ℕ} (hn : 1 ≤ n) {V : Multiset ℕ} (hV : V ∈ T n) :
    0 < n / card V ∧ (∀ v ∈ V, 0 < v ∧ v ∣ n / card V) ∧
    card V * (n / card V) = n := by
  obtain ⟨hV0, hp, hd⟩ := hV
  have hk : 0 < card V := card_pos.2 hV0
  have hkn : card V ∣ n := dvd_of_mul_left_dvd hd
  obtain ⟨c, hc⟩ := hd
  have hs : n / card V = V.lcm * c := by
    rw [hc, mul_comm V.lcm, Nat.mul_assoc, Nat.mul_div_cancel_left _ hk]
  refine ⟨Nat.div_pos (Nat.le_of_dvd hn hkn) hk, ?_, Nat.mul_div_cancel' hkn⟩
  intro v hv
  refine ⟨hp v hv, ?_⟩
  rw [hs]
  exact (dvd_lcm hv).mul_right c

def mkG {n : ℕ} (hn : 1 ≤ n) (V : Multiset ℕ) (hV : V ∈ T n) : Nat.Partition n :=
  ⟨(G (n / card V) V).sum,
    fun hx => (G_prop (T_props hn hV).1 (T_props hn hV).2.1).2.2.1 _ hx,
    by rw [(G_prop (T_props hn hV).1 (T_props hn hV).2.1).2.2.2.1, (T_props hn hV).2.2]⟩

lemma A_eq {n : ℕ} (hn : 1 ≤ n) : A323774 n = (T n).ncard := by
  unfold A323774
  symm
  apply ncard_congr (fun V hV => (mkG hn V hV, G (n / card V) V))
  · intro V hV
    have h := G_prop (T_props hn hV).1 (T_props hn hV).2.1
    exact ⟨rfl, h.1, h.2.1⟩
  · intro V W hV hW h
    have h2 := congrArg (fun x => x.2.map val) h
    simp only at h2
    rwa [(G_prop (T_props hn hV).1 (T_props hn hV).2.1).2.2.2.2,
      (G_prop (T_props hn hW).1 (T_props hn hW).2.1).2.2.2.2] at h2
  · rintro ⟨p, P⟩ ⟨hPs, hc, hcs⟩
    simp only at hPs hc hcs
    have hP0 : P ≠ 0 := by
      rintro rfl
      have := p.parts_sum
      rw [← hPs] at this
      simp at this
      omega
    obtain ⟨b0, hb0⟩ := exists_mem_of_ne_zero hP0
    have hs : ∀ b ∈ P, b.sum = b0.sum := fun b hb => hcs b hb b0 hb0
    have hpos : ∀ x ∈ P.sum, 0 < x := by rw [hPs]; exact fun x hx => p.parts_pos hx
    have hnsum : n = card P * b0.sum := by rw [← p.parts_sum, ← hPs, sum_sum_eq hs]
    have hk : 0 < card P := card_pos.2 hP0
    obtain ⟨hV0, hG⟩ := P_eq hc hpos hs
    have hL0 : (P.map val).lcm ∣ b0.sum := lcm_dvd.2 fun v hv => (hV0 v hv).2
    have hns : n / card (P.map val) = b0.sum := by
      rw [Multiset.card_map, hnsum, Nat.mul_div_cancel_left _ hk]
    have hG' : G (n / card (P.map val)) (P.map val) = P := by rw [hns]; exact hG
    refine ⟨P.map val, ⟨by simpa using hP0, fun v hv => (hV0 v hv).1, ?_⟩, ?_⟩
    · rw [hnsum, Multiset.card_map, mul_comm (Multiset.card P)]
      exact mul_dvd_mul_right hL0 _
    · apply Prod.ext
      · apply Nat.Partition.ext
        exact (congrArg sum hG').trans hPs
      · exact hG'

lemma T_finite (n : ℕ) (hn : 1 ≤ n) : (T n).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (n • (Finset.range (n + 1)).val).powerset.toFinset)
  intro V hV
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro x
  obtain ⟨_, _, hd⟩ := hV
  by_cases hx : x ∈ V
  · have hxn : x ∣ n := (dvd_lcm hx).trans (dvd_of_mul_right_dvd hd)
    have hxle := le_of_dvd hn hxn
    rw [count_nsmul,
      Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_range.2 (by omega)), mul_one]
    exact (Multiset.count_le_card _ _).trans (Nat.le_of_dvd hn (dvd_of_mul_left_dvd hd))
  · rw [count_eq_zero.2 hx]
    exact zero_le _

end OMA.P_oeis_a383093

theorem OMA.solution : type_of% @OMA.S_oeis_a383093.main := by
  intro n hn
  classical
  rw [OMA.P_oeis_a383093.A_eq hn]
  have hfin := OMA.P_oeis_a383093.T_finite n hn
  rw [ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := fun V => V.lcm * Multiset.card V) (t := n.divisors)]
  · apply sum_congr rfl
    intro d hd
    have hdn := dvd_of_mem_divisors hd
    rw [OMA.P_oeis_a383093.a_eq (pos_of_mem_divisors hd), ← ncard_coe_finset]
    congr 1
    ext V
    simp only [coe_filter, Set.Finite.mem_toFinset, mem_ofPred_eq,
      OMA.P_oeis_a383093.T, OMA.P_oeis_a383093.Td]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h3 ▸ hdn⟩, h3⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  · intro V hV
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hV
    exact mem_divisors.2 ⟨hV.2.2, by omega⟩
