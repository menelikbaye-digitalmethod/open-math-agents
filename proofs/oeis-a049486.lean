import OMAStatements.S_oeis_a049486
import Mathlib
open OMA.S_oeis_a049486

/-- edge-degree of `v` in a trail -/
def deg {n : ℕ} (vs : List (Point n)) (v : Point n) : ℕ := (edgeList vs).countP (v ∈ ·)

theorem adj_ne {n : ℕ} {p q : Point n} (h : Adjacent p q) : p ≠ q := by
  rintro rfl; rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> omega

theorem par {n : ℕ} (v : Point n) : ∀ (p : Point n) (rest : List (Point n)), Edgewise (p :: rest) →
    Even (deg (p :: rest) v + (if v = p then 1 else 0) + (if v = (p :: rest).getLast (by simp) then 1 else 0))
  | p, [], _ => by by_cases h : v = p <;> simp [deg, edgeList, h]
  | p, q :: rest, h => by
    have ih := par v q rest h.2
    have hpq := adj_ne h.1
    have e : deg (p :: q :: rest) v = (if v = p ∨ v = q then 1 else 0) + deg (q :: rest) v := by
      simp only [deg, edgeList, List.countP_cons, Sym2.mem_iff, decide_eq_true_eq]; ring
    rw [e, List.getLast_cons_cons]
    generalize deg (q :: rest) v = D at ih ⊢
    generalize (if v = (q :: rest).getLast (by simp) then 1 else 0) = c at ih ⊢
    rw [Nat.even_iff] at ih ⊢
    by_cases h1 : v = p
    · subst h1; simp [hpq] at ih ⊢; omega
    · by_cases h2 : v = q <;> simp [h1, h2, hpq.symm] at ih ⊢ <;> omega

theorem mem_edge {n : ℕ} : ∀ (vs : List (Point n)), Edgewise vs → ∀ e ∈ edgeList vs,
    ∃ p q, Adjacent p q ∧ e = s(p, q)
  | [], _, e, h => by simp [edgeList] at h
  | [_], _, e, h => by simp [edgeList] at h
  | p :: q :: rest, hw, e, h => by
    simp only [edgeList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨p, q, hw.1, rfl⟩
    · exact mem_edge _ hw.2 e h

/-- a non-endpoint vertex with exactly three grid neighbours misses one of its edges -/
theorem miss {n : ℕ} (p : Point n) (rest : List (Point n)) (ht : IsTrail (p :: rest)) (v a b c : Point n)
    (hv1 : v ≠ p) (hv2 : v ≠ (p :: rest).getLast (by simp)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : ∀ w, Adjacent v w ∨ Adjacent w v → w = a ∨ w = b ∨ w = c) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) :
    ∃ w ∈ [a, b, c], s(v, w) ∉ edgeList (p :: rest) := by
  by_contra! hall
  have hE := par v p rest ht.1
  simp only [hv1, hv2, if_false, add_zero] at hE
  have h3 : (edgeList (p :: rest)).filter (v ∈ ·) ⊆ [s(v, a), s(v, b), s(v, c)] := by
    intro e he
    rw [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨x, y, hxy, rfl⟩ := mem_edge _ ht.1 e he.1
    rcases Sym2.mem_iff.1 he.2 with rfl | rfl
    · rcases hN y (Or.inl hxy) with rfl | rfl | rfl <;> simp
    · rcases hN x (Or.inr hxy) with rfl | rfl | rfl <;> simp [Sym2.eq_swap]
  have hnd : [s(v, a), s(v, b), s(v, c)].Nodup := by
    simp [Sym2.eq_iff, hab, hac, hbc, hva, hvb, hvc, Ne.symm hva, Ne.symm hvb, Ne.symm hvc]
  have hsub : [s(v, a), s(v, b), s(v, c)] ⊆ (edgeList (p :: rest)).filter (v ∈ ·) := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [List.mem_filter]
    rcases he with rfl | rfl | rfl <;> exact ⟨hall _ (by simp), by simp⟩
  have l1 := List.Nodup.length_le_of_subset hnd hsub
  have l2 := List.Nodup.length_le_of_subset (ht.2.filter _) h3
  rw [deg, List.countP_eq_length_filter] at hE
  simp at l1 l2
  rw [Nat.even_iff] at hE
  omega

/-- the four sides (without corners) -/
def Side {n : ℕ} (s : Fin 4) (v : Point n) : Prop :=
  match s with
  | 0 => v.1.val = 0 ∧ 1 ≤ v.2.val ∧ v.2.val + 2 ≤ n
  | 1 => v.1.val + 1 = n ∧ 1 ≤ v.2.val ∧ v.2.val + 2 ≤ n
  | 2 => v.2.val = 0 ∧ 1 ≤ v.1.val ∧ v.1.val + 2 ≤ n
  | 3 => v.2.val + 1 = n ∧ 1 ≤ v.1.val ∧ v.1.val + 2 ≤ n

open scoped Classical

theorem side_uniq {n : ℕ} (hn : 2 < n) {s t : Fin 4} {v : Point n} (h1 : Side s v) (h2 : Side t v) : s = t := by
  fin_cases s <;> fin_cases t <;> simp only [Side] at h1 h2 <;> first | rfl | omega

theorem side_adj {n : ℕ} (hn : 2 < n) {s t : Fin 4} {v w : Point n} (h : Adjacent v w ∨ Adjacent w v)
    (h1 : Side s v) (h2 : Side t w) : s = t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := v
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := w
  simp only [Adjacent, Prod.mk.injEq, Fin.mk.injEq] at h
  fin_cases s <;> fin_cases t <;> simp only [Side] at h1 h2 <;> first | rfl | omega

/-- a side vertex that is not an endpoint misses an edge -/
theorem side_miss {n : ℕ} (hn : 2 < n) (p : Point n) (rest : List (Point n)) (ht : IsTrail (p :: rest))
    (s : Fin 4) (v : Point n) (hs : Side s v) (h1 : v ≠ p) (h2 : v ≠ (p :: rest).getLast (by simp)) :
    ∃ w, (Adjacent v w ∨ Adjacent w v) ∧ s(v, w) ∉ edgeList (p :: rest) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := v
  fin_cases s <;> simp only [Side] at hs
  · obtain ⟨w, hw, h⟩ := miss p rest ht _ (⟨x, hx⟩, ⟨y - 1, by omega⟩) (⟨x, hx⟩, ⟨y + 1, by omega⟩)
      (⟨x + 1, by omega⟩, ⟨y, hy⟩) h1 h2 (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      (by rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h; simp only [Adjacent, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; omega)
      (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    refine ⟨w, ?_, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [Adjacent] <;> omega
  · obtain ⟨w, hw, h⟩ := miss p rest ht _ (⟨x, hx⟩, ⟨y - 1, by omega⟩) (⟨x, hx⟩, ⟨y + 1, by omega⟩)
      (⟨x - 1, by omega⟩, ⟨y, hy⟩) h1 h2 (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      (by rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h; simp only [Adjacent, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; omega)
      (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    refine ⟨w, ?_, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [Adjacent] <;> omega
  · obtain ⟨w, hw, h⟩ := miss p rest ht _ (⟨x - 1, by omega⟩, ⟨y, hy⟩) (⟨x + 1, by omega⟩, ⟨y, hy⟩)
      (⟨x, hx⟩, ⟨y + 1, by omega⟩) h1 h2 (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      (by rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h; simp only [Adjacent, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; omega)
      (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    refine ⟨w, ?_, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [Adjacent] <;> omega
  · obtain ⟨w, hw, h⟩ := miss p rest ht _ (⟨x - 1, by omega⟩, ⟨y, hy⟩) (⟨x + 1, by omega⟩, ⟨y, hy⟩)
      (⟨x, hx⟩, ⟨y - 1, by omega⟩) h1 h2 (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
      (by rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h; simp only [Adjacent, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; omega)
      (by simp <;> omega) (by simp <;> omega) (by simp <;> omega)
    refine ⟨w, ?_, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [Adjacent] <;> omega

theorem len_edges {n : ℕ} : ∀ (p : Point n) (rest : List (Point n)), (edgeList (p :: rest)).length = rest.length
  | _, [] => rfl
  | _, q :: rest => by simp [edgeList, len_edges q rest]

theorem fiber2 {α : Type*} [DecidableEq α] (S : Finset α) (e : Sym2 α) : (S.filter (· ∈ e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    calc (S.filter (· ∈ s(x, y))).card ≤ ({x, y} : Finset α).card :=
          Finset.card_le_card fun z hz => by simp at hz ⊢; tauto
      _ ≤ 2 := Finset.card_le_two

theorem cnt1 (n : ℕ) : (Finset.univ.filter (fun j : Fin n => j.val + 1 < n)).card ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc _ ≤ (Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n)).card :=
        Finset.card_le_card fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; rw [h] at hj; simp at hj; omega
    _ = n - 1 := by simp

theorem cnt_ne {n : ℕ} : (Finset.univ.filter (fun x : Point n => x.2.val + 1 < n)).card ≤ n * n - n := by
  have e : Finset.univ.filter (fun x : Point n => x.2.val + 1 < n) =
      (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ.filter (fun j : Fin n => j.val + 1 < n) := by ext; simp
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul_left _ (cnt1 n)

theorem cnt_ne' {n : ℕ} : (Finset.univ.filter (fun x : Point n => x.1.val + 1 < n)).card ≤ n * n - n := by
  have e : Finset.univ.filter (fun x : Point n => x.1.val + 1 < n) =
      Finset.univ.filter (fun j : Fin n => j.val + 1 < n) ×ˢ (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one, mul_comm]
  exact Nat.mul_le_mul_left _ (cnt1 n)

theorem gridA {n : ℕ} : ∃ A : Finset (Sym2 (Point n)), A.card ≤ 2 * (n * n - n) ∧
    ∀ p q : Point n, Adjacent p q → s(p, q) ∈ A := by
  let H := (Finset.univ.filter (fun x : Point n => x.2.val + 1 < n)).image
    (fun x => if h : x.2.val + 1 < n then s(x, (x.1, ⟨x.2.val + 1, h⟩)) else s(x, x))
  let V := (Finset.univ.filter (fun x : Point n => x.1.val + 1 < n)).image
    (fun x => if h : x.1.val + 1 < n then s(x, (⟨x.1.val + 1, h⟩, x.2)) else s(x, x))
  refine ⟨H ∪ V, (Finset.card_union_le _ _).trans ?_, ?_⟩
  · have h1 : H.card ≤ n * n - n := Finset.card_image_le.trans cnt_ne
    have h2 : V.card ≤ n * n - n := Finset.card_image_le.trans cnt_ne'
    omega
  · intro p q h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, H, V]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
    simp only [Adjacent, Fin.mk.injEq] at h
    rcases h with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · left; refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), (show b + 1 < n by omega), ?_⟩; subst h; simp [hd]
    · left; refine ⟨(⟨a, ha⟩, ⟨d, hd⟩), (show d + 1 < n by omega), ?_⟩; subst h; simp [hb, Sym2.eq_swap]
    · right; refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), (show a + 1 < n by omega), ?_⟩; subst h; simp [hc]
    · right; refine ⟨(⟨c, hc⟩, ⟨b, hb⟩), (show c + 1 < n by omega), ?_⟩; subst h; simp [ha, Sym2.eq_swap]

theorem cardC {n : ℕ} (hn : 2 < n) (s : Fin 4) : n - 2 ≤ (Finset.univ.filter (Side (n := n) s)).card := by
  have key : ∀ f : ℕ → Point n, (∀ j, 1 ≤ j → j + 2 ≤ n → Side s (f j)) →
      (∀ j j', 1 ≤ j → j + 2 ≤ n → 1 ≤ j' → j' + 2 ≤ n → f j = f j' → j = j') →
      n - 2 ≤ (Finset.univ.filter (Side (n := n) s)).card := fun f h1 h2 => by
    have := Finset.card_le_card_of_injOn (s := Finset.Icc 1 (n - 2)) (t := Finset.univ.filter (Side s)) f
      (fun j hj => by simp only [Finset.coe_Icc, Set.mem_Icc] at hj; simp [h1 j hj.1 (by omega)])
      (fun j hj j' hj' e => by
        simp only [Finset.coe_Icc, Set.mem_Icc] at hj hj'; exact h2 j j' hj.1 (by omega) hj'.1 (by omega) e)
    simpa using this
  have m : ∀ j, j % n < n := fun j => Nat.mod_lt _ (by omega)
  fin_cases s
  · exact key (fun j => (⟨0, by omega⟩, ⟨j % n, m j⟩)) (fun j h1 h2 => by
      simp [Side, Nat.mod_eq_of_lt (show j < n by omega)] <;> omega)
      (fun j j' _ _ _ _ e => by simp [Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (show j < n by omega),
        Nat.mod_eq_of_lt (show j' < n by omega)] at e; exact e)
  · exact key (fun j => (⟨n - 1, by omega⟩, ⟨j % n, m j⟩)) (fun j h1 h2 => by
      simp [Side, Nat.mod_eq_of_lt (show j < n by omega)] <;> omega)
      (fun j j' _ _ _ _ e => by simp [Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (show j < n by omega),
        Nat.mod_eq_of_lt (show j' < n by omega)] at e; exact e)
  · exact key (fun j => (⟨j % n, m j⟩, ⟨0, by omega⟩)) (fun j h1 h2 => by
      simp [Side, Nat.mod_eq_of_lt (show j < n by omega)] <;> omega)
      (fun j j' _ _ _ _ e => by simp [Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (show j < n by omega),
        Nat.mod_eq_of_lt (show j' < n by omega)] at e; exact e)
  · exact key (fun j => (⟨j % n, m j⟩, ⟨n - 1, by omega⟩)) (fun j h1 h2 => by
      simp [Side, Nat.mod_eq_of_lt (show j < n by omega)] <;> omega)
      (fun j j' _ _ _ _ e => by simp [Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (show j < n by omega),
        Nat.mod_eq_of_lt (show j' < n by omega)] at e; exact e)

theorem one_side {n : ℕ} (hn : 2 < n) (x : Point n) :
    (if Side 0 x then 1 else 0) + (if Side 1 x then 1 else 0) + (if Side 2 x then 1 else 0) +
      (if Side 3 x then 1 else 0) ≤ 1 := by
  have u := fun (s t : Fin 4) (h : s ≠ t) (a : Side s x) (b : Side t x) => h (side_uniq hn a b)
  by_cases h0 : Side 0 x <;> by_cases h1 : Side 1 x <;> by_cases h2 : Side 2 x <;> by_cases h3 : Side 3 x <;>
    simp only [h0, h1, h2, h3, if_true, if_false] <;> first | omega | (exfalso; first
    | exact u 0 1 (by decide) h0 h1 | exact u 0 2 (by decide) h0 h2 | exact u 0 3 (by decide) h0 h3
    | exact u 1 2 (by decide) h1 h2 | exact u 1 3 (by decide) h1 h3 | exact u 2 3 (by decide) h2 h3)

theorem cardB {n : ℕ} (hn : 2 < n) (s : Fin 4) (p l : Point n) :
    n - 2 - (if Side s p then 1 else 0) - (if Side s l then 1 else 0) ≤
      (Finset.univ.filter (fun v => Side s v ∧ v ≠ p ∧ v ≠ l)).card := by
  have h1 := cardC hn s
  have h2 := Finset.le_card_sdiff (({p, l} : Finset (Point n)).filter (Side s)) (Finset.univ.filter (Side s))
  have h3 : (({p, l} : Finset (Point n)).filter (Side s)).card ≤
      (if Side s p then 1 else 0) + (if Side s l then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp <;> exact Finset.card_le_two
  have h4 : Finset.univ.filter (Side s) \ ({p, l} : Finset (Point n)).filter (Side s) =
      Finset.univ.filter (fun v => Side s v ∧ v ≠ p ∧ v ≠ l) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  rw [h4] at h2
  omega

set_option maxHeartbeats 1000000 in
theorem upper {n : ℕ} (hn : 2 < n) : ∀ vs : List (Point n), IsTrail vs → vs.length - 1 ≤ answer n
  | [], _ => by simp
  | p :: rest, ht => by
    simp only [List.length_cons, Nat.add_sub_cancel, ← len_edges p rest]
    set L := edgeList (p :: rest)
    set l := (p :: rest).getLast (by simp)
    obtain ⟨A, hA, hAdj⟩ := gridA (n := n)
    have hE : ∀ v, (∃ s, Side s v) → v ≠ p → v ≠ l → ∃ w, (Adjacent v w ∨ Adjacent w v) ∧ s(v, w) ∉ L :=
      fun v ⟨s, hs⟩ h1 h2 => side_miss hn p rest ht s v hs h1 h2
    choose! w hw using hE
    let B : Fin 4 → Finset (Point n) := fun s => Finset.univ.filter (fun v => Side s v ∧ v ≠ p ∧ v ≠ l)
    let R : Fin 4 → Finset (Sym2 (Point n)) := fun s => (B s).image (fun v => s(v, w v))
    have hB : ∀ s, (B s).card ≤ 2 * (R s).card := fun s => by
      refine Finset.card_le_mul_card_image _ 2 fun e _ => (Finset.card_le_card ?_).trans (fiber2 (B s) e)
      intro v hv; simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2 ▸ Sym2.mem_mk_left _ _⟩
    have hRA : ∀ s, ∀ e ∈ R s, e ∈ A ∧ e ∉ L := fun s e he => by
      simp only [R, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨v, ⟨hs, h1, h2⟩, rfl⟩ := he
      obtain ⟨ha, hl⟩ := hw v ⟨s, hs⟩ h1 h2
      refine ⟨?_, hl⟩
      rcases ha with ha | ha
      · exact hAdj _ _ ha
      · rw [Sym2.eq_swap]; exact hAdj _ _ ha
    have hdisj : ∀ s t, s ≠ t → Disjoint (R s) (R t) := fun s t hst => by
      rw [Finset.disjoint_left]
      intro e he he'
      simp only [R, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      obtain ⟨v, ⟨hs, h1, h2⟩, rfl⟩ := he
      obtain ⟨v', ⟨ht', h1', h2'⟩, he'⟩ := he'
      have hv' : v' ∈ s(v, w v) := he' ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hv' with rfl | rfl
      · exact hst (side_uniq hn hs ht')
      · exact hst (side_adj hn (hw v ⟨s, hs⟩ h1 h2).1 hs ht')
    have hsum : L.length + ((R 0 ∪ R 1) ∪ (R 2 ∪ R 3)).card ≤ A.card := by
      rw [← List.toFinset_card_of_nodup ht.2, ← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_union, List.mem_toFinset] at he
        rcases he with he | ((he | he) | (he | he))
        · obtain ⟨x, y, hxy, rfl⟩ := mem_edge _ ht.1 _ he; exact hAdj _ _ hxy
        all_goals exact (hRA _ _ he).1
      · rw [Finset.disjoint_left]
        intro e he he'
        simp only [Finset.mem_union, List.mem_toFinset] at he he'
        rcases he' with (he' | he') | (he' | he') <;> exact (hRA _ _ he').2 he
    have hU : ((R 0 ∪ R 1) ∪ (R 2 ∪ R 3)).card = (R 0).card + (R 1).card + (R 2).card + (R 3).card := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hdisj 0 1 (by decide)),
        Finset.card_union_of_disjoint (hdisj 2 3 (by decide))]
      · ring
      · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact hdisj _ _ (by decide)
    have c0 := cardB hn 0 p l
    have c1 := cardB hn 1 p l
    have c2 := cardB hn 2 p l
    have c3 := cardB hn 3 p l
    have b0 := hB 0
    have b1 := hB 1
    have b2 := hB 2
    have b3 := hB 3
    simp only [B] at b0 b1 b2 b3
    have o1 := one_side hn p
    have o2 := one_side hn l
    rw [hU] at hsum
    unfold answer
    have sq : n ^ 2 = n * n := sq n
    have hn2 : n ≤ n * n := Nat.le_mul_self n
    split_ifs with he
    · obtain ⟨k, rfl⟩ := he; split_ifs at * <;> omega
    · rw [Nat.not_even_iff_odd] at he; obtain ⟨k, rfl⟩ := he; split_ifs at * <;> omega

abbrev Q := ℕ × ℕ

def A2 (p q : Q) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def E2 : List Q → List (Sym2 Q)
  | [] => []
  | [_] => []
  | p :: q :: r => s(p, q) :: E2 (q :: r)

/-- join two walks sharing an endpoint -/
def J (l1 l2 : List Q) : List Q := l1 ++ l2.tail

/-- upper path of the zigzag on square rows r, r+1, columns < k -/
def Tp (r : ℕ) : ℕ → List Q
  | 0 => [(r + 1, 0)]
  | k + 1 => Tp r k ++ (if (r + k) % 2 = 0 then [(r, k), (r, k + 1), (r + 1, k + 1)] else [(r + 1, k + 1)])

/-- lower path, from (r+1,k) back to (r+1,0) -/
def Bp (r : ℕ) : ℕ → List Q
  | 0 => [(r + 1, 0)]
  | k + 1 => (if (r + 1 + k) % 2 = 0 then [(r + 1, k + 1), (r + 2, k + 1), (r + 2, k)] else [(r + 1, k + 1)])
      ++ Bp r k

theorem E2_append (l1 l2 : List Q) (a : Q) : E2 (l1 ++ a :: l2) = E2 (l1 ++ [a]) ++ E2 (a :: l2) := by
  induction l1 with
  | nil => simp [E2]
  | cons x l ih =>
    rcases l with _ | ⟨y, l⟩
    · simp [E2]
    · simp only [List.cons_append, E2] at ih ⊢; rw [ih]

theorem E2_J (l1 l2 : List Q) (a : Q) (h1 : l1.getLast? = some a) (h2 : l2.head? = some a) :
    E2 (J l1 l2) = E2 l1 ++ E2 l2 := by
  obtain ⟨l1', rfl⟩ : ∃ l, l1 = l ++ [a] := ⟨l1.dropLast, (List.dropLast_append_getLast? _ h1).symm⟩
  rcases l2 with _ | ⟨b, l2⟩
  · simp at h2
  · simp at h2; subst h2
    rcases l2 with _ | ⟨c, l2⟩
    · simp [J, E2]
    · simp only [J, List.tail_cons, List.append_assoc, List.singleton_append]; rw [E2_append]

theorem chain_J (l1 l2 : List Q) (a : Q) (h1 : l1.getLast? = some a) (h2 : l2.head? = some a)
    (c1 : l1.IsChain A2) (c2 : l2.IsChain A2) : (J l1 l2).IsChain A2 := by
  rcases l2 with _ | ⟨b, l2⟩
  · simp at h2
  · simp at h2; subst h2
    unfold J
    rw [List.tail_cons]
    rcases l2 with _ | ⟨c, l2⟩
    · simpa using c1
    · rw [List.isChain_cons_cons] at c2
      refine List.IsChain.append c1 c2.2 ?_
      intro x hx y hy
      rw [h1] at hx; simp at hx hy; subst hx hy; exact c2.1

theorem Tp_head (r k : ℕ) : (Tp r k).head? = some (r + 1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Tp]; rw [List.head?_append, ih]; rfl

theorem Tp_last (r k : ℕ) : (Tp r k).getLast? = some (r + 1, k) := by
  cases k with
  | zero => rfl
  | succ k => simp only [Tp]; split_ifs <;> simp

theorem Bp_head (r k : ℕ) : (Bp r k).head? = some (r + 1, k) := by
  cases k with
  | zero => rfl
  | succ k => simp only [Bp]; split_ifs <;> simp

theorem Bp_last (r k : ℕ) : (Bp r k).getLast? = some (r + 1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Bp]; rw [List.getLast?_append, ih]; rfl

theorem Tp_chain (r k : ℕ) : (Tp r k).IsChain A2 := by
  induction k with
  | zero => exact .singleton _
  | succ k ih =>
    simp only [Tp]
    refine List.IsChain.append ih ?_ ?_
    · split_ifs <;> simp [A2]
    · intro x hx y hy; rw [Tp_last] at hx; simp at hx; subst hx
      split_ifs at hy <;> simp at hy <;> subst hy <;> simp [A2]

theorem Bp_chain (r k : ℕ) : (Bp r k).IsChain A2 := by
  induction k with
  | zero => exact .singleton _
  | succ k ih =>
    simp only [Bp]
    refine List.IsChain.append ?_ ih ?_
    · split_ifs <;> simp [A2]
    · intro x hx y hy; rw [Bp_head] at hy; simp at hy; subst hy
      split_ifs at hx <;> simp at hx <;> subst hx <;> simp [A2]

theorem E2_snoc (l rest : List Q) (a b : Q) (h : l.getLast? = some a) :
    E2 (l ++ b :: rest) = E2 l ++ s(a, b) :: E2 (b :: rest) := by
  rw [E2_append]
  obtain ⟨l', rfl⟩ : ∃ l', l = l' ++ [a] := ⟨l.dropLast, (List.dropLast_append_getLast? _ h).symm⟩
  rw [List.append_assoc, List.singleton_append, E2_append]
  simp [E2]

def key : Sym2 Q → ℕ := Sym2.lift ⟨fun p q => 3 * min p.2 q.2 + (if p.1 = q.1 then 1 else 0),
  fun p q => by simp only [min_comm, eq_comm]⟩

def Tset (r k : ℕ) (e : Sym2 Q) : Prop := ∃ j < k,
  ((r + j) % 2 = 0 ∧ (e = s((r + 1, j), (r, j)) ∨ e = s((r, j), (r, j + 1)) ∨ e = s((r, j + 1), (r + 1, j + 1)))) ∨
  ((r + j) % 2 = 1 ∧ e = s((r + 1, j), (r + 1, j + 1)))

def Bset (r k : ℕ) (e : Sym2 Q) : Prop := ∃ j < k,
  ((r + 1 + j) % 2 = 0 ∧ (e = s((r + 1, j + 1), (r + 2, j + 1)) ∨ e = s((r + 2, j + 1), (r + 2, j)) ∨
    e = s((r + 2, j), (r + 1, j)))) ∨
  ((r + 1 + j) % 2 = 1 ∧ e = s((r + 1, j + 1), (r + 1, j)))

theorem Tp_E (r k : ℕ) : E2 (Tp r (k + 1)) = E2 (Tp r k) ++
    (if (r + k) % 2 = 0 then [s((r + 1, k), (r, k)), s((r, k), (r, k + 1)), s((r, k + 1), (r + 1, k + 1))]
     else [s((r + 1, k), (r + 1, k + 1))]) := by
  simp only [Tp]; split_ifs <;> rw [E2_snoc _ _ _ _ (Tp_last r k)] <;> simp [E2]

theorem Bp_E (r k : ℕ) : E2 (Bp r (k + 1)) =
    (if (r + 1 + k) % 2 = 0 then [s((r + 1, k + 1), (r + 2, k + 1)), s((r + 2, k + 1), (r + 2, k)),
      s((r + 2, k), (r + 1, k))] else [s((r + 1, k + 1), (r + 1, k))]) ++ E2 (Bp r k) := by
  have h := Bp_head r k
  obtain ⟨t, ht⟩ : ∃ t, Bp r k = (r + 1, k) :: t := by
    cases hb : Bp r k with
    | nil => simp [hb] at h
    | cons a t => simp [hb] at h; exact ⟨t, by rw [h]⟩
  simp only [Bp]; rw [ht]; split_ifs
  · rw [E2_snoc [(r + 1, k + 1), (r + 2, k + 1), (r + 2, k)] t (r + 2, k) (r + 1, k) rfl]; simp [E2]
  · rw [E2_snoc [(r + 1, k + 1)] t (r + 1, k + 1) (r + 1, k) rfl]; simp [E2]

theorem Tp_props (r k : ℕ) : (E2 (Tp r k)).Nodup ∧
    ∀ e ∈ E2 (Tp r k), key e < 3 * k + (if (r + k) % 2 = 1 then 1 else 0) ∧ Tset r k e := by
  induction k with
  | zero => simp [Tp, E2]
  | succ k ih =>
    obtain ⟨nd, hk⟩ := ih
    rw [Tp_E]
    have mono : ∀ e, Tset r k e → Tset r (k + 1) e := fun e ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
    by_cases hp : (r + k) % 2 = 0
    · rw [if_pos hp, if_pos (show (r + (k + 1)) % 2 = 1 by omega)]
      refine ⟨List.nodup_append.2 ⟨nd, ?_, ?_⟩, ?_⟩
      · simp [Sym2.eq_iff]
      · intro a ha b hb; have := (hk a ha).1; simp only [hp] at this
        simp at hb; rcases hb with rfl | rfl | rfl <;> rintro rfl <;> simp [key] at this <;> omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact ⟨by have := (hk e he).1; simp only [hp] at this; simp at this; omega, mono e (hk e he).2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          exact ⟨by rcases he with rfl | rfl | rfl <;> simp [key] <;> omega, k, by omega, Or.inl ⟨hp, he⟩⟩
    · rw [if_neg hp, if_neg (show ¬ (r + (k + 1)) % 2 = 1 by omega)]
      refine ⟨List.nodup_append.2 ⟨nd, by simp, ?_⟩, ?_⟩
      · intro a ha b hb; have := (hk a ha).1; simp only [show (r + k) % 2 = 1 by omega] at this
        simp only [List.mem_singleton] at hb; subst hb; rintro rfl; simp [key] at this
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact ⟨by have := (hk e he).1; simp only [show (r + k) % 2 = 1 by omega] at this; simp at this; omega,
            mono e (hk e he).2⟩
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨by simp [key]; omega, k, by omega, Or.inr ⟨by omega, rfl⟩⟩

theorem Bp_props (r k : ℕ) : (E2 (Bp r k)).Nodup ∧
    ∀ e ∈ E2 (Bp r k), key e < 3 * k + (if (r + 1 + k) % 2 = 1 then 1 else 0) ∧ Bset r k e := by
  induction k with
  | zero => simp [Bp, E2]
  | succ k ih =>
    obtain ⟨nd, hk⟩ := ih
    rw [Bp_E]
    have mono : ∀ e, Bset r k e → Bset r (k + 1) e := fun e ⟨j, hj, h⟩ => ⟨j, by omega, h⟩
    by_cases hp : (r + 1 + k) % 2 = 0
    · rw [if_pos hp, if_pos (show (r + 1 + (k + 1)) % 2 = 1 by omega)]
      refine ⟨List.nodup_append.2 ⟨by simp, nd, ?_⟩, ?_⟩
      · intro b hb a ha; have := (hk a ha).1; simp only [hp] at this
        simp at hb; rcases hb with rfl | rfl | rfl <;> rintro rfl <;> simp [key] at this <;> omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          exact ⟨by rcases he with rfl | rfl | rfl <;> simp [key] <;> omega, k, by omega, Or.inl ⟨hp, he⟩⟩
        · exact ⟨by have := (hk e he).1; simp only [hp] at this; simp at this; omega, mono e (hk e he).2⟩
    · rw [if_neg hp, if_neg (show ¬ (r + 1 + (k + 1)) % 2 = 1 by omega)]
      refine ⟨List.nodup_append.2 ⟨by simp, nd, ?_⟩, ?_⟩
      · intro b hb a ha; have := (hk a ha).1; simp only [show (r + 1 + k) % 2 = 1 by omega] at this
        simp only [List.mem_singleton] at hb; subst hb; rintro rfl; simp [key] at this
      · intro e he
        rcases List.mem_append.1 he with he | he
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨by simp [key]; omega, k, by omega, Or.inr ⟨by omega, rfl⟩⟩
        · exact ⟨by have := (hk e he).1; simp only [show (r + 1 + k) % 2 = 1 by omega] at this; simp at this; omega,
            mono e (hk e he).2⟩

/-- `e` is an edge of the black unit square with top-left corner `(a, b)` -/
def BE (e : Sym2 Q) (a b : ℕ) : Prop := (a + b) % 2 = 0 ∧
  (e = s((a, b), (a, b + 1)) ∨ e = s((a + 1, b), (a + 1, b + 1)) ∨ e = s((a, b), (a + 1, b)) ∨
    e = s((a, b + 1), (a + 1, b + 1)))

theorem owner_uniq {e : Sym2 Q} {a b a' b' : ℕ} (h : BE e a b) (h' : BE e a' b') : a = a' ∧ b = b' := by
  obtain ⟨p, h⟩ := h
  obtain ⟨p', h'⟩ := h'
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with h' | h' | h' | h' <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq] at h' <;> omega

theorem Tset_BE {r k : ℕ} {e : Sym2 Q} (h : Tset r k e) : ∃ a b, BE e a b ∧ (a = r ∨ a = r + 1) ∧ b < k := by
  obtain ⟨j, hj, ⟨hp, h | h | h⟩ | ⟨hp, h⟩⟩ := h <;> subst h
  · exact ⟨r, j, ⟨hp, Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩, Or.inl rfl, hj⟩
  · exact ⟨r, j, ⟨hp, Or.inl rfl⟩, Or.inl rfl, hj⟩
  · exact ⟨r, j, ⟨hp, Or.inr (Or.inr (Or.inr rfl))⟩, Or.inl rfl, hj⟩
  · exact ⟨r + 1, j, ⟨by omega, Or.inl rfl⟩, Or.inr rfl, hj⟩

theorem Bset_BE {r k : ℕ} {e : Sym2 Q} (h : Bset r k e) : ∃ a b, BE e a b ∧ (a = r ∨ a = r + 1) ∧ b < k := by
  obtain ⟨j, hj, ⟨hp, h | h | h⟩ | ⟨hp, h⟩⟩ := h <;> subst h
  · exact ⟨r + 1, j, ⟨hp, Or.inr (Or.inr (Or.inr rfl))⟩, Or.inr rfl, hj⟩
  · exact ⟨r + 1, j, ⟨hp, Or.inr (Or.inl Sym2.eq_swap)⟩, Or.inr rfl, hj⟩
  · exact ⟨r + 1, j, ⟨hp, Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩, Or.inr rfl, hj⟩
  · exact ⟨r, j, ⟨by omega, Or.inr (Or.inl Sym2.eq_swap)⟩, Or.inl rfl, hj⟩

theorem TB_disj {r k k' : ℕ} {e : Sym2 Q} (h : Tset r k e) (h' : Bset r k' e) : False := by
  obtain ⟨j, -, ⟨hp, h | h | h⟩ | ⟨hp, h⟩⟩ := h <;>
  obtain ⟨j', -, ⟨hp', h' | h' | h'⟩ | ⟨hp', h'⟩⟩ := h' <;> subst h <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq] at h' <;> omega

theorem A2_symm {p q : Q} (h : A2 p q) : A2 q p := by unfold A2 at *; omega

theorem E2_map_swap : ∀ l : List Q, E2 (l.map Prod.swap) = (E2 l).map (Sym2.map Prod.swap)
  | [] => rfl
  | [_] => rfl
  | p :: q :: r => by simp only [List.map_cons, E2, Sym2.map_pair_eq]; rw [← List.map_cons, E2_map_swap (q :: r)]

theorem chain_swap (l : List Q) (h : l.IsChain A2) : (l.map Prod.swap).IsChain A2 :=
  List.isChain_map_of_isChain _ (fun a b h => by unfold A2 at *; simp; omega) h

theorem BE_swap {e : Sym2 Q} {a b : ℕ} (h : BE e a b) : BE (Sym2.map Prod.swap e) b a := by
  obtain ⟨p, h | h | h | h⟩ := h <;> subst h <;> refine ⟨by omega, ?_⟩ <;> simp [Sym2.eq_iff] <;> omega

theorem rot {c : List Q} {x v : Q} (hc : c.IsChain A2) (h1 : c.head? = some x) (h2 : c.getLast? = some x)
    (hv : v ∈ c) : ∃ c' : List Q, c'.IsChain A2 ∧ c'.head? = some v ∧ c'.getLast? = some v ∧
      (E2 c').Perm (E2 c) ∧ ∀ z, z ∈ c' ↔ z ∈ c := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hv
  rcases l1 with _ | ⟨y, l1⟩
  · simp at h1; subst h1
    exact ⟨_, hc, by simp, by simpa using h2, List.Perm.refl _, fun z => Iff.rfl⟩
  simp at h1; subst h1
  rcases l2.eq_nil_or_concat with rfl | ⟨l2', z, rfl⟩
  · rw [show y :: l1 ++ [v] = (y :: l1) ++ [v] from rfl, List.getLast?_concat] at h2
    simp at h2; subst h2
    exact ⟨_, hc, by simp, by rw [List.getLast?_concat],
      List.Perm.refl _, fun z => Iff.rfl⟩
  simp only [List.concat_eq_append] at h2 hc hv ⊢
  rw [show y :: l1 ++ v :: (l2' ++ [z]) = (y :: l1 ++ v :: l2') ++ [z] by simp, List.getLast?_concat] at h2
  have hz : y = z := by simpa using h2.symm
  subst hz
  -- c = y :: l1 ++ v :: (l2' ++ [y])
  have e1 : y :: l1 ++ v :: (l2' ++ [y]) = J (y :: l1 ++ [v]) (v :: (l2' ++ [y])) := by simp [J]
  have cA : (y :: l1 ++ [v]).IsChain A2 := by
    rw [e1] at hc; unfold J at hc; simp only [List.tail_cons] at hc
    have := (List.isChain_append.1 (show (y :: l1 ++ [v] ++ (l2' ++ [y])).IsChain A2 by simpa using hc)).1
    exact this
  have cB : (v :: (l2' ++ [y])).IsChain A2 := by
    have : (y :: l1 ++ (v :: (l2' ++ [y]))).IsChain A2 := hc
    exact (List.isChain_append.1 this).2.1
  refine ⟨J (v :: (l2' ++ [y])) (y :: l1 ++ [v]), chain_J _ _ y (by rw [← List.cons_append, List.getLast?_concat])
    (by simp) cB cA, by simp [J], ?_, ?_, fun z => ?_⟩
  · simp only [J, List.cons_append, List.tail_cons]
    rw [show v :: (l2' ++ [y] ++ (l1 ++ [v])) = (v :: (l2' ++ y :: l1)) ++ [v] by simp, List.getLast?_concat]
  · rw [E2_J _ _ y (by rw [← List.cons_append, List.getLast?_concat]) (by simp), e1,
      E2_J _ _ v (by rw [List.getLast?_concat]) (by simp)]
    exact List.perm_append_comm
  · simp only [J, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append, List.mem_singleton]; tauto

theorem lenTB (r k : ℕ) : (E2 (Tp r k)).length + (E2 (Bp r k)).length = 4 * k := by
  induction k with
  | zero => simp [Tp, Bp, E2]
  | succ k ih => rw [Tp_E, Bp_E]; simp only [List.length_append]; split_ifs <;> simp <;> omega

theorem Tp_coord (r k : ℕ) : ∀ p ∈ Tp r k, p.1 ≤ r + 1 ∧ p.2 ≤ k := by
  induction k with
  | zero => simp [Tp]
  | succ k ih =>
    intro p hp; simp only [Tp, List.mem_append] at hp
    rcases hp with hp | hp
    · have := ih p hp; omega
    · split_ifs at hp <;> simp at hp <;> rcases hp with rfl | rfl | rfl <;> simp <;> omega

theorem Bp_coord (r k : ℕ) : ∀ p ∈ Bp r k, p.1 ≤ r + 2 ∧ p.2 ≤ k := by
  induction k with
  | zero => simp [Bp]
  | succ k ih =>
    intro p hp; simp only [Bp, List.mem_append] at hp
    rcases hp with hp | hp
    · split_ifs at hp <;> simp at hp <;> rcases hp with rfl | rfl | rfl <;> simp <;> omega
    · have := ih p hp; omega

theorem Bp_mem (r k j : ℕ) (hj : j < k) (hp : (r + 1 + j) % 2 = 0) : (r + 2, j) ∈ Bp r k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Bp, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact Or.inr (ih h)
    · left; rw [if_pos hp]; simp

theorem Bp_mem2 (r k : ℕ) (hp : (r + 1 + k) % 2 = 0) : (r + 2, k + 1) ∈ Bp r (k + 1) := by
  simp only [Bp, List.mem_append]; left; rw [if_pos hp]; simp

theorem J_head {l1 l2 : List Q} {x : Q} (h : l1.head? = some x) : (J l1 l2).head? = some x := by
  cases l1 with
  | nil => simp at h
  | cons a l => simpa [J] using h

theorem J_last {l1 l2 : List Q} {a b : Q} (h1 : l1.getLast? = some a) (h2 : l2.head? = some a)
    (h3 : l2.getLast? = some b) : (J l1 l2).getLast? = some b := by
  rcases l2 with _ | ⟨c, l2⟩
  · simp at h2
  · simp at h2; subst h2
    rcases l2 with _ | ⟨d, l2⟩
    · simp at h3; subst h3; simpa [J] using h1
    · simp only [J, List.tail_cons]
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rw [List.getLast?_cons_cons] at h3; exact h3

theorem J_mem {l1 l2 : List Q} {z : Q} : z ∈ l1 ∨ z ∈ l2.tail → z ∈ J l1 l2 := by
  intro h; simp only [J, List.mem_append]; exact h

def WInv (M : ℕ) (W : List Q) : Prop :=
  W.IsChain A2 ∧ W.head? = some (M, M) ∧ W.getLast? = some (M, M) ∧ (E2 W).Nodup ∧
  (∀ e ∈ E2 W, ∃ a b, BE e a b ∧ a < M ∧ b < M) ∧ (E2 W).length = 4 * ((M * M + 1) / 2) ∧
  (∀ p ∈ W, p.1 ≤ M ∧ p.2 ≤ M) ∧ (M, M - 1) ∈ W ∧ (M % 2 = 0 → (M, 1) ∈ W)

theorem base1 : WInv 1 [(1, 1), (1, 0), (0, 0), (0, 1), (1, 1)] := by
  refine ⟨by simp [A2], rfl, rfl, by decide, ?_, rfl, by simp, by simp, by simp⟩
  intro e he; simp [E2] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact ⟨0, 0, ⟨rfl, by simp [Sym2.eq_swap]⟩, by omega, by omega⟩

theorem base2 : WInv 2 [(2, 2), (2, 1), (1, 1), (1, 0), (0, 0), (0, 1), (1, 1), (1, 2), (2, 2)] := by
  refine ⟨by simp [A2], rfl, rfl, by decide, ?_, rfl, by simp, by simp, by simp⟩
  intro e he; simp [E2] at he
  have a00 : ∀ e : Sym2 Q, (e = s((0, 0), (0, 1)) ∨ e = s((1, 0), (1, 1)) ∨ e = s((0, 0), (1, 0)) ∨
      e = s((0, 1), (1, 1))) → ∃ a b, BE e a b ∧ a < 2 ∧ b < 2 := fun e h => ⟨0, 0, ⟨rfl, h⟩, by omega, by omega⟩
  have a11 : ∀ e : Sym2 Q, (e = s((1, 1), (1, 2)) ∨ e = s((2, 1), (2, 2)) ∨ e = s((1, 1), (2, 1)) ∨
      e = s((1, 2), (2, 2))) → ∃ a b, BE e a b ∧ a < 2 ∧ b < 2 := fun e h => ⟨1, 1, ⟨rfl, h⟩, by omega, by omega⟩
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a11 _ (by simp [Sym2.eq_iff]), a11 _ (by simp [Sym2.eq_iff]), a00 _ (by simp [Sym2.eq_iff]),
    a00 _ (by simp [Sym2.eq_iff]), a00 _ (by simp [Sym2.eq_iff]), a00 _ (by simp [Sym2.eq_iff]),
    a11 _ (by simp [Sym2.eq_iff]), a11 _ (by simp [Sym2.eq_iff])]

theorem TpE2 (m : ℕ) : E2 (Tp m (m + 2)) = E2 (Tp m m) ++ [s((m + 1, m), (m, m)), s((m, m), (m, m + 1)),
    s((m, m + 1), (m + 1, m + 1)), s((m + 1, m + 1), (m + 1, m + 2))] := by
  rw [Tp_E, Tp_E, if_pos (by omega), if_neg (by omega)]; simp

theorem ZV_props (m : ℕ) : let Z := (J (Bp m m) (Tp m m)).map Prod.swap
    Z.IsChain A2 ∧ Z.head? = some (m, m + 1) ∧ Z.getLast? = some (m, m + 1) ∧ (E2 Z).Nodup ∧
    (∀ e ∈ E2 Z, ∃ a b, BE e a b ∧ a < m ∧ (b = m ∨ b = m + 1)) ∧ (E2 Z).length = 4 * m ∧
    ∀ p ∈ Z, p.1 ≤ m ∧ p.2 ≤ m + 2 := by
  intro Z
  have hE : E2 (J (Bp m m) (Tp m m)) = E2 (Bp m m) ++ E2 (Tp m m) := E2_J _ _ _ (Bp_last m m) (Tp_head m m)
  have nd : (E2 (J (Bp m m) (Tp m m))).Nodup := by
    rw [hE]; refine List.nodup_append.2 ⟨(Bp_props m m).1, (Tp_props m m).1, ?_⟩
    intro a ha b hb hab; subst hab; exact TB_disj ((Tp_props m m).2 a hb).2 ((Bp_props m m).2 a ha).2
  refine ⟨chain_swap _ (chain_J _ _ _ (Bp_last m m) (Tp_head m m) (Bp_chain m m) (Tp_chain m m)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Z, List.head?_map, J_head (Bp_head m m)]; rfl
  · simp only [Z, List.getLast?_map, J_last (Bp_last m m) (Tp_head m m) (Tp_last m m)]; rfl
  · simp only [Z, E2_map_swap]; exact nd.map (Sym2.map.injective Prod.swap_injective)
  · intro e he
    simp only [Z, E2_map_swap, List.mem_map, hE, List.mem_append] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, BE e0 a b ∧ (a = m ∨ a = m + 1) ∧ b < m := by
      rcases he0 with h | h
      · exact Bset_BE ((Bp_props m m).2 e0 h).2
      · exact Tset_BE ((Tp_props m m).2 e0 h).2
    exact ⟨b, a, BE_swap hab, hb, ha⟩
  · simp only [Z, E2_map_swap, List.length_map, hE, List.length_append]; have := lenTB m m; omega
  · intro p hp
    simp only [Z, List.mem_map, J, List.mem_append] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases hq with hq | hq
    · have := Bp_coord m m q hq; simp; omega
    · have := Tp_coord m m q (List.mem_of_mem_tail hq); simp; omega

theorem step (m : ℕ) (W : List Q) (hW : WInv m W) : ∃ W', WInv (m + 2) W' := by
  obtain ⟨cW, hW1, hW2, nW, oW, lW, pW, -, -⟩ := hW
  obtain ⟨cZ, hZ1, hZ2, nZ, oZ, lZ, pZ⟩ := ZV_props m
  set Z := (J (Bp m m) (Tp m m)).map Prod.swap
  set C1 := J (Bp m (m + 2)) (Tp m m)
  set C2 := J C1 [(m + 1, m), (m, m)]
  set C3 := J C2 W
  set C4 := J C3 [(m, m), (m, m + 1)]
  set C5 := J C4 Z
  set C := J C5 [(m, m + 1), (m + 1, m + 1), (m + 1, m + 2)]
  have l1 : C1.getLast? = some (m + 1, m) := J_last (Bp_last _ _) (Tp_head _ _) (Tp_last _ _)
  have l2 : C2.getLast? = some (m, m) := J_last l1 rfl rfl
  have l3 : C3.getLast? = some (m, m) := J_last l2 hW1 hW2
  have l4 : C4.getLast? = some (m, m + 1) := J_last l3 rfl rfl
  have l5 : C5.getLast? = some (m, m + 1) := J_last l4 hZ1 hZ2
  have l6 : C.getLast? = some (m + 1, m + 2) := J_last l5 rfl rfl
  have h6 : C.head? = some (m + 1, m + 2) := J_head (J_head (J_head (J_head (J_head (J_head (Bp_head _ _))))))
  have c1 : C1.IsChain A2 := chain_J _ _ _ (Bp_last _ _) (Tp_head _ _) (Bp_chain _ _) (Tp_chain _ _)
  have c2 : C2.IsChain A2 := chain_J _ _ _ l1 rfl c1 (by simp [A2])
  have c3 : C3.IsChain A2 := chain_J _ _ _ l2 hW1 c2 cW
  have c4 : C4.IsChain A2 := chain_J _ _ _ l3 rfl c3 (by simp [A2])
  have c5 : C5.IsChain A2 := chain_J _ _ _ l4 hZ1 c4 cZ
  have c6 : C.IsChain A2 := chain_J _ _ _ l5 rfl c5 (by simp [A2])
  have eC : E2 C = E2 (Bp m (m + 2)) ++ E2 (Tp m m) ++ [s((m + 1, m), (m, m))] ++ E2 W ++
      [s((m, m), (m, m + 1))] ++ E2 Z ++ [s((m, m + 1), (m + 1, m + 1)), s((m + 1, m + 1), (m + 1, m + 2))] := by
    simp only [C, C5, C4, C3, C2, C1]
    rw [E2_J _ _ _ l5 rfl, E2_J _ _ _ l4 hZ1, E2_J _ _ _ l3 rfl, E2_J _ _ _ l2 hW1, E2_J _ _ _ l1 rfl,
      E2_J _ _ _ (Bp_last _ _) (Tp_head _ _)]
    simp [E2]
  have pC : (E2 C).Perm ((E2 (Tp m (m + 2)) ++ E2 (Bp m (m + 2))) ++ (E2 W ++ E2 Z)) := by
    rw [eC, TpE2]
    refine List.perm_iff_count.2 (fun a => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have oG1 : ∀ e ∈ E2 (Tp m (m + 2)) ++ E2 (Bp m (m + 2)), ∃ a b, BE e a b ∧ (a = m ∨ a = m + 1) ∧ b < m + 2 :=
    fun e he => by
      rcases List.mem_append.1 he with h | h
      · exact Tset_BE ((Tp_props _ _).2 e h).2
      · exact Bset_BE ((Bp_props _ _).2 e h).2
  have nC : (E2 C).Nodup := by
    refine pC.nodup_iff.2 (List.nodup_append.2 ⟨List.nodup_append.2 ⟨(Tp_props _ _).1, (Bp_props _ _).1, ?_⟩,
      List.nodup_append.2 ⟨nW, nZ, ?_⟩, ?_⟩)
    · intro a ha b hb hab; subst hab; exact TB_disj ((Tp_props _ _).2 a ha).2 ((Bp_props _ _).2 a hb).2
    · intro a ha b hb hab; subst hab
      obtain ⟨x, y, hxy, -, hy⟩ := oW a ha
      obtain ⟨x', y', hxy', -, hy'⟩ := oZ a hb
      have := owner_uniq hxy hxy'; omega
    · intro a ha b hb hab; subst hab
      obtain ⟨x, y, hxy, hx, -⟩ := oG1 a ha
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨x', y', hxy', hx', -⟩ := oW a hb; have := owner_uniq hxy hxy'; omega
      · obtain ⟨x', y', hxy', hx', -⟩ := oZ a hb; have := owner_uniq hxy hxy'; omega
  have memC : ∀ z ∈ Bp m (m + 2), z ∈ C := fun z hz =>
    J_mem (Or.inl (J_mem (Or.inl (J_mem (Or.inl (J_mem (Or.inl (J_mem (Or.inl (J_mem (Or.inl hz)))))))))))
  obtain ⟨W', cW', h1', h2', pW', mW'⟩ := rot c6 h6 l6 (memC _ (Bp_mem2 m (m + 1) (by omega)))
  refine ⟨W', cW', h1', h2', (pW'.trans pC).nodup_iff.2 ((pC.nodup_iff).1 nC), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 ((pW'.trans pC).mem_iff.1 he) with h | h
    · obtain ⟨a, b, hab, ha, hb⟩ := oG1 e h; exact ⟨a, b, hab, by omega, hb⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨a, b, hab, ha, hb⟩ := oW e h; exact ⟨a, b, hab, by omega, by omega⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := oZ e h; exact ⟨a, b, hab, by omega, by omega⟩
  · rw [(pW'.trans pC).length_eq]
    simp only [List.length_append, lW, lZ]
    have h1 := lenTB m (m + 2)
    have h2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by ring
    rw [h2]; omega
  · intro p hp
    have hp := (mW' p).1 hp
    simp only [C, C5, C4, C3, C2, C1, J, List.mem_append, List.tail_cons, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hp
    rcases hp with ((((((hp | hp) | hp) | hp) | hp) | hp) | hp)
    · have := Bp_coord _ _ p hp; omega
    · have := Tp_coord _ _ p (List.mem_of_mem_tail hp); omega
    · subst hp; simp
    · have := pW p (List.mem_of_mem_tail hp); omega
    · subst hp; simp
    · have := pZ p (List.mem_of_mem_tail hp); omega
    · rcases hp with rfl | rfl <;> simp
  · exact (mW' _).2 (memC _ (Bp_mem m (m + 2) (m + 1) (by omega) (by omega)))
  · intro he; exact (mW' _).2 (memC _ (Bp_mem m (m + 2) 1 (by omega) (by omega)))

theorem exW : ∀ M, 1 ≤ M → ∃ W, WInv M W
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨_, base1⟩
  | 2, _ => ⟨_, base2⟩
  | m + 3, _ => by obtain ⟨W, hW⟩ := exW (m + 1) (by omega); exact step (m + 1) W hW

theorem E2_len : ∀ l : List Q, (E2 l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | p :: q :: r => by simp [E2, E2_len (q :: r)]

theorem E2_mem : ∀ (l : List Q) (e : Sym2 Q), e ∈ E2 l → ∀ v ∈ e, v ∈ l
  | [], e, h, _, _ => by simp [E2] at h
  | [_], e, h, _, _ => by simp [E2] at h
  | p :: q :: r, e, h, v, hv => by
    simp only [E2, List.mem_cons] at h
    rcases h with rfl | h
    · rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (E2_mem _ e h v hv)

/-- the final open trail in ℕ × ℕ coordinates, with `M = n - 1` -/
theorem final (M : ℕ) (hM : 2 ≤ M) : ∃ T : List Q, T.IsChain A2 ∧ (E2 T).Nodup ∧
    (∀ p ∈ T, p.1 ≤ M ∧ p.2 ≤ M) ∧
    (E2 T).length = 4 * ((M * M + 1) / 2) + (if M % 2 = 1 then 1 else 2) := by
  obtain ⟨W, cW, h1, h2, nW, oW, lW, pW, m1, m2⟩ := exW M (by omega)
  rcases Nat.mod_two_eq_zero_or_one M with hp | hp
  · obtain ⟨W', cW', h1', h2', pW', mW'⟩ := rot cW h1 h2 (m2 hp)
    obtain ⟨t, rfl⟩ : ∃ t, W' = (M, 1) :: t := by
      cases W' with
      | nil => simp at h1'
      | cons a t => simp at h1'; exact ⟨t, by rw [h1']⟩
    refine ⟨(M - 1, 0) :: (M, 0) :: (M, 1) :: t, ?_, ?_, ?_, ?_⟩
    · simp only [List.isChain_cons_cons]; exact ⟨by simp [A2]; omega, by simp [A2], cW'⟩
    · simp only [E2]
      have nd := pW'.nodup_iff.2 nW
      have bad : ∀ e ∈ E2 ((M, 1) :: t), e ≠ s((M - 1, 0), (M, 0)) ∧ e ≠ s((M, 0), (M, 1)) := by
        intro e he
        obtain ⟨a, b, ⟨hab, h⟩, ha, hb⟩ := oW e (pW'.mem_iff.1 he)
        constructor <;> rintro rfl <;> rcases h with h | h | h | h <;>
          simp only [Sym2.eq_iff, Prod.mk.injEq] at h <;> omega
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h => (bad _ h).2 rfl, nd⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by simp [Sym2.eq_iff] <;> omega, fun h => (bad _ h).1 rfl⟩
    · intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | rfl | h
      · simp <;> omega
      · simp
      · exact pW p ((mW' p).1 (by simpa using h))
    · simp only [E2, List.length_cons, hp]
      rw [← pW'.length_eq] at lW; rw [lW]; simp
  · obtain ⟨W', cW', h1', h2', pW', mW'⟩ := rot cW h1 h2 m1
    obtain ⟨t, rfl⟩ : ∃ t, W' = (M, M - 1) :: t := by
      cases W' with
      | nil => simp at h1'
      | cons a t => simp at h1'; exact ⟨t, by rw [h1']⟩
    refine ⟨(M, M - 2) :: (M, M - 1) :: t, ?_, ?_, ?_, ?_⟩
    · simp only [List.isChain_cons_cons]; exact ⟨by simp [A2]; omega, cW'⟩
    · simp only [E2]
      refine List.nodup_cons.2 ⟨fun he => ?_, pW'.nodup_iff.2 nW⟩
      obtain ⟨a, b, ⟨hab, h⟩, ha, hb⟩ := oW _ (pW'.mem_iff.1 he)
      rcases h with h | h | h | h <;> simp only [Sym2.eq_iff, Prod.mk.injEq] at h <;> omega
    · intro p hp'
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | h
      · simp <;> omega
      · exact pW p ((mW' p).1 (by simpa using h))
    · simp only [E2, List.length_cons, hp]
      rw [← pW'.length_eq] at lW; rw [lW]; simp

theorem transfer {n : ℕ} (hn : 0 < n) (T : List Q) (cT : T.IsChain A2) (nT : (E2 T).Nodup)
    (pT : ∀ p ∈ T, p.1 < n ∧ p.2 < n) : ∃ vs : List (Point n), IsTrail vs ∧ vs.length = T.length := by
  let f : Q → Point n := fun p => (⟨p.1 % n, Nat.mod_lt _ hn⟩, ⟨p.2 % n, Nat.mod_lt _ hn⟩)
  have finj : ∀ p ∈ T, ∀ q ∈ T, f p = f q → p = q := fun p hp q hq h => by
    have := pT p hp; have := pT q hq
    simp only [f, Prod.mk.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt (by omega : p.1 < n),
      Nat.mod_eq_of_lt (by omega : p.2 < n), Nat.mod_eq_of_lt (by omega : q.1 < n),
      Nat.mod_eq_of_lt (by omega : q.2 < n)] at h
    exact Prod.ext h.1 h.2
  have ew : ∀ l : List Q, l.IsChain A2 → (∀ p ∈ l, p.1 < n ∧ p.2 < n) → Edgewise (l.map f) := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons p l ih =>
      intro hc hp
      cases l with
      | nil => trivial
      | cons q l =>
        rw [List.isChain_cons_cons] at hc
        refine ⟨?_, ih hc.2 fun x hx => hp x (List.mem_cons_of_mem _ hx)⟩
        have h1 := hp p (by simp); have h2 := hp q (by simp)
        have := hc.1
        simp only [f, Adjacent, A2, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.1,
          Nat.mod_eq_of_lt h2.2, Fin.mk.injEq] at this ⊢
        exact this
  have el : ∀ l : List Q, edgeList (l.map f) = (E2 l).map (Sym2.map f) := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      cases l with
      | nil => rfl
      | cons q l => simp only [List.map_cons, edgeList, E2, Sym2.map_pair_eq, List.cons.injEq, true_and]
                    rw [← List.map_cons, ih]
  refine ⟨T.map f, ⟨ew T cT pT, ?_⟩, by simp⟩
  rw [el]
  refine nT.map_on fun e he e' he' h => ?_
  have hv := E2_mem T e he
  have hv' := E2_mem T e' he'
  induction e using Sym2.ind with
  | _ a b =>
  induction e' using Sym2.ind with
  | _ c d =>
    simp only [Sym2.map_pair_eq, Sym2.eq_iff] at h
    have ha := hv a (by simp); have hb := hv b (by simp); have hc := hv' c (by simp); have hd := hv' d (by simp)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [finj _ ha _ hc h1, finj _ hb _ hd h2]
    · rw [finj _ ha _ hd h1, finj _ hb _ hc h2, Sym2.eq_swap]

theorem OMA.solution : type_of% @OMA.S_oeis_a049486.main := by
  intro n hn
  refine ⟨?_, fun m ⟨vs, hvs, hm⟩ => hm ▸ upper hn vs hvs⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  obtain ⟨T, cT, nT, pT, lT⟩ := final M (by omega)
  obtain ⟨vs, hvs, hl⟩ := transfer (n := M + 1) (by omega) T cT nT (fun p hp => by have := pT p hp; exact ⟨by omega, by omega⟩)
  refine ⟨vs, hvs, ?_⟩
  have e1 := E2_len T
  rw [lT] at e1
  rw [hl, ← e1]
  unfold answer
  have h2 : (M + 1) ^ 2 = M * M + 2 * M + 1 := by ring
  rw [h2]
  have h3 := Nat.mul_mod M M 2
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · rw [h] at h3; norm_num at h3
    rw [if_neg (show ¬ Even (M + 1) by rw [Nat.even_add_one, Nat.even_iff]; omega),
      if_neg (show ¬ (M % 2 = 1) by omega)]
    have ht : 0 < M * M := Nat.mul_pos (by omega) (by omega)
    generalize M * M = t at h3 ht ⊢
    omega
  · rw [h] at h3; norm_num at h3
    rw [if_pos (show Even (M + 1) by rw [Nat.even_add_one, Nat.even_iff]; omega), if_pos h]
    have ht : 0 < M * M := Nat.mul_pos (by omega) (by omega)
    generalize M * M = t at h3 ht ⊢
    omega
