import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R2: the extremal biregular branch is the
-- 1-subdivision of a 4-regular graph without 4-cycles plus a matching.
namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2

open SimpleGraph Finset

theorem copy_of_periodic {X : Type} (K : SimpleGraph X) (N : ℕ) (hN : 2 ≤ N) (d : ℕ → X)
    (hper : ∀ n, d (n + N) = d n) (hadj : ∀ n, K.Adj (d n) (d (n + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t2 : Fin N, (t2 - t).val = 1 → K.Adj (d t.val) (d t2.val) := by
    intro t t2 h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht2 := t2.isLt
    by_cases hs : N - t.val + t2.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t2.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t2.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t2.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t2.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t2.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t2 h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t2 t h).symm
    · exact step t t2 h
  · intro t t2 h
    change d t.val = d t2.val at h
    exact Fin.ext (hinj _ _ t.isLt t2.isLt h)

theorem seq_of_copy {X : Type} (K : SimpleGraph X) (N : ℕ) (hN : 2 ≤ N) (h : cycleGraph N ⊑ K) :
    ∃ c : ℕ → X, (∀ n, c (n + N) = c n) ∧ (∀ n, K.Adj (c n) (c (n + 1))) ∧
      (∀ a b, a < N → b < N → c a = c b → a = b) := by
  obtain ⟨f⟩ := h
  have hpos : 0 < N := by omega
  refine ⟨fun n => f.toHom ⟨n % N, Nat.mod_lt _ hpos⟩, ?_, ?_, ?_⟩
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    apply f.toHom.map_adj
    rw [cycleGraph_adj']
    right
    show (N - n % N + (n + 1) % N) % N = 1
    have hr := Nat.mod_lt n hpos
    have h1N : 1 < N := by omega
    have e1 : (n + 1) % N = (n % N + 1) % N := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt h1N]
    rw [e1]
    rcases Nat.lt_or_ge (n % N + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show N - n % N + (n % N + 1) = N + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt h1N]
    · have he : n % N + 1 = N := by omega
      rw [he, Nat.mod_self, Nat.add_zero, show N - n % N = 1 by omega, Nat.mod_eq_of_lt h1N]
  · intro a b ha hb hab
    have := f.injective' hab
    rw [Fin.mk.injEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

theorem copy_four {X : Type} (K : SimpleGraph X) (a x b y : X) (h1 : K.Adj a x) (h2 : K.Adj x b)
    (h3 : K.Adj b y) (h4 : K.Adj y a) (hab : a ≠ b) (hxy : x ≠ y) : cycleGraph 4 ⊑ K := by
  have n1 := K.ne_of_adj h1
  have n2 := K.ne_of_adj h2
  have n3 := K.ne_of_adj h3
  have n4 := K.ne_of_adj h4
  apply copy_of_periodic K 4 (by norm_num)
    (fun n => if n % 4 = 0 then a else if n % 4 = 1 then x else if n % 4 = 2 then b else y)
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    have e : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    all_goals simp [e, h, h1, h2, h3, h4]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

theorem lift_double {X Y : Type} (G : SimpleGraph X) (H : SimpleGraph Y) (emb : Y → X)
    (emb_inj : Function.Injective emb) (mid : Y → Y → X)
    (hmid : ∀ v w, H.Adj v w → G.Adj (emb v) (mid v w) ∧ G.Adj (mid v w) (emb w))
    (hne : ∀ v w z, H.Adj v w → mid v w ≠ emb z)
    (hsame : ∀ v w v2 w2, H.Adj v w → H.Adj v2 w2 → mid v w = mid v2 w2 →
      v2 = v ∨ v2 = w)
    (m : ℕ) (hm : 3 ≤ m) (h : cycleGraph m ⊑ H) : cycleGraph (2 * m) ⊑ G := by
  obtain ⟨c, hper, hadj, hinj⟩ := seq_of_copy H m (by omega) h
  have succ_eq : ∀ i, i < m → c (i + 1) = c (if i + 1 < m then i + 1 else 0) := by
    intro i hi
    by_cases hh : i + 1 < m
    · rw [if_pos hh]
    · rw [if_neg hh, show i + 1 = 0 + m by omega, hper]
  apply copy_of_periodic G (2 * m) (by omega)
    (fun n => if n % 2 = 0 then emb (c (n / 2)) else mid (c (n / 2)) (c (n / 2 + 1)))
  · intro n
    try simp only
    rw [show (n + 2 * m) % 2 = n % 2 by omega, show (n + 2 * m) / 2 = n / 2 + m by omega, hper,
      show n / 2 + m + 1 = (n / 2 + 1) + m by omega, hper]
  · intro n
    try simp only
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
    · rw [if_pos h0, if_neg (show ¬ (n + 1) % 2 = 0 by omega), show (n + 1) / 2 = n / 2 by omega]
      exact (hmid _ _ (hadj _)).1
    · rw [if_neg (show ¬ n % 2 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega),
        show (n + 1) / 2 = n / 2 + 1 by omega]
      exact (hmid _ _ (hadj _)).2
  · intro a b ha hb hab
    try simp only at hab
    have ha2 : a / 2 < m := by omega
    have hb2 : b / 2 < m := by omega
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one b with h1 | h1
    · rw [if_pos h0, if_pos h1] at hab
      have := hinj _ _ ha2 hb2 (emb_inj hab)
      omega
    · rw [if_pos h0, if_neg (show ¬ b % 2 = 0 by omega)] at hab
      exact absurd hab.symm (hne _ _ _ (hadj _))
    · rw [if_neg (show ¬ a % 2 = 0 by omega), if_pos h1] at hab
      exact absurd hab (hne _ _ _ (hadj _))
    · rw [if_neg (show ¬ a % 2 = 0 by omega), if_neg (show ¬ b % 2 = 0 by omega)] at hab
      rcases hsame _ _ _ _ (hadj (a / 2)) (hadj (b / 2)) hab with s1 | s1
      · have := hinj _ _ hb2 ha2 s1
        omega
      · rcases hsame _ _ _ _ (hadj (b / 2)) (hadj (a / 2)) hab.symm with s2 | s2
        · have := hinj _ _ ha2 hb2 s2
          omega
        · rw [succ_eq _ ha2] at s1
          rw [succ_eq _ hb2] at s2
          have hq : b / 2 = (if a / 2 + 1 < m then a / 2 + 1 else 0) :=
            hinj _ _ hb2 (by split_ifs <;> omega) s1
          have hp : a / 2 = (if b / 2 + 1 < m then b / 2 + 1 else 0) :=
            hinj _ _ ha2 (by split_ifs <;> omega) s2
          split_ifs at hq hp <;> omega

/-- Four-regular graphs of girth at least five (no triangle, no 4-cycle). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Four-regular graphs without 4-cycles that contain a triangle. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1.H1 := by
  intro h1a h2a n G inst conn h15 h3n hcount hdeg hind hmatch hapex hc4 hc8 hcut hdet
  have h1 : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Nonempty W → (∀ v, H.degree v = 4) →
      (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H := by
    intro W H _ _ hne hd hsq
    by_cases ht : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a
    · obtain ⟨k, hk, hc⟩ := h1a W H hne hd hsq ht
      exact ⟨k, by omega, hc⟩
    · push_neg at ht
      obtain ⟨a, b, c, e1, e2, e3⟩ := ht
      obtain ⟨k, hk, hc⟩ := h2a W H hne hd hsq ⟨a, b, c, e1, e2, e3⟩
      exact ⟨k, by omega, hc⟩
  have finish : ∀ k, 2 ≤ k → cycleGraph (2 ^ k) ⊑ G →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    intro k hk hc
    have h4 : 4 ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    obtain ⟨v, c, hc1, hc2⟩ := (cycleGraph_isContained_iff (by omega)).mp hc
    exact ⟨k, v, c, hk, hc1, hc2⟩
  have indep : ∀ u v, G.Adj u v → G.degree u ≠ 3 → G.degree v = 3 := by
    intro u v huv hu
    rcases hind huv with h | h
    · exact absurd h hu
    · exact h
  have sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
    intro a x b y e1 e2 e3 e4
    by_contra hcon
    push_neg at hcon
    have hx : x ∈ G.neighborFinset a ∩ G.neighborFinset b := by
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨e1, e2.symm⟩
    have hy : y ∈ G.neighborFinset a ∩ G.neighborFinset b := by
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨e4.symm, e3⟩
    exact hcon.2 (Finset.card_le_one.1 (hc4 a b hcon.1) x hx y hy)
  have n4 : ∀ x, G.degree x = 3 →
      ((G.neighborFinset x).filter (fun z => ¬ G.degree z = 3)).card = 2 := by
    intro x hx
    have key := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun z => G.degree z = 3)
    have hm := hmatch x hx
    rw [G.card_neighborFinset_eq_degree, hx] at key
    omega
  have two : ∀ x, G.degree x = 3 → ∀ a b c, G.degree a ≠ 3 → G.degree b ≠ 3 →
      G.degree c ≠ 3 → G.Adj a x → G.Adj b x → G.Adj c x → a ≠ b → c = a ∨ c = b := by
    intro x hx a b c ha hb hc hax hbx hcx hab
    by_contra hcon
    push_neg at hcon
    have hmem : ∀ w, G.degree w ≠ 3 → G.Adj w x →
        w ∈ (G.neighborFinset x).filter (fun z => ¬ G.degree z = 3) := by
      intro w hw hwx
      rw [Finset.mem_filter, mem_neighborFinset]
      exact ⟨hwx.symm, hw⟩
    have h3 : 2 < ((G.neighborFinset x).filter (fun z => ¬ G.degree z = 3)).card :=
      Finset.two_lt_card.mpr ⟨a, hmem a ha hax, b, hmem b hb hbx, c, hmem c hc hcx, hab,
        fun h => hcon.1 h.symm, fun h => hcon.2 h.symm⟩
    have := n4 x hx
    omega
  have hne : Nonempty (Subtype fun u : Fin n => G.degree u ≠ 3) := by
    by_contra hemp
    have hall : univ.filter (fun x : Fin n => G.degree x = 3) = univ := by
      apply Finset.filter_true_of_mem
      intro x _
      by_contra hx
      exact hemp ⟨⟨x, hx⟩⟩
    rw [hall, Finset.card_univ, Fintype.card_fin] at hcount
    omega
  classical
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Subtype fun u : Fin n => G.degree u ≠ 3), ∀ u v,
      H.Adj u v ↔ (u ≠ v ∧ ∃ x, G.Adj u.1 x ∧ G.Adj x v.1) := by
    refine ⟨⟨fun u v => (u ≠ v ∧ ∃ x, G.Adj u.1 x ∧ G.Adj x v.1),
      ⟨fun u v h => ⟨h.1.symm, h.2.choose, h.2.choose_spec.2.symm, h.2.choose_spec.1.symm⟩⟩,
      ⟨fun u h => h.1 rfl⟩⟩, fun _ _ => Iff.rfl⟩
  have exmid : ∀ v w : Subtype fun u : Fin n => G.degree u ≠ 3, ∃ x : Fin n,
      H.Adj v w → G.Adj v.1 x ∧ G.Adj x w.1 := by
    intro v w
    by_cases h : H.Adj v w
    · obtain ⟨-, x, e1, e2⟩ := (hH v w).mp h
      exact ⟨x, fun _ => ⟨e1, e2⟩⟩
    · exact ⟨v.1, fun hh => absurd hh h⟩
  choose mid hmid using exmid
  have lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2 * m) ⊑ G := by
    intro m hm hcyc
    refine lift_double G H Subtype.val Subtype.val_injective mid hmid ?_ ?_ m hm hcyc
    · intro v w z hvw heq
      have h3 : G.degree (mid v w) = 3 := indep _ _ (hmid v w hvw).1 v.2
      exact z.2 (by rw [← heq]; exact h3)
    · intro v w v2 w2 hvw hvw2 heq
      have hx : G.degree (mid v w) = 3 := indep _ _ (hmid v w hvw).1 v.2
      have hnn : v.1 ≠ w.1 := fun h => ((hH v w).mp hvw).1 (Subtype.ext h)
      have hv2x : G.Adj v2.1 (mid v w) := by rw [heq]; exact (hmid v2 w2 hvw2).1
      exact (two _ hx _ _ _ v.2 w.2 v2.2 (hmid v w hvw).1 (hmid v w hvw).2.symm hv2x
        hnn).imp Subtype.ext Subtype.ext
  have hdegH : ∀ u, H.degree u = 4 := by
    intro u
    have hu4 : G.degree u.1 = 4 := (hdeg u.1).resolve_left u.2
    apply le_antisymm
    · rw [← card_neighborFinset_eq_degree, ← hu4, ← card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn (fun v => mid u v)
      · intro v hv
        simp only [Finset.mem_coe, mem_neighborFinset] at hv ⊢
        exact (hmid u v hv).1
      · intro v hv v2 hv2 heq
        simp only [Finset.mem_coe, mem_neighborFinset] at hv hv2
        have heq2 : mid u v = mid u v2 := heq
        have hx : G.degree (mid u v) = 3 := indep _ _ (hmid u v hv).1 u.2
        have hnn : u.1 ≠ v.1 := fun h => ((hH u v).mp hv).1 (Subtype.ext h)
        have hv2x : G.Adj v2.1 (mid u v) := by rw [heq2]; exact (hmid u v2 hv2).2.symm
        rcases two _ hx _ _ _ u.2 v.2 v2.2 (hmid u v hv).1 (hmid u v hv).2.symm hv2x hnn with
          h | h
        · exact absurd (Subtype.ext h).symm ((hH u v2).mp hv2).1
        · exact (Subtype.ext h).symm
    · have exo : ∀ x : Fin n, ∃ v : Subtype fun u : Fin n => G.degree u ≠ 3,
          G.Adj u.1 x → (v ≠ u ∧ G.Adj x v.1) := by
        intro x
        by_cases hx : G.Adj u.1 x
        · have hx3 : G.degree x = 3 := indep _ _ hx u.2
          have hc := n4 x hx3
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
            (by omega : 1 < ((G.neighborFinset x).filter (fun z => ¬ G.degree z = 3)).card)
          rw [Finset.mem_filter, mem_neighborFinset] at hp hq
          by_cases hpu : p = u.1
          · refine ⟨⟨q, hq.2⟩, fun _ => ⟨fun h => hpq ?_, hq.1⟩⟩
            rw [hpu]
            exact (congrArg Subtype.val h).symm
          · exact ⟨⟨p, hp.2⟩, fun _ => ⟨fun h => hpu (congrArg Subtype.val h), hp.1⟩⟩
        · exact ⟨u, fun h => absurd h hx⟩
      choose o ho using exo
      rw [← card_neighborFinset_eq_degree, ← hu4, ← card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn o
      · intro x hx
        simp only [Finset.mem_coe, mem_neighborFinset] at hx ⊢
        rw [hH]
        exact ⟨(ho x hx).1.symm, x, hx, (ho x hx).2⟩
      · intro x hx x2 hx2 heq
        simp only [Finset.mem_coe, mem_neighborFinset] at hx hx2
        by_contra hxx
        have hvu : u.1 ≠ (o x).1 := fun h => (ho x hx).1 (Subtype.ext h).symm
        have heq2 : o x = o x2 := heq
        have hx2o : G.Adj (o x).1 x2 := by rw [heq2]; exact (ho x2 hx2).2.symm
        rcases sq u.1 x (o x).1 x2 hx (ho x hx).2 hx2o hx2.symm with h | h
        · exact hvu h
        · exact hxx h
  by_cases hc4H : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y
  · obtain ⟨k, hk, hcyc⟩ := h1 _ H hne hdegH hc4H
    have h4 : 4 ≤ 2 ^ k := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hl := lift (2 ^ k) (by omega) hcyc
    refine finish (k + 1) (by omega) ?_
    rw [pow_succ, mul_comm]
    exact hl
  · push_neg at hc4H
    obtain ⟨a, x, b, y, e1, e2, e3, e4, hab, hxy⟩ := hc4H
    exact absurd (lift 4 (by norm_num) (copy_four H a x b y e1 e2 e3 e4 hab hxy)) hc8

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2
