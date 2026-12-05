import OMAStatements.S_oeis_a325458

-- Problem: A325458: Triangle read by rows where T(n,k) is the number of integer partitions of n with largest hook of size k, i.e., with (largest part) + (number of parts) - 1 = k
-- Upstream: statements/oeis-a325458.lean (declaration OMA.S_oeis_a325458.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- The identity is the classical one behind the conjecture of Franklin T. Adams-Watters at A049597
-- (the first hook of a partition with largest part a and b parts has a + b - 1 cells, and what is
-- left fits in an (a-1) x (b-1) box, whose partitions are counted by a Gaussian polynomial); the
-- write-up below is a self-contained proof of it by recursion, with no bijection needed.
--
-- Proof sketch. Let c(a,b,j) be the number of multisets of b integers in 1..a with sum j.
-- Splitting on whether a is a part gives, for a, b >= 0,
--   c(a+1,b+1,j) = c(a,b+1,j) + [a+1 <= j] c(a+1,b,j-(a+1)),
-- with c(a,0,j) = [j = 0] and c(0,b+1,j) = 0. Comparing with the q-Pascal rule
-- [n+1,m+1] = [n,m] + q^(m+1) [n,m+1] gives, by induction on a and then on b,
--   c(a+1,b,j) = [b <= j] * (coefficient of q^(j-b) in [a+b,a]).
-- A partition of n with largest part m+1 and (largest part) + (number of parts) - 1 = k is m+1
-- together with a multiset of k-m-1 integers in 1..m+1 with sum n-m-1, so there are
-- c(m+1,k-m-1,n-m-1) = coefficient of q^(n-k) in [k-1,m] of them; sum over m = 0..k-1.

namespace OMA.P325458
open OMA.S_oeis_a325458

/-- Multisets of `b` integers in `1..a` with sum `j`. -/
def S (a b j : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ x ∈ s, 1 ≤ x ∧ x ≤ a) ∧ Multiset.card s = b ∧ s.sum = j}

theorem mem_S {a b j : ℕ} {s : Multiset ℕ} :
    s ∈ S a b j ↔ (∀ x ∈ s, 1 ≤ x ∧ x ≤ a) ∧ Multiset.card s = b ∧ s.sum = j := Iff.rfl

theorem S_finite (a b j : ℕ) : (S a b j).Finite := by
  refine Set.Finite.subset (Set.finite_range (fun p : Nat.Partition j => p.parts)) ?_
  intro s hs
  obtain ⟨h1, -, h3⟩ := mem_S.mp hs
  exact ⟨⟨s, fun {i} hi => (h1 i hi).1, h3⟩, rfl⟩

noncomputable def c (a b j : ℕ) : ℕ := (S a b j).ncard

theorem c_zero_right (a j : ℕ) : c a 0 j = if j = 0 then 1 else 0 := by
  unfold c
  split_ifs with h
  · have e : S a 0 j = {0} := by
      ext s
      rw [mem_S, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h2, -⟩
        exact Multiset.card_eq_zero.mp h2
      · rintro rfl
        simp [h]
    rw [e, Set.ncard_singleton]
  · have e : S a 0 j = ∅ := by
      ext s
      rw [mem_S]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h2, h3⟩
      rw [Multiset.card_eq_zero.mp h2, Multiset.sum_zero] at h3
      exact h h3.symm
    rw [e, Set.ncard_empty]

theorem c_zero_left (b j : ℕ) : c 0 (b + 1) j = 0 := by
  have e : S 0 (b + 1) j = ∅ := by
    ext s
    rw [mem_S]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, -⟩
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h2
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
    have := h1 x hx
    omega
  unfold c
  rw [e, Set.ncard_empty]

theorem c_rec (a b j : ℕ) :
    c (a + 1) (b + 1) j
      = c a (b + 1) j + if a + 1 ≤ j then c (a + 1) b (j - (a + 1)) else 0 := by
  have hA : {s ∈ S (a + 1) (b + 1) j | a + 1 ∉ s} = S a (b + 1) j := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_S]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hn⟩
      refine ⟨fun x hx => ⟨(h1 x hx).1, ?_⟩, h2, h3⟩
      have h := (h1 x hx).2
      have hne : x ≠ a + 1 := fun e => hn (e ▸ hx)
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun x hx => ⟨(h1 x hx).1, ?_⟩, h2, h3⟩, fun hm => ?_⟩
      · have := (h1 x hx).2
        omega
      · have := (h1 _ hm).2
        omega
  have hB : {s ∈ S (a + 1) (b + 1) j | a + 1 ∈ s}
      = if a + 1 ≤ j then Multiset.cons (a + 1) '' S (a + 1) b (j - (a + 1)) else ∅ := by
    split_ifs with h
    · ext s
      simp only [Set.mem_ofPred_eq, mem_S, Set.mem_image]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hm⟩
        have e := Multiset.cons_erase hm
        have ec := congrArg Multiset.card e
        have es := congrArg Multiset.sum e
        rw [Multiset.card_cons] at ec
        rw [Multiset.sum_cons] at es
        exact ⟨s.erase (a + 1), ⟨fun x hx => h1 x (Multiset.mem_of_mem_erase hx), by omega,
          by omega⟩, e⟩
      · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
        refine ⟨⟨?_, ?_, ?_⟩, Multiset.mem_cons_self ..⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact ⟨by omega, le_rfl⟩
          · exact h1 x hx
        · rw [Multiset.card_cons, h2]
        · rw [Multiset.sum_cons, h3]
          omega
    · ext s
      simp only [Set.mem_ofPred_eq, mem_S, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, -, h3⟩, hm⟩
      have := Multiset.le_sum_of_mem hm
      omega
  have hfin := S_finite (a + 1) (b + 1) j
  have hu : S (a + 1) (b + 1) j
      = {s ∈ S (a + 1) (b + 1) j | a + 1 ∉ s} ∪ {s ∈ S (a + 1) (b + 1) j | a + 1 ∈ s} := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hd : Disjoint {s ∈ S (a + 1) (b + 1) j | a + 1 ∉ s}
      {s ∈ S (a + 1) (b + 1) j | a + 1 ∈ s} :=
    Set.disjoint_left.mpr fun s h1 h2 => h1.2 h2.2
  have key : (S (a + 1) (b + 1) j).ncard
      = {s ∈ S (a + 1) (b + 1) j | a + 1 ∉ s}.ncard
        + {s ∈ S (a + 1) (b + 1) j | a + 1 ∈ s}.ncard :=
    (congrArg Set.ncard hu).trans
      (Set.ncard_union_eq hd (hfin.subset fun s h => h.1) (hfin.subset fun s h => h.1))
  unfold c
  rw [key, hA, hB]
  split_ifs
  · rw [Set.ncard_image_of_injective _ (fun s t h => (Multiset.cons_inj_right _).mp h)]
  · rw [Set.ncard_empty]

theorem gauss_zero (n j : ℕ) : gaussCoeff n 0 j = if j = 0 then 1 else 0 := by
  cases n <;> simp [gaussCoeff]

theorem gauss_succ (n m j : ℕ) :
    gaussCoeff (n + 1) (m + 1) j
      = gaussCoeff n m j + if m + 1 ≤ j then gaussCoeff n (m + 1) (j - (m + 1)) else 0 := by
  rfl

theorem gauss_lt : ∀ n m j : ℕ, n < m → gaussCoeff n m j = 0 := by
  intro n
  induction n with
  | zero =>
    intro m j h
    rcases m with _ | m
    · omega
    · rfl
  | succ n ih =>
    intro m j h
    rcases m with _ | m
    · omega
    · rw [gauss_succ, ih m j (by omega), ih (m + 1) _ (by omega)]
      simp

theorem gauss_self : ∀ n j : ℕ, gaussCoeff n n j = if j = 0 then 1 else 0 := by
  intro n
  induction n with
  | zero => intro j; exact gauss_zero 0 j
  | succ n ih =>
    intro j
    rw [gauss_succ, ih, gauss_lt n (n + 1) _ (by omega)]
    simp

theorem ite2 (p q : Prop) [Decidable p] [Decidable q] (x : ℕ) :
    (if p then (if q then x else 0) else 0) = if p ∧ q then x else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem c_eq : ∀ a b j : ℕ,
    c (a + 1) b j = if b ≤ j then gaussCoeff (a + b) a (j - b) else 0 := by
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero =>
      intro j
      rw [c_zero_right, gauss_zero]
      simp
    | succ b ihb =>
      intro j
      rw [c_rec, c_zero_left, ihb]
      simp only [gauss_zero, ite2, Nat.zero_add]
      split_ifs <;> omega
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro j
      rw [c_zero_right]
      simp [gauss_self]
    | succ b ihb =>
      intro j
      rw [c_rec, iha (b + 1) j, ihb,
        show a + 1 + (b + 1) = a + 1 + b + 1 by omega,
        show a + (b + 1) = a + 1 + b by omega, gauss_succ, ite2]
      by_cases h1 : b + 1 ≤ j
      · rw [if_pos h1, if_pos h1]
        congr 1
        by_cases h2 : a + 1 ≤ j - (b + 1)
        · rw [if_pos (show a + 1 + 1 ≤ j ∧ b ≤ j - (a + 1 + 1) by omega), if_pos h2,
            show j - (a + 1 + 1) - b = j - (b + 1) - (a + 1) by omega]
        · rw [if_neg (show ¬(a + 1 + 1 ≤ j ∧ b ≤ j - (a + 1 + 1)) by omega), if_neg h2]
      · rw [if_neg h1, if_neg h1,
          if_neg (show ¬(a + 1 + 1 ≤ j ∧ b ≤ j - (a + 1 + 1)) by omega)]

theorem sup_mem : ∀ s : Multiset ℕ, s ≠ 0 → s.sup ∈ s := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro h; exact absurd rfl h
  | cons a s ih =>
    intro _
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · rcases le_total a s.sup with h | h
      · rw [sup_eq_right.mpr h]
        exact Multiset.mem_cons_of_mem (ih hs)
      · rw [sup_eq_left.mpr h]
        exact Multiset.mem_cons_self ..

theorem parts_ne_zero {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) : p.parts ≠ 0 := by
  intro h0
  have := p.parts_sum
  rw [h0, Multiset.sum_zero] at this
  omega

/-- The partitions of `n` with largest hook `k` and largest part `m + 1`. -/
def F (n k m : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p =>
    p.parts.sup + Multiset.card p.parts - 1 = k ∧ p.parts.sup - 1 = m

theorem fiber (n k m : ℕ) (hk : k ≤ n) (hm : m < k) :
    (F n k m).card = gaussCoeff (k - 1) m (n - k) := by
  have hinj : Function.Injective (fun p : Nat.Partition n => p.parts) :=
    fun p q h => Nat.Partition.ext h
  have himg : (((F n k m).image fun p : Nat.Partition n => p.parts : Finset (Multiset ℕ)) :
      Set (Multiset ℕ)) = Multiset.cons (m + 1) '' S (m + 1) (k - m - 1) (n - (m + 1)) := by
    ext s
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_S]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      have hmem := sup_mem _ (parts_ne_zero (by omega) p)
      have hpos := p.parts_pos hmem
      have hsup : p.parts.sup = m + 1 := by omega
      rw [hsup] at hmem
      have e := Multiset.cons_erase hmem
      have ec := congrArg Multiset.card e
      have es := congrArg Multiset.sum e
      rw [Multiset.card_cons] at ec
      rw [Multiset.sum_cons, p.parts_sum] at es
      refine ⟨p.parts.erase (m + 1), ⟨fun x hx => ?_, by omega, by omega⟩, e⟩
      have hx' := Multiset.mem_of_mem_erase hx
      have hle := Multiset.le_sup hx'
      have hp := p.parts_pos hx'
      omega
    · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
      have hsup : ((m + 1) ::ₘ t).sup = m + 1 := by
        rw [Multiset.sup_cons]
        exact sup_eq_left.mpr (Multiset.sup_le.mpr fun x hx => (h1 x hx).2)
      refine ⟨⟨(m + 1) ::ₘ t, ?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
      · intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · exact (h1 i hi).1
      · rw [Multiset.sum_cons, h3]
        omega
      · show ((m + 1) ::ₘ t).sup + Multiset.card ((m + 1) ::ₘ t) - 1 = k
        rw [hsup, Multiset.card_cons, h2]
        omega
      · show ((m + 1) ::ₘ t).sup - 1 = m
        rw [hsup]
        omega
  have h1 := Finset.card_image_of_injective (F n k m) hinj
  have h2 := c_eq m (k - m - 1) (n - (m + 1))
  unfold c at h2
  rw [← h1, ← Set.ncard_coe_finset, himg,
    Set.ncard_image_of_injective _ (fun s t h => (Multiset.cons_inj_right _).mp h), h2, if_pos (by omega),
    show m + (k - m - 1) = k - 1 by omega, show n - (m + 1) - (k - m - 1) = n - k by omega]

end OMA.P325458

theorem OMA.solution : type_of% @OMA.S_oeis_a325458.main := by
  intro n k hk1 hkn
  unfold OMA.S_oeis_a325458.A325458 OMA.S_oeis_a325458.A049597
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n => p.parts.sup - 1)
    (t := Finset.range (k - 1 + 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have h := OMA.P325458.fiber n k m hkn (by omega)
    unfold OMA.P325458.F at h
    rw [Finset.filter_filter, show n - 1 - (k - 1) = n - k by omega]
    exact h
  · intro p hp
    have hp' : p.parts.sup + Multiset.card p.parts - 1 = k := by simpa using hp
    have hc := Multiset.card_pos.mpr (OMA.P325458.parts_ne_zero (by omega) p)
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
