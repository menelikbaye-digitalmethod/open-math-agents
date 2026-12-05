import OMAStatements.S_oeis_a393615

open OMA.S_oeis_a393615

namespace A393615Proof

private def squareSum (s : Multiset ℕ) : ℕ := (s.map fun a => a ^ 2).sum

private def RootBag (n k : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card = n ∧ (∀ a ∈ s, a ≤ n) ∧ squareSum s = k

private theorem bag_multiplicities (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    ∃ c : Fin n → ℕ, (∑ i, c i) ≤ s.card ∧ (∑ i, c i * (i.val + 1) ^ 2) = squareSum s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [squareSum]⟩
  | cons a s ih =>
    have hsa : ∀ b ∈ s, b ≤ n := fun b h => hb b (Multiset.mem_cons_of_mem h)
    obtain ⟨c, hcard, hsum⟩ := ih hsa
    by_cases ha : a = 0
    · refine ⟨c, hcard.trans (by simp), ?_⟩
      simpa [squareSum, ha] using hsum
    · have hal : a ≤ n := hb a (Multiset.mem_cons_self _ _)
      let j : Fin n := ⟨a - 1, by omega⟩
      have hj : j.val + 1 = a := by dsimp [j]; omega
      refine ⟨fun i => c i + if i = j then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Multiset.card_cons]
        omega
      · simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, hj, hsum, squareSum,
          Multiset.map_cons, Multiset.sum_cons]
        omega

private theorem rep_iff_bag (n k : ℕ) : Rep n k ↔ RootBag n k := by
  constructor
  · rintro ⟨c, hc, hsum⟩
    let s : Multiset ℕ := ∑ i : Fin n, Multiset.replicate (c i) (i.val + 1)
    have hsCard : s.card = ∑ i, c i := by
      let f : Multiset ℕ →+ ℕ := ⟨⟨Multiset.card, Multiset.card_zero⟩, Multiset.card_add⟩
      change f (∑ i : Fin n, Multiset.replicate (c i) (i.val + 1)) = _
      rw [map_sum]
      simp [f]
    have hsSum : squareSum s = k := by
      let f := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun a : ℕ => a ^ 2))
      change f s = k
      rw [show s = ∑ i : Fin n, Multiset.replicate (c i) (i.val + 1) from rfl, map_sum]
      simpa [f, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] using hsum
    let padded := s + Multiset.replicate (n - s.card) 0
    refine ⟨padded, ?_, ?_, ?_⟩
    · simp only [padded, Multiset.card_add, Multiset.card_replicate]
      omega
    · intro a ha
      change a ∈ s + Multiset.replicate (n - s.card) 0 at ha
      rw [Multiset.mem_add] at ha
      rcases ha with ha | ha
      · change a ∈ (∑ i : Fin n, Multiset.replicate (c i) (i.val + 1)) at ha
        rw [Multiset.mem_sum] at ha
        obtain ⟨i, _, hi⟩ := ha
        have he := (Multiset.mem_replicate.mp hi).2
        omega
      · have he := (Multiset.mem_replicate.mp ha).2
        omega
    · simpa [padded, squareSum, Multiset.map_replicate, Multiset.sum_replicate] using hsSum
  · rintro ⟨s, hcard, hb, hsum⟩
    obtain ⟨c, hc, hs⟩ := bag_multiplicities n s hb
    exact ⟨c, hc.trans_eq hcard, hs.trans hsum⟩

private def loss (n a : ℕ) : ℕ := a * (2 * n - a)

private def lossSum (n : ℕ) (s : Multiset ℕ) : ℕ := (s.map (loss n)).sum

private def LossBag (n D : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card ≤ n ∧ (∀ a ∈ s, a ≤ n) ∧ lossSum n s = D

private theorem square_add_loss {n a : ℕ} (ha : a ≤ n) :
    (n - a) ^ 2 + loss n a = n ^ 2 := by
  rw [loss, show 2 * n - a = n + (n - a) by omega]
  generalize hb : n - a = b
  have hn : n = b + a := by omega
  rw [hn]
  ring

private theorem bag_identity (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    squareSum (s.map fun a => n - a) + lossSum n s = s.card * n ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [squareSum, lossSum]
  | cons a s ih =>
    have h := ih (fun b hb' => hb b (Multiset.mem_cons_of_mem hb'))
    have ha := square_add_loss (hb a (Multiset.mem_cons_self _ _))
    simp only [squareSum, lossSum, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    rw [Nat.add_mul, one_mul]
    unfold squareSum lossSum at h
    omega

private theorem complement_twice (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    (s.map fun a => n - a).map (fun a => n - a) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro a ha
  have h := hb a ha
  simp only [Function.comp_apply, id_eq]
  omega

private theorem loss_bag_iff {n D : ℕ} (hn : D ≤ n ^ 3) : LossBag n D ↔ Rep n (n ^ 3 - D) := by
  constructor
  · rintro ⟨s, hcard, hb, hsum⟩
    let p := s + Multiset.replicate (n - s.card) 0
    have hpCard : p.card = n := by
      simp only [p, Multiset.card_add, Multiset.card_replicate]
      omega
    have hpBound (a : ℕ) (ha : a ∈ p) : a ≤ n := by
      change a ∈ s + Multiset.replicate (n - s.card) 0 at ha
      rw [Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact hb a ha
      · have he := (Multiset.mem_replicate.mp ha).2
        omega
    have hpSum : lossSum n p = D := by
      simpa [p, lossSum, loss, Multiset.map_replicate, Multiset.sum_replicate] using hsum
    have h := bag_identity n p hpBound
    rw [hpCard, hpSum, ← (show n ^ 3 = n * n ^ 2 from by ring)] at h
    apply (rep_iff_bag _ _).mpr
    exact ⟨p.map (fun a => n - a), by simp [hpCard], by
      intro a ha
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
      omega, by omega⟩
  · intro h
    obtain ⟨s, hcard, hb, hsum⟩ := (rep_iff_bag _ _).mp h
    let d := s.map fun a => n - a
    have hdB (a : ℕ) (ha : a ∈ d) : a ≤ n := by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
      omega
    have hd := bag_identity n d hdB
    rw [show d.map (fun a => n - a) = s from complement_twice n s hb,
      show d.card = n by simp [d, hcard], ← (show n ^ 3 = n * n ^ 2 from by ring), hsum] at hd
    refine ⟨d, by simp [d, hcard], hdB, ?_⟩
    omega

private theorem rep_le_cube {n k : ℕ} (hk : Rep n k) : k ≤ n ^ 3 := by
  obtain ⟨s, hcard, hb, hsum⟩ := (rep_iff_bag _ _).mp hk
  have h := bag_identity n (s.map fun a => n - a) (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    omega)
  rw [complement_twice n s hb, Multiset.card_map, hcard, hsum, ← (show n ^ 3 = n * n ^ 2 from by ring)] at h
  omega

private def admissibleRange (n : ℕ) : Set ℕ :=
  {m | ∀ k, 1 ≤ k → k ≤ m → Rep n k}

private theorem range_upper (n : ℕ) : BddAbove (admissibleRange n) := by
  refine ⟨n ^ 3, ?_⟩
  intro m hm
  by_cases hz : m = 0
  · omega
  · exact rep_le_cube (hm m (by omega) le_rfl)

private theorem range_nonempty (n : ℕ) : (admissibleRange n).Nonempty :=
  ⟨0, by intro k hk hk'; omega⟩

private theorem a_le_cube (n : ℕ) : a n ≤ n ^ 3 := by
  exact csSup_le (range_nonempty n) (fun m hm => by
    by_cases hz : m = 0
    · omega
    · exact rep_le_cube (hm m (by omega) le_rfl))

private theorem range_le_a {n m : ℕ} (hm : ∀ k, 1 ≤ k → k ≤ m → Rep n k) : m ≤ a n :=
  le_csSup (range_upper n) hm

private theorem a_lt_of_missing {n k : ℕ} (hk : 1 ≤ k) (hMiss : ¬ Rep n k) : a n < k := by
  have h : a n ∈ admissibleRange n := Nat.sSup_mem (range_nonempty n) (range_upper n)
  by_contra! hh
  exact hMiss (h k hk hh)

end A393615Proof

namespace A393615Proof

private def triangle (a : ℕ) : ℕ := a.choose 2

private theorem twice_triangle (a : ℕ) : 2 * triangle a = a * (a - 1) := by
  simpa [triangle, Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose a 2).symm

private theorem triangle_succ (a : ℕ) : triangle (a + 1) = triangle a + a := by
  unfold triangle
  rw [Nat.choose_succ_succ' a 1, Nat.choose_one_right, Nat.add_comm]

private theorem greedy_triangle (M : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ triangle r ≤ M ∧ M - triangle r < r := by
  have hex : ∃ a, M < triangle a := by
    refine ⟨M + 2, ?_⟩
    have h := twice_triangle (M + 2)
    have he : M + 2 - 1 = M + 1 := by omega
    rw [he] at h
    nlinarith
  let k := Nat.find hex
  have hk : M < triangle k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp [triangle] at hk
  let r := k - 1
  have hr : r + 1 = k := by dsimp only [r]; omega
  have hle : triangle r ≤ M := by
    have h := Nat.find_min hex (by change r < k; omega)
    omega
  refine ⟨r, by omega, hle, ?_⟩
  rw [← hr, triangle_succ] at hk
  omega

private theorem greedy_le_sqrt (a M B : ℕ) (h : triangle a ≤ M) (hb : 2 * M < B ^ 2) : a ≤ B := by
  by_contra! hn
  have h₀ : B ≤ a - 1 := by omega
  have hp : B ^ 2 ≤ (a - 1) ^ 2 := Nat.pow_le_pow_left h₀ 2
  have hm : (a - 1) ^ 2 ≤ a * (a - 1) := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [← twice_triangle] at hm
  omega

private def triangleSum (s : Multiset ℕ) : ℕ := (s.map triangle).sum

private theorem card_le_sum_of_positive (s : Multiset ℕ) (h : ∀ a ∈ s, 1 ≤ a) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hl := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have ha := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem triangle_budget (n M : ℕ) (hM : M < 2 * n) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) ∧ triangleSum s = M ∧
      s.sum ≤ 2 * n.sqrt + 6 * n.sqrt.sqrt + 11 := by
  obtain ⟨r, hrpos, hrle, hR⟩ := greedy_triangle M
  let R := M - triangle r
  obtain ⟨t, htpos, htle, hT⟩ := greedy_triangle R
  let T := R - triangle t
  let u := n.sqrt
  let v := u.sqrt
  have hu : n < (u + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hv : u < (v + 1) ^ 2 := Nat.lt_succ_sqrt' u
  have hr : r ≤ 2 * u + 2 := greedy_le_sqrt r M _ hrle (by nlinarith)
  have htr : R < r := hR
  have hRlin : R ≤ 2 * u + 1 := by omega
  have hv' : u + 1 ≤ (v + 1) ^ 2 := by omega
  have ht : t ≤ 2 * v + 3 := greedy_le_sqrt t R _ htle (calc
    2 * R ≤ 2 * (2 * u + 1) := Nat.mul_le_mul_left _ hRlin
    _ < 4 * (u + 1) := by omega
    _ ≤ 4 * (v + 1) ^ 2 := Nat.mul_le_mul_left _ hv'
    _ ≤ (2 * v + 3) ^ 2 := by
      have h : 4 * (v + 1) ^ 2 + (4 * v + 5) = (2 * v + 3) ^ 2 := by ring
      omega)
  let s := r ::ₘ t ::ₘ Multiset.replicate T 2
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a ha
    simp only [s, Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact hrpos
    · exact htpos
    · have h := (Multiset.mem_replicate.mp ha).2
      omega
  · have hTwo : triangle 2 = 1 := by decide
    simp only [s, triangleSum, Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
      Multiset.sum_replicate, hTwo, smul_eq_mul, mul_one]
    dsimp only [T, R]
    omega
  · change s.sum ≤ 2 * u + 6 * v + 11
    simp only [s, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    change T < t at hT
    omega

private theorem triangle_exact_sum (n M A : ℕ) (hM : M < 2 * n)
    (hA : 2 * n.sqrt + 6 * n.sqrt.sqrt + 11 ≤ A) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, 1 ≤ a) ∧ s.sum = A ∧ triangleSum s = M := by
  obtain ⟨s, hpos, htri, hcost⟩ := triangle_budget n M hM
  let t := s + Multiset.replicate (A - s.sum) 1
  refine ⟨t, ?_, ?_, ?_⟩
  · intro a ha
    change a ∈ s + Multiset.replicate (A - s.sum) 1 at ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact hpos a ha
    · have he := (Multiset.mem_replicate.mp ha).2
      omega
  · simp only [t, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  · have hOne : triangle 1 = 0 := by decide
    simpa [t, triangleSum, Multiset.map_replicate, Multiset.sum_replicate, hOne] using htri

private theorem loss_add_triangle {n a : ℕ} (ha : a ≤ n) :
    loss n a + 2 * triangle a = (2 * n - 1) * a := by
  by_cases hz : a = 0
  · simp [loss, triangle, hz]
  · rw [loss, twice_triangle, ← Nat.mul_add, show (2 * n - a) + (a - 1) = 2 * n - 1 by omega]
    exact Nat.mul_comm _ _

private theorem loss_triangle_identity (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    lossSum n s + 2 * triangleSum s = (2 * n - 1) * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [lossSum, triangleSum]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have ha := loss_add_triangle (hb a (Multiset.mem_cons_self _ _))
    simp only [lossSum, triangleSum, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem loss_square_identity (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    lossSum n s + squareSum s = 2 * n * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [lossSum, squareSum]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have hal := hb a (Multiset.mem_cons_self _ _)
    have ha : loss n a + a ^ 2 = 2 * n * a := by
      rw [loss, pow_two, ← Nat.mul_add, Nat.sub_add_cancel (by omega : a ≤ 2*n), Nat.mul_comm a]
    simp only [lossSum, squareSum, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem loss_sum_ge (n : ℕ) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ≤ n) :
    n * s.sum ≤ lossSum n s := by
  induction s using Multiset.induction_on with
  | empty => simp [lossSum]
  | cons a s ih =>
    have hs := ih (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have hal := hb a (Multiset.mem_cons_self _ _)
    have ha : n * a ≤ loss n a := by
      rw [loss, Nat.mul_comm n a]
      exact Nat.mul_le_mul_left a (by omega)
    simp only [lossSum, Multiset.map_cons, Multiset.sum_cons, Nat.mul_add] at *
    omega

private theorem squareSum_le (s : Multiset ℕ) : squareSum s ≤ s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [squareSum]
  | cons a s ih =>
    simp only [squareSum, Multiset.map_cons, Multiset.sum_cons] at *
    calc
      a ^ 2 + (s.map fun a => a ^ 2).sum ≤ a ^ 2 + s.sum ^ 2 := Nat.add_le_add_left ih _
      _ ≤ (a + s.sum) ^ 2 := by
        have h : a ^ 2 + s.sum ^ 2 + 2 * a * s.sum = (a + s.sum) ^ 2 := by ring
        omega

end A393615Proof


namespace A393615Proof

private def unitLoss (n : ℕ) : ℕ := 2 * n - 1
private def budget (n : ℕ) : ℕ := 2 * n.sqrt + 6 * n.sqrt.sqrt + 11
private def lowerD (n : ℕ) : ℕ := unitLoss n * (2 * n.sqrt - 4) + 2
private def upperD (n : ℕ) : ℕ := unitLoss n * budget n

private theorem large_sqrt {n : ℕ} (hn : 10000 ≤ n) : 100 ≤ n.sqrt := by
  exact Nat.le_sqrt.mpr (by omega)

private theorem upper_small {n : ℕ} (hn : 10000 ≤ n) : 2 * upperD n ≤ n ^ 2 := by
  let u := n.sqrt
  have h100 : 100 ≤ u := large_sqrt hn
  have hu : u ^ 2 ≤ n := Nat.sqrt_le' n
  have hv : u.sqrt ≤ u := Nat.sqrt_le_self _
  have hbu : budget n ≤ 8 * u + 11 := by unfold budget; change 2 * u + 6 * u.sqrt + 11 ≤ _; omega
  have hmul : 100 * u ≤ u ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h100
  have hbn : 4 * budget n ≤ n := by omega
  unfold upperD unitLoss
  calc
    2 * ((2 * n - 1) * budget n) ≤ 2 * ((2 * n) * budget n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ = n * (4 * budget n) := by ring
    _ ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hbn

private theorem lower_gap {n : ℕ} (hn : 10000 ≤ n) : ¬ LossBag n (lowerD n) := by
  rintro ⟨s, _, hb, hsum⟩
  let u := n.sqrt
  let t := 2 * u - 4
  let A := s.sum
  let c := unitLoss n
  have hu : 100 ≤ u := large_sqrt hn
  have hut : t + 4 = 2 * u := by dsimp [t]; omega
  have hu2 : u ^ 2 ≤ n := Nat.sqrt_le' n
  have hc : c + 1 = 2 * n := by unfold c unitLoss; omega
  have hT : c * t + 2 + 2 * triangleSum s = c * A := by
    simpa only [hsum, lowerD, c, t, u, A, unitLoss] using loss_triangle_identity n s hb
  have hB : c * t + 2 + squareSum s = 2 * n * A := by
    simpa only [hsum, lowerD, c, t, u, A] using loss_square_identity n s hb
  have hbound : n * A ≤ c * t + 2 := by
    simpa only [hsum, lowerD, c, t, u, A] using loss_sum_ge n s hb
  have hBA : squareSum s ≤ A ^ 2 := squareSum_le s
  have hAt : t < A := by
    by_contra! h
    have hh := Nat.mul_le_mul_left c h
    omega
  have hpar : A % 2 = t % 2 := by
    have hparC : c % 2 = 1 := by omega
    have hcong := congrArg (· % 2) hT
    change (c * t + 2 + 2 * triangleSum s) % 2 = (c * A) % 2 at hcong
    have hOddMul (x : ℕ) : c * x % 2 = x % 2 := by
      rw [Nat.mul_mod, hparC, one_mul, Nat.mod_mod]
    have hEven : (2 + 2 * triangleSum s) % 2 = 0 := by omega
    rw [Nat.add_assoc, Nat.add_mod (c * t), hOddMul t, hEven, add_zero,
      Nat.mod_mod, hOddMul A] at hcong
    exact hcong.symm
  have htA : t + 2 ≤ A := by omega
  have hsm : c * t + 2 < n ^ 2 := by
    have hu100 : 100 * u ≤ u ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu
    have hct : c * t ≤ (2 * n) * t := Nat.mul_le_mul_right _ (by omega)
    have hnn := Nat.mul_le_mul_left n (show 2 * t + 1 ≤ n by omega)
    have hex : (2 * n) * t + n = n * (2 * t + 1) := by ring
    rw [← hex, ← pow_two] at hnn
    omega
  have hAn : A ≤ n := by
    by_contra! h
    have hle : n ^ 2 ≤ n * A := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hmon : 2 * n * (t + 2) + A ^ 2 ≤ 2 * n * A + (t + 2) ^ 2 := by
    zify
    have hh : (0 : ℤ) ≤ ((A : ℤ) - ((t : ℤ) + 2)) * (2 * (n : ℤ) - A - (t + 2)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hstrict : c * t + 2 + (t + 2) ^ 2 < 2 * n * (t + 2) := by
    have ht2 : (t + 2) ^ 2 + 4 * (t + 2) + 4 = 4 * (u ^ 2) := by
      have h := congrArg (· ^ 2) hut
      calc
        _ = (t + 4) ^ 2 := by ring
        _ = (2 * u) ^ 2 := h
        _ = _ := by ring
    have hct : c * t + t = 2 * n * t := by rw [← hc]; ring
    have he : 2 * n * (t + 2) = 2 * n * t + 4 * n := by ring
    omega
  omega

private theorem square_lt_cube {n : ℕ} (hn : 10000 ≤ n) : n ^ 2 < n ^ 3 := by
  have hsq : 0 < n ^ 2 := by positivity
  have hm := Nat.mul_lt_mul_of_pos_left (show 1 < n by omega) hsq
  rwa [mul_one, ← (show n ^ 3 = n ^ 2 * n from by ring)] at hm

private theorem lower_estimate {n : ℕ} (hn : 10000 ≤ n) : lowerD n ≤ n ^ 3 - a n := by
  have hsmall := upper_small hn
  have hLu : lowerD n ≤ upperD n := by
    have hgap : 2 * n.sqrt - 4 + 1 ≤ budget n := by unfold budget; omega
    have hc : 2 ≤ unitLoss n := by unfold unitLoss; omega
    have h := Nat.mul_le_mul_left (unitLoss n) hgap
    rw [Nat.mul_add, mul_one] at h
    unfold lowerD upperD
    omega
  have hpow := square_lt_cube hn
  have hpos : 1 ≤ n ^ 3 - lowerD n := by omega
  have hrep : ¬ Rep n (n ^ 3 - lowerD n) :=
    fun h => lower_gap hn ((loss_bag_iff (by omega)).mpr h)
  have hlt := a_lt_of_missing hpos hrep
  omega

end A393615Proof

namespace A393615Proof

private theorem middle_cover {n d : ℕ} (hn : 10000 ≤ n) (hd₁ : upperD n ≤ d)
    (hd₂ : 2 * d ≤ 3 * n ^ 2) :
    ∃ s : Multiset ℕ, s.card ≤ n - 3 ∧ (∀ a ∈ s, a ≤ n) ∧ lossSum n s = d := by
  let c := unitLoss n
  let q := d / c
  let A := q + 1 + (d + q + 1) % 2
  have hc : c + 1 = 2 * n := by unfold c unitLoss; omega
  have hcp : 0 < c := by omega
  have hq₁ : c * q ≤ d := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hq₂ : d < c * (q + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hcp).mp (by change q < q + 1; omega)
  have hA₁ : d ≤ c * A := le_trans (Nat.le_of_lt hq₂) (Nat.mul_le_mul_left _ (by unfold A; omega))
  have hA₂ : c * A ≤ d + 2 * c := by
    have h := Nat.mul_le_mul_left c (show A ≤ q + 2 by unfold A; omega)
    have he : c * (q + 2) = c * q + 2 * c := by ring
    omega
  have hApar : c * A % 2 = d % 2 := by
    have hp : c % 2 = 1 := by omega
    rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
    unfold A
    omega
  let M := (c * A - d) / 2
  have hM₂ : 2 * M + d = c * A := by unfold M; omega
  have hM : M < 2 * n := by omega
  have hA₃ : budget n ≤ A := by
    have h : budget n ≤ q := by
      apply (Nat.le_div_iff_mul_le hcp).mpr
      simpa [upperD, c, Nat.mul_comm] using hd₁
    unfold A
    omega
  have hA₄ : A ≤ n - 3 := by
    have h₁ : 7 * n ≤ 4 * c := by omega
    have h₂ : 7 * n ≤ 8 * (n - 4) := by omega
    have hm := Nat.mul_le_mul h₁ h₂
    have hl : (7 * n) * (7 * n) = 49 * n ^ 2 := by ring
    have hr : (4 * c) * (8 * (n - 4)) = 32 * (c * (n - 4)) := by ring
    rw [hl, hr] at hm
    have hp : 0 < n ^ 2 := by positivity
    have hlim : d < c * (n - 4) := by omega
    have hq : q < n - 4 := by
      apply (Nat.div_lt_iff_lt_mul hcp).mpr
      rwa [Nat.mul_comm]
    unfold A
    omega
  obtain ⟨s, hpos, hsum, htri⟩ := triangle_exact_sum n M A hM hA₃
  have hcard := card_le_sum_of_positive s hpos
  have hbound (a : ℕ) (ha : a ∈ s) : a ≤ n := by
    have hs := Multiset.le_sum_of_mem ha
    omega
  refine ⟨s, by omega, hbound, ?_⟩
  have he := loss_triangle_identity n s hbound
  change lossSum n s + 2 * triangleSum s = c * s.sum at he
  rw [hsum, htri] at he
  omega

private theorem large_cover {n D : ℕ} (hn : 10000 ≤ n) (hD : D ≤ n ^ 3)
    (hLarge : 4 * n ^ 2 ≤ D) : Rep n (n ^ 3 - D) := by
  let k := n ^ 3 - D
  let q := k / n ^ 2
  let r := k % n ^ 2
  have hdiv : n ^ 2 * q + r = k :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div k _)
  have hkd : k + D = n ^ 3 := by unfold k; omega
  have hn₂ : 0 < n ^ 2 := by positivity
  have hr : r < n ^ 2 := Nat.mod_lt _ hn₂
  change Rep n k
  clear_value r q k
  have hq : q + 4 ≤ n := by
    have he : n ^ 3 = n ^ 2 * n := by ring
    have hq' : n ^ 2 * (q + 4) ≤ n ^ 2 * n := by
      rw [← he, Nat.mul_add, Nat.mul_comm (n ^ 2) 4]
      omega
    exact Nat.le_of_mul_le_mul_left hq' hn₂
  obtain ⟨a, b, c, e, hs⟩ := Nat.sum_four_squares r
  have hroot (x : ℕ) (hx : x ^ 2 ≤ r) : x ≤ n := by
    by_contra! h
    have he : n ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  let roots := (a ::ₘ b ::ₘ c ::ₘ e ::ₘ Multiset.replicate q n) +
    Multiset.replicate (n - (q + 4)) 0
  apply (rep_iff_bag _ _).mpr
  refine ⟨roots, ?_, ?_, ?_⟩
  · simp only [roots, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
    omega
  · intro x hx
    simp only [roots, Multiset.mem_add, Multiset.mem_cons] at hx
    rcases hx with (rfl | rfl | rfl | rfl | h) | h
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact hroot _ (by omega)
    · exact (Multiset.mem_replicate.mp h).2.le
    · exact (Multiset.mem_replicate.mp h).2.le.trans (Nat.zero_le _)
  · simp only [roots, squareSum, Multiset.map_add, Multiset.map_cons, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    rw [Nat.mul_comm q]
    omega

private theorem small_cover {n D : ℕ} (hn : 10000 ≤ n) (hD : D ≤ n ^ 3)
    (hAbove : upperD n ≤ D) (hSmall : D < 4 * n ^ 2) : Rep n (n ^ 3 - D) := by
  let q := D / n ^ 2
  let r := D % n ^ 2
  have hn₂ : 0 < n ^ 2 := by positivity
  have hq : q < 4 := by
    apply (Nat.div_lt_iff_lt_mul hn₂).mpr
    simpa [Nat.mul_comm] using hSmall
  have hr : r < n ^ 2 := Nat.mod_lt _ hn₂
  have hdiv : q * n ^ 2 + r = D := by
    calc
      q * n ^ 2 + r = r + n ^ 2 * q := by ac_rfl
      _ = D := Nat.mod_add_div D (n ^ 2)
  clear_value q r
  have hs := upper_small hn
  have hchoice : ∃ j d, j ≤ 3 ∧ upperD n ≤ d ∧ 2 * d ≤ 3 * n ^ 2 ∧ j * n ^ 2 + d = D := by
    by_cases h : upperD n ≤ r
    · exact ⟨q, r, by omega, h, by omega, hdiv⟩
    · have hqp : 0 < q := by
        by_contra! hz
        have he : q = 0 := by omega
        rw [he, zero_mul, zero_add] at hdiv
        omega
      refine ⟨q - 1, n ^ 2 + r, by omega, by omega, by omega, ?_⟩
      have hdiff : q - 1 + 1 = q := by omega
      rw [← hdiff, Nat.add_mul, one_mul] at hdiv
      omega
  obtain ⟨j, d, hj, hd₁, hd₂, hd⟩ := hchoice
  obtain ⟨s, hsCard, hsB, hsD⟩ := middle_cover hn hd₁ hd₂
  have hFull : loss n n = n ^ 2 := by
    simpa using (square_add_loss (le_rfl : n ≤ n))
  apply (loss_bag_iff hD).mp
  refine ⟨Multiset.replicate j n + s, ?_, ?_, ?_⟩
  · simp only [Multiset.card_add, Multiset.card_replicate]
    omega
  · intro a ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact (Multiset.mem_replicate.mp ha).2.le
    · exact hsB a ha
  · simpa [lossSum, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, hFull,
      show (s.map (loss n)).sum = d from hsD] using hd

private theorem upper_estimate {n : ℕ} (hn : 10000 ≤ n) : n ^ 3 - a n ≤ upperD n := by
  have hsmall := upper_small hn
  have hpow := (square_lt_cube hn).le
  have hrep : n ^ 3 - upperD n ≤ a n := by
    apply range_le_a
    intro k hk hku
    let D := n ^ 3 - k
    have hD : D ≤ n ^ 3 := Nat.sub_le _ _
    have he : n ^ 3 - D = k := by unfold D; omega
    rw [← he]
    by_cases hLarge : 4 * n ^ 2 ≤ D
    · exact large_cover hn hD hLarge
    · exact small_cover hn hD (by unfold D; omega) (by omega)
  omega

end A393615Proof

open Filter Topology

namespace A393615Proof

private theorem cast_sqrt_bounds (n : ℕ) :
    (n.sqrt : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n < (n.sqrt : ℝ) + 1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n

private theorem cast_sqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem floor_sqrt_ratio :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop cast_sqrt_atTop
  have hl : Tendsto (fun n : ℕ => 1 - 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    rw [le_div_iff₀ hp, sub_mul, one_mul, div_mul_cancel₀ 1 hp.ne']
    linarith [(cast_sqrt_bounds n).2]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    exact (div_le_one hp).mpr (cast_sqrt_bounds n).1

private theorem fourth_sqrt_ratio :
    Tendsto (fun n : ℕ => (n.sqrt.sqrt : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp cast_sqrt_atTop
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hpp : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.2 hp
    have hmono : (n.sqrt.sqrt : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
      (cast_sqrt_bounds n.sqrt).1.trans (Real.sqrt_le_sqrt (cast_sqrt_bounds n).1)
    calc
      _ ≤ Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt n := div_le_div_of_nonneg_right hmono hp.le
      _ = 1 / Real.sqrt (Real.sqrt (n : ℝ)) := by
        apply (div_eq_div_iff hp.ne' hpp.ne').mpr
        simpa only [one_mul] using Real.mul_self_sqrt hp.le

private theorem unit_ratio :
    Tendsto (fun n : ℕ => (unitLoss n : ℝ) / n) atTop (𝓝 2) := by
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => 2 - (1 : ℝ) / n) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [unitLoss, Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    sub_div, mul_div_cancel_right₀ 2 hp]

private theorem upper_ratio :
    Tendsto (fun n : ℕ => (upperD n : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
  have hconst : Tendsto (fun n : ℕ => (11 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop cast_sqrt_atTop
  have hr := ((floor_sqrt_ratio.const_mul (2 : ℝ)).add (fourth_sqrt_ratio.const_mul 6)).add hconst
  have hr' : Tendsto (fun n : ℕ => (budget n : ℝ) / Real.sqrt n) atTop (𝓝 2) := by
    have hr'' : Tendsto (fun n : ℕ => 2 * ((n.sqrt : ℝ) / Real.sqrt n) +
        6 * ((n.sqrt.sqrt : ℝ) / Real.sqrt n) + 11 / Real.sqrt n) atTop (𝓝 2) := by
      simpa using hr
    apply hr''.congr
    intro n
    unfold budget
    push_cast
    ring
  have hh : Tendsto (fun n : ℕ => ((unitLoss n : ℝ) / (n : ℝ)) *
      ((budget n : ℝ) / Real.sqrt n)) atTop (𝓝 4) := by
    convert unit_ratio.mul hr' using 1
    norm_num
  apply hh.congr
  intro n
  simp only [upperD, Nat.cast_mul, div_mul_div_comm]

private theorem lower_ratio :
    Tendsto (fun n : ℕ => (lowerD n : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
  have hconst : Tendsto (fun n : ℕ => (4 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop cast_sqrt_atTop
  have hr : Tendsto (fun n : ℕ => 2 * ((n.sqrt : ℝ) / Real.sqrt n) - 4 / Real.sqrt n) atTop (𝓝 2) := by
    simpa using (floor_sqrt_ratio.const_mul (2 : ℝ)).sub hconst
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt n) atTop atTop := hn.atTop_mul_atTop₀ cast_sqrt_atTop
  have hc : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hh := (unit_ratio.mul hr).add hc
  have hh' : Tendsto (fun n : ℕ => (unitLoss n : ℝ) / n *
      (2 * ((n.sqrt : ℝ) / Real.sqrt n) - 4 / Real.sqrt n) +
      2 / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 4) := by
    convert hh using 1
    norm_num
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
  have hu := large_sqrt hn
  have h : 4 ≤ 2 * n.sqrt := by omega
  rw [lowerD, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h, Nat.cast_mul]
  push_cast
  rw [add_div, ← div_mul_div_comm]
  ring

private theorem exact_constant :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (n : ℝ) ^ 3 - (a n : ℝ))
        (fun n : ℕ => 4 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3 - (a n : ℝ)) / ((n : ℝ) * Real.sqrt n))
      atTop (𝓝 4) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower_ratio upper_ratio ?_ ?_
    · filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : (lowerD n : ℝ) ≤ ((n ^ 3 - a n : ℕ) : ℝ) := by exact_mod_cast lower_estimate hn
      simpa only [Nat.cast_sub (a_le_cube n), Nat.cast_pow] using h
    · filter_upwards [eventually_ge_atTop (10000 : ℕ)] with n hn
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : ((n ^ 3 - a n : ℕ) : ℝ) ≤ (upperD n : ℝ) := by exact_mod_cast upper_estimate hn
      simpa only [Nat.cast_sub (a_le_cube n), Nat.cast_pow] using h
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hh : Tendsto (fun n : ℕ => ((n : ℝ) ^ 3 - (a n : ℝ)) /
      ((n : ℝ) * Real.sqrt n) / 4) atTop (𝓝 1) := by
    convert hs.div_const (4 : ℝ) using 1
    norm_num
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change _ = ((n : ℝ) ^ 3 - (a n : ℝ)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2))
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
    ← Real.sqrt_eq_rpow, div_div, mul_comm 4]

end A393615Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a393615.main :=
  ⟨4, by norm_num, A393615Proof.exact_constant⟩
