import OMAStatements.S_arxiv_2305_17848

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17848.main := by
  intro p _
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  set f : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hd (ZMod p) with hf
  have F1 : ∀ a b : ZMod (p ^ 2), f a = f b → a ^ p = b ^ p := by
    intro a b h
    have h1 : (p : ZMod (p ^ 2)) ∣ a - b := by
      have h2 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
      have h3 : (((a - b).val : ℕ) : ZMod (p ^ 2)) = a - b := ZMod.natCast_zmod_val _
      rw [← h3] at h2 ⊢
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at h2
      exact Nat.cast_dvd_cast h2
    have h4 := dvd_sub_pow_of_dvd_sub h1 1
    rw [pow_one] at h4
    have h5 : (p : ZMod (p ^ 2)) ^ (1 + 1) = 0 := by
      have := ZMod.natCast_self (p ^ 2)
      push_cast at this
      simpa using this
    rw [h5, zero_dvd_iff, sub_eq_zero] at h4
    exact h4
  have F2 : ∀ a, f (a ^ p) = f a := fun a => by rw [map_pow, ZMod.pow_card]
  have fs : ∀ y : ZMod p, f ((y.val : ZMod (p ^ 2))) = y := by
    intro y
    rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨s, hs⟩ : ∃ s : ZMod p → ZMod (p ^ 2), ∀ y, s y = ((y.val : ℕ) : ZMod (p ^ 2)) ^ p :=
    ⟨_, fun _ => rfl⟩
  have S1 : ∀ a, s (f a) = a ^ p := fun a => by rw [hs]; exact F1 _ _ (fs _)
  have S2 : ∀ y, f (s y) = y := fun y => by rw [hs, F2, fs]
  have s0 : s 0 = 0 := by rw [← map_zero f, S1, zero_pow hp.ne_zero]
  have s1 : s 1 = 1 := by rw [← map_one f, S1, one_pow]
  have sinj : Function.Injective s := fun a b h => by rw [← S2 a, ← S2 b, h]
  have orbit : ∀ (c : ZMod (p ^ 2)) (n : ℕ),
      (fun x : ZMod (p ^ 2) => x ^ p + c)^[n + 1] 0 = c + s (n * f c) := by
    intro c n
    induction n with
    | zero => simp [s0, zero_pow hp.ne_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      show (c + s (n * f c)) ^ p + c = _
      rw [← S1, map_add, S2, add_comm]
      congr 2
      push_cast
      ring
  have h01 : (0 : ZMod (p ^ 2)) ≠ 1 := by
    intro h
    have := congrArg f h
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  set B : Finset (ZMod (p ^ 2)) := (Finset.univ.erase (1 : ZMod p)).image (fun y => 1 - s y)
    with hB
  have key : ∀ c : ZMod (p ^ 2),
      (∀ n : ℕ, (fun x : ZMod (p ^ 2) => x ^ p + c)^[n] 0 ≠ 1) ↔ c ∈ Finset.univ \ B := by
    intro c
    rw [Finset.mem_sdiff, hB, Finset.mem_image]
    constructor
    · intro h
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨y, hy, rfl⟩
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hne : (1 : ZMod p) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      refine h ((y / (1 - y)).val + 1) ?_
      rw [orbit, ZMod.natCast_zmod_val, map_sub, map_one, S2, div_mul_cancel₀ _ hne]
      ring
    · rintro ⟨-, h⟩ n hn
      cases n with
      | zero => exact h01 hn
      | succ n =>
        rw [orbit] at hn
        refine h ⟨n * f c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h1
          rw [h1, s1] at hn
          have hc : c = 0 := by linear_combination hn
          rw [hc, map_zero, mul_zero] at h1
          exact zero_ne_one h1
        · linear_combination -hn
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_univ_sdiff, ZMod.card, hB,
    Finset.card_image_of_injective _ (fun a b h => sinj (by linear_combination -h)),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  have := hp.one_lt
  omega
