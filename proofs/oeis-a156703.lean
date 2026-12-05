import OMAStatements.S_oeis_a156703
import Mathlib

/-!
OEIS A156703. For `n ≥ 1` the regular number `k = Nat.nth IsReg n = 2 ^ i * 5 ^ j` is at least 2,
and with `m = max i j` the term is `10 ^ m * (k - 1) / k = q * (k - 1)` where `q * k = 10 ^ m`.
It lies in `[10 ^ (m - 1), 10 ^ m)`, so it has exactly `m` digits. Hence the indices with `L` digits
correspond, through the exponents `(i, j)`, to the pairs with `max i j = L`, and there are
`(L + 1) + L` of those.
-/

namespace OMA.A156703

open OMA.S_oeis_a156703

lemma reg_inf : (Set.ofPred IsReg).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 ^ i) (Nat.pow_right_injective le_rfl)
    (fun i => show IsReg (2 ^ i) from ⟨i, 0, by simp⟩)

lemma nth_reg (n : ℕ) : IsReg (Nat.nth IsReg n) := Nat.nth_mem_of_infinite reg_inf n

lemma nth_zero' : Nat.nth IsReg 0 = 1 := by
  rw [Nat.nth_zero]
  apply IsLeast.csInf_eq
  refine ⟨show IsReg 1 from ⟨0, 0, by simp⟩, ?_⟩
  intro m hm
  obtain ⟨i, j, rfl⟩ : IsReg m := hm
  exact Nat.succ_le_of_lt (by positivity)

lemma two_le_nth (n : ℕ) (hn : 1 ≤ n) : 2 ≤ Nat.nth IsReg n := by
  have h := Nat.nth_strictMono reg_inf (show 0 < n by omega)
  rw [nth_zero'] at h
  exact h

lemma fact2 (i j : ℕ) : (2 ^ i * 5 ^ j).factorization 2 = i := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_five]
  simp

lemma fact5 (i j : ℕ) : (2 ^ i * 5 ^ j).factorization 5 = j := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_five]
  simp

lemma two_le_of_max (i j : ℕ) (h : 1 ≤ max i j) : 2 ≤ 2 ^ i * 5 ^ j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hj : 1 ≤ j := by simpa using h
    calc 2 ≤ 5 ^ 1 := by norm_num
      _ ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      _ = 2 ^ 0 * 5 ^ j := by simp
  · calc 2 = 2 ^ 1 * 1 := by norm_num
      _ ≤ 2 ^ i * 5 ^ j :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi) (Nat.one_le_pow _ _ (by norm_num))

lemma len_val (i j : ℕ) (h : 2 ≤ 2 ^ i * 5 ^ j) :
    (Nat.digits 10 (10 ^ (max i j) * (2 ^ i * 5 ^ j - 1) / (2 ^ i * 5 ^ j))).length = max i j := by
  have hi : i ≤ max i j := le_max_left i j
  have hj : j ≤ max i j := le_max_right i j
  have hm1 : 1 ≤ max i j := by
    by_contra hcon
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    rw [hi0, hj0] at h
    norm_num at h
  generalize max i j = m at hi hj hm1 ⊢
  generalize hk : 2 ^ i * 5 ^ j = k at h ⊢
  have hqk : 2 ^ (m - i) * 5 ^ (m - j) * k = 10 ^ m := by
    have e1 : (2 : ℕ) ^ (m - i) * 2 ^ i = 2 ^ m := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (5 : ℕ) ^ (m - j) * 5 ^ j = 5 ^ m := by
      rw [← pow_add]
      congr 1
      omega
    calc 2 ^ (m - i) * 5 ^ (m - j) * k
        = (2 ^ (m - i) * 2 ^ i) * (5 ^ (m - j) * 5 ^ j) := by rw [← hk]; ring
      _ = 2 ^ m * 5 ^ m := by rw [e1, e2]
      _ = 10 ^ m := by rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.mul_pow]
  have hqpos : 0 < 2 ^ (m - i) * 5 ^ (m - j) := by positivity
  generalize 2 ^ (m - i) * 5 ^ (m - j) = q at hqk hqpos
  have hval : 10 ^ m * (k - 1) / k = q * (k - 1) := by
    rw [← hqk]
    have e : q * k * (k - 1) = k * (q * (k - 1)) := by ring
    rw [e]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [hval]
  have hlt : q * (k - 1) < 10 ^ m := by
    rw [← hqk]
    exact (Nat.mul_lt_mul_left hqpos).mpr (by omega)
  have h10 : 10 ^ m = 10 * 10 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hge : 10 ^ (m - 1) ≤ q * (k - 1) := by
    have h2 : q * k ≤ 2 * (q * (k - 1)) := by
      have h3 : k ≤ 2 * (k - 1) := by omega
      calc q * k ≤ q * (2 * (k - 1)) := Nat.mul_le_mul_left q h3
        _ = 2 * (q * (k - 1)) := by ring
    rw [hqk, h10] at h2
    generalize 10 ^ (m - 1) = P at h2 ⊢
    generalize q * (k - 1) = A at h2 ⊢
    omega
  have hne : q * (k - 1) ≠ 0 := by
    have hP : 0 < 10 ^ (m - 1) := by positivity
    omega
  have hlt' : q * (k - 1) < 10 ^ (m - 1 + 1) := by
    rwa [show m - 1 + 1 = m by omega]
  rw [Nat.length_digits 10 _ (by norm_num) hne, Nat.log_eq_of_pow_le_of_lt_pow hge hlt']
  omega

lemma len_a (n : ℕ) (hn : 1 ≤ n) (i j : ℕ) (h : Nat.nth IsReg n = 2 ^ i * 5 ^ j) :
    (Nat.digits 10 (a n)).length = max i j := by
  have h2 := two_le_nth n hn
  rw [h] at h2
  have key := len_val i j h2
  unfold a
  simpa only [h, fact2, fact5] using key

lemma exT (L : ℕ) :
    ∃ T : Finset (ℕ × ℕ), T.card = 2 * L + 1 ∧ ∀ i j, (i, j) ∈ T ↔ max i j = L := by
  refine ⟨(Finset.range (L + 1)).image (fun t => (L, t)) ∪ (Finset.range L).image (fun t => (t, L)),
    ?_, ?_⟩
  · have hdisj : Disjoint ((Finset.range (L + 1)).image (fun t => (L, t)))
        ((Finset.range L).image (fun t => (t, L))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨s, -, rfl⟩ := hx1
      obtain ⟨t, ht, hts⟩ := hx2
      rw [Finset.mem_range] at ht
      have e : t = L := congrArg Prod.fst hts
      omega
    have i1 : Function.Injective (fun t : ℕ => (L, t)) := fun s t h => congrArg Prod.snd h
    have i2 : Function.Injective (fun t : ℕ => (t, L)) := fun s t h => congrArg Prod.fst h
    rw [Finset.card_union_eq_card_add_card.mpr hdisj, Finset.card_image_of_injective _ i1,
      Finset.card_image_of_injective _ i2, Finset.card_range, Finset.card_range]
    omega
  · intro i j
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨s, hs, rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩)
      · exact max_eq_left (by omega)
      · exact max_eq_right (by omega)
    · intro h
      rcases le_total i j with hle | hle
      · rw [max_eq_right hle] at h
        by_cases hil : i < L
        · right
          exact ⟨i, hil, rfl, h.symm⟩
        · left
          exact ⟨j, by omega, by omega, rfl⟩
      · rw [max_eq_left hle] at h
        left
        exact ⟨j, by omega, h.symm, rfl⟩

end OMA.A156703

open OMA.S_oeis_a156703 OMA.A156703 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156703.main := by
  intro L hL
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ × ℕ, ∀ n, ψ n =
      ((Nat.nth IsReg n).factorization 2, (Nat.nth IsReg n).factorization 5) := ⟨_, fun _ => rfl⟩
  have hψ : ∀ n i j, Nat.nth IsReg n = 2 ^ i * 5 ^ j → ψ n = (i, j) := by
    intro n i j h
    rw [hψdef, h, fact2, fact5]
  have hinj : Set.InjOn ψ {n : ℕ | 1 ≤ n ∧ (Nat.digits 10 (a n)).length = L} := by
    intro n1 _ n2 _ h12
    obtain ⟨i1, j1, h1⟩ := nth_reg n1
    obtain ⟨i2, j2, h2⟩ := nth_reg n2
    rw [hψ n1 i1 j1 h1, hψ n2 i2 j2 h2, Prod.mk.injEq] at h12
    apply Nat.nth_injective reg_inf
    rw [h1, h2, h12.1, h12.2]
  obtain ⟨T, hTcard, hT⟩ := exT L
  have himg : ψ '' {n : ℕ | 1 ≤ n ∧ (Nat.digits 10 (a n)).length = L} = ↑T := by
    ext ⟨i, j⟩
    rw [Finset.mem_coe, hT]
    constructor
    · rintro ⟨n, ⟨hn1, hlen⟩, hn⟩
      obtain ⟨i', j', h'⟩ := nth_reg n
      rw [hψ n i' j' h', Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      rw [len_a n hn1 _ _ h'] at hlen
      exact hlen
    · intro hmax
      obtain ⟨n, -, hn⟩ := Nat.exists_lt_card_nth_eq (show IsReg (2 ^ i * 5 ^ j) from ⟨i, j, rfl⟩)
      have hn1 : 1 ≤ n := by
        by_contra hcon
        have h0 : n = 0 := by omega
        rw [h0, nth_zero'] at hn
        have h2 : 2 ≤ 2 ^ i * 5 ^ j := two_le_of_max i j (by omega)
        rw [← hn] at h2
        omega
      refine ⟨n, ⟨hn1, ?_⟩, hψ n i j hn⟩
      rw [len_a n hn1 i j hn]
      exact hmax
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset, hTcard]
