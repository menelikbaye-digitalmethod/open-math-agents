import OMAStatements.S_oeis_a120427
import Mathlib

/-!
Disproof of the conjecture lim a(n)/n = 1/π for A120427 (it is false).
For odd primes p and r coprime to 2p, the pairs (r^2 + 2rp + 2p^2, 2p(p+r)) lie in P and are distinct.
The divergence of the sum of prime reciprocals gives a finite set S of odd primes with sum of 1/p at
least 30; then C N is at least 5N - K for a constant K, so C N is at least 4N for large N,
and a(C N)/C N is at most 1/4 < 1/π along an unbounded sequence of indices.
-/

namespace A120427Proof
open Finset OMA.S_oeis_a120427

lemma exS : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) ∧ (30 : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / p := by
  by_contra h
  push Not at h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := 31) (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)
    fun u => ?_
  have h1 := h (u.filter (fun p => p.Prime ∧ 3 ≤ p)) (by intro p hp; exact (mem_filter.1 hp).2)
  have hpt : ∀ x ∈ u, Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) x ≤
      (if x.Prime ∧ 3 ≤ x then (1 : ℝ) / x else 0) + (if x = 2 then (1 : ℝ) else 0) := by
    intro x _
    by_cases hx : x.Prime
    · rw [Set.indicator_of_mem (by simpa using hx)]
      by_cases h3 : 3 ≤ x
      · rw [if_pos ⟨hx, h3⟩]; split_ifs <;> norm_num
      · have : x = 2 := by have := hx.two_le; omega
        subst this; norm_num
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      positivity
  calc _ ≤ ∑ x ∈ u, ((if x.Prime ∧ 3 ≤ x then (1 : ℝ) / x else 0) + (if x = 2 then (1 : ℝ) else 0)) :=
        sum_le_sum hpt
    _ = ∑ x ∈ u.filter (fun p => p.Prime ∧ 3 ≤ p), (1 : ℝ) / x + (if 2 ∈ u then 1 else 0) := by
        rw [sum_add_distrib, sum_filter, sum_ite_eq']
    _ ≤ 30 + 1 := by
        exact add_le_add h1.le (by split_ifs <;> norm_num)
    _ = 31 := by norm_num

lemma block (m : ℕ) : ∀ T : ℕ, T * Nat.totient m ≤ ((Ico 0 (m * T)).filter (fun x => m.Coprime x)).card
  | 0 => by simp
  | T + 1 => by
    have ih := block m T
    have hu : Ico 0 (m * (T + 1)) = Ico 0 (m * T) ∪ Ico (m * T) (m * T + m) := by
      rw [Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]; ring_nf
    rw [hu, filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      Nat.filter_coprime_Ico_eq_totient]
    nlinarith

lemma mem (p r : ℕ) (hp : p.Prime) (hr : Nat.Coprime (2 * p) r) :
    (r ^ 2 + 2 * r * p + 2 * p ^ 2, 2 * p * (p + r)) ∈ P := by
  have h2 : Nat.Coprime 2 r := Nat.Coprime.coprime_mul_right hr
  have hpr : Nat.Coprime p r := Nat.Coprime.coprime_mul_left hr
  have hodd : Odd r := (Nat.coprime_two_left).1 h2
  have hp1 := hp.one_lt
  refine ⟨by nlinarith, by nlinarith, ?_, ⟨r, by push_cast; ring⟩, ⟨r + 2 * p, by ring⟩⟩
  have c2 : Nat.Coprime (r ^ 2 + 2 * r * p + 2 * p ^ 2) 2 := by
    rw [Nat.coprime_two_right]
    have : r ^ 2 + 2 * r * p + 2 * p ^ 2 = r ^ 2 + 2 * (r * p + p ^ 2) := by ring
    rw [this]; exact (hodd.pow).add_even (even_two_mul _)
  have cp : Nat.Coprime (r ^ 2 + 2 * r * p + 2 * p ^ 2) p := by
    have : r ^ 2 + 2 * r * p + 2 * p ^ 2 = r ^ 2 + (2 * r + 2 * p) * p := by ring
    rw [this, Nat.coprime_add_mul_right_left]
    exact (Nat.Coprime.pow_left 2 hpr.symm)
  have cpr : Nat.Coprime (r ^ 2 + 2 * r * p + 2 * p ^ 2) (p + r) := by
    have : r ^ 2 + 2 * r * p + 2 * p ^ 2 = p ^ 2 + (p + r) * (p + r) := by ring
    rw [this, Nat.coprime_add_mul_right_left]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_add_right]; exact hpr
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c2 cp) cpr

lemma inj (p r p' r' : ℕ)
    (h : (r ^ 2 + 2 * r * p + 2 * p ^ 2, 2 * p * (p + r)) = (r' ^ 2 + 2 * r' * p' + 2 * p' ^ 2, 2 * p' * (p' + r'))) :
    p = p' ∧ r = r' := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr : r ^ 2 = r' ^ 2 := by nlinarith
  obtain rfl := Nat.pow_left_injective (n := 2) (by norm_num) hr
  exact ⟨le_antisymm (by nlinarith) (by nlinarith), rfl⟩

lemma fin (N : ℕ) : {q : ℕ × ℕ | q ∈ P ∧ q.2 ≤ N}.Finite := by
  apply (Set.Finite.subset (Finset.finite_toSet (range (4 * N ^ 2 + 1) ×ˢ range (N + 1))))
  rintro ⟨x, y⟩ ⟨⟨hx, hy, _, ⟨s, hs⟩, ⟨t, ht⟩⟩, hN⟩
  simp only at hy hN hs ht
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  refine ⟨?_, by omega⟩
  have ht' : ((x : ℤ) + y) = (t : ℤ) * t := by exact_mod_cast ht
  have hv : s * s < (t : ℤ) * t := by nlinarith
  have habs : |s| < |(t : ℤ)| := by
    apply sq_lt_sq.1; nlinarith
  have hts : (|(t : ℤ)| - |s|) * (|(t : ℤ)| + |s|) = 2 * y := by
    nlinarith [abs_mul_abs_self (t : ℤ), abs_mul_abs_self s]
  have hs0 := abs_nonneg s
  have hu : |(t : ℤ)| ≤ 2 * y := by nlinarith
  have hyN : (y : ℤ) ≤ N := by exact_mod_cast hN
  have : (x : ℤ) < 4 * N ^ 2 + 1 := by nlinarith [abs_mul_abs_self (t : ℤ)]
  exact_mod_cast this


lemma tot2p (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : Nat.totient (2 * p) = p - 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)), Nat.totient_prime hp]
  simp

lemma lowerC (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (N : ℕ) :
    ∑ p ∈ S, (p - 1) * (N / (4 * p ^ 2) - 1) ≤ Set.ncard {q : ℕ × ℕ | q ∈ P ∧ q.2 ≤ N} := by
  set G := S.sigma (fun p => {r ∈ Ico 0 (2 * p * (N / (4 * p ^ 2) - 1)) | (2 * p).Coprime r})
  set f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2 ^ 2 + 2 * z.2 * z.1 + 2 * z.1 ^ 2, 2 * z.1 * (z.1 + z.2))
  have hG : ∑ p ∈ S, (p - 1) * (N / (4 * p ^ 2) - 1) ≤ G.card := by
    rw [card_sigma]
    apply sum_le_sum
    intro p hp
    have := block (2 * p) (N / (4 * p ^ 2) - 1)
    rw [tot2p p (hS p hp).1 (hS p hp).2] at this
    rw [mul_comm]; exact this
  have himg : (G.image f).card = G.card := by
    apply card_image_of_injOn
    rintro ⟨p, r⟩ _ ⟨p', r'⟩ _ h
    obtain ⟨rfl, rfl⟩ := inj p r p' r' h
    rfl
  have hsub : (↑(G.image f) : Set (ℕ × ℕ)) ⊆ {q : ℕ × ℕ | q ∈ P ∧ q.2 ≤ N} := by
    intro q hq
    simp only [coe_image, Set.mem_image, mem_coe, G, mem_sigma, mem_filter, mem_Ico] at hq
    obtain ⟨⟨p, r⟩, ⟨hp, ⟨_, hr⟩, hc⟩, rfl⟩ := hq
    refine ⟨mem p r (hS p hp).1 hc, ?_⟩
    show 2 * p * (p + r) ≤ N
    have h3 := (hS p hp).2
    have hD : N / (4 * p ^ 2) * (4 * p ^ 2) ≤ N := Nat.div_mul_le_self _ _
    set D := N / (4 * p ^ 2)
    have hT : 1 ≤ D - 1 := by
      by_contra! h0
      rw [Nat.lt_one_iff.1 h0] at hr; simp at hr
    obtain ⟨T, hTD⟩ : ∃ T, D = T + 1 := ⟨D - 1, by omega⟩
    rw [hTD, Nat.add_sub_cancel] at hr
    rw [hTD] at hD
    nlinarith
  calc _ ≤ G.card := hG
    _ = (G.image f).card := himg.symm
    _ = Set.ncard (↑(G.image f) : Set (ℕ × ℕ)) := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (fin N)

lemma real_bd (p N : ℕ) (h3 : 3 ≤ p) :
    (N : ℝ) / (6 * p) - 2 * p ≤ (((p - 1) * (N / (4 * p ^ 2) - 1) : ℕ) : ℝ) := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hk : 0 < 4 * p ^ 2 := by positivity
  have hlt : N < N / (4 * p ^ 2) * (4 * p ^ 2) + 4 * p ^ 2 := Nat.lt_div_mul_add hk
  set D := N / (4 * p ^ 2)
  set x : ℝ := (N : ℝ) / (4 * p ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hN : (N : ℝ) = 4 * p ^ 2 * x := by rw [hx]; field_simp
  have hDx : x - 1 < D := by
    have : (N : ℝ) < D * (4 * p ^ 2) + 4 * p ^ 2 := by exact_mod_cast hlt
    rw [hN] at this
    nlinarith
  have h6 : (N : ℝ) / (6 * p) = 2 * p * x / 3 := by rw [hN]; field_simp; ring
  rw [h6]
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · rw [h0] at hDx
    simp only [Nat.cast_zero] at hDx
    have : (0 : ℝ) ≤ (((p - 1) * (D - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  · have hp1 : 1 ≤ p := by omega
    push_cast [Nat.cast_sub hp1, Nat.cast_sub h0]
    nlinarith

end A120427Proof

open Filter Topology Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a120427.main) := by
  intro h
  obtain ⟨S, hS, hsum⟩ := A120427Proof.exS
  have hC : ∀ N : ℕ, (∑ p ∈ S, (2 * p : ℝ)) ≤ N → 4 * (N : ℝ) ≤ OMA.S_oeis_a120427.C N := by
    intro N hN
    have h1 := A120427Proof.lowerC S hS N
    have h1' : ((∑ p ∈ S, (p - 1) * (N / (4 * p ^ 2) - 1) : ℕ) : ℝ) ≤
        (OMA.S_oeis_a120427.C N : ℝ) := by exact_mod_cast h1
    have h2 : ∑ p ∈ S, ((N : ℝ) / (6 * p) - 2 * p) ≤
        ((∑ p ∈ S, (p - 1) * (N / (4 * p ^ 2) - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro p hp
      have := A120427Proof.real_bd p N (hS p hp).2
      exact_mod_cast this
    have h3 : ∑ p ∈ S, ((N : ℝ) / (6 * p) - 2 * p) =
        (N : ℝ) / 6 * ∑ p ∈ S, (1 : ℝ) / p - ∑ p ∈ S, (2 * p : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have : (p : ℝ) ≠ 0 := by have := (hS p hp).2; positivity
      field_simp
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have h4 : (N : ℝ) / 6 * 30 ≤ (N : ℝ) / 6 * ∑ p ∈ S, (1 : ℝ) / p :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hπ : (3 / 10 : ℝ) < 1 / π := by
    rw [lt_div_iff₀ pi_pos]; nlinarith [pi_lt_d2]
  have ev := h.eventually (lt_mem_nhds hπ)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ev
  have hc := Nat.le_ceil (∑ p ∈ S, (2 * p : ℝ))
  have hz := Nat.cast_nonneg (α := ℝ) ⌈∑ p ∈ S, (2 * p : ℝ)⌉₊
  have hy := Nat.cast_nonneg (α := ℝ) n0
  set N : ℕ := n0 + 1 + ⌈∑ p ∈ S, (2 * p : ℝ)⌉₊
  have hN : (N : ℝ) = n0 + 1 + ⌈∑ p ∈ S, (2 * p : ℝ)⌉₊ := by simp [N]
  have h4 := hC N (by linarith)
  set n := OMA.S_oeis_a120427.C N
  have ha : OMA.S_oeis_a120427.a n ≤ N := Nat.sInf_le (show n ≤ OMA.S_oeis_a120427.C N from le_rfl)
  have hn : n0 ≤ n := by exact_mod_cast (by linarith : (n0 : ℝ) ≤ n)
  have h5 := hn0 n hn
  have ha' : (OMA.S_oeis_a120427.a n : ℝ) ≤ N := by exact_mod_cast ha
  have hnpos : (0 : ℝ) < n := by linarith
  rw [lt_div_iff₀ hnpos] at h5
  linarith
