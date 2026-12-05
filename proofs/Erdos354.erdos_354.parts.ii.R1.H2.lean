import OMAReductions.R_Erdos354_erdos_354_parts_ii_R1

/-
Simplified derivative of the Lean proof by Kenta Kitamura (Apache-2.0):
https://github.com/KitaKen1/erdos-354-part-ii/blob/5536b1874d734cfaac522a379722b8cd828dd343/lean/Erdos354PartIIFC.lean
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Changes: consolidated Fibonacci/floor lemmas, interval extension, and parity splitting into a tighter proof.
-/

open Finset Filter
open scoped Topology goldenRatio

namespace Erdos354PartIIProof

def Rep (a : ℕ → ℤ) (s : Set ℕ) (z : ℤ) : Prop :=
  ∃ t : Finset ℕ, (∀ i ∈ t, i ∈ s) ∧ ∑ i ∈ t, a i = z

lemma extend_interval (a : ℕ → ℤ) (c : Set ℕ) (b : ℕ → ℕ)
    (hb : Function.Injective b) (hbc : ∀ n, b n ∉ c) (L D : ℤ)
    (hinit : ∀ z, L ≤ z → z ≤ L + D → Rep a c z)
    (hgap : ∀ n, a (b n) ≤ D + 1 + ∑ j ∈ range n, a (b j)) :
    ∀ n z, L ≤ z → z ≤ L + D + ∑ j ∈ range n, a (b j) → Rep a (c ∪ b '' Set.Iio n) z := by
  classical
  intro n; induction n with
  | zero => intro z hz hz'; simpa using hinit z hz (by simpa using hz')
  | succ n ih =>
    intro z hz hz'
    have hsub : c ∪ b '' Set.Iio n ⊆ c ∪ b '' Set.Iio (n + 1) :=
      Set.union_subset_union_right _ (Set.image_mono fun j hj => by simp only [Set.mem_Iio] at *; omega)
    by_cases hold : z ≤ L + D + ∑ j ∈ range n, a (b j)
    · obtain ⟨u, hu, rfl⟩ := ih z hz hold
      exact ⟨u, fun i hi => hsub (hu i hi), rfl⟩
    · rw [sum_range_succ] at hz'
      obtain ⟨u, hu, hsum⟩ := ih (z - a (b n)) (by have := hgap n; omega) (by omega)
      have hn : b n ∉ u := fun hn => (hu _ hn).elim (hbc n) fun ⟨j, hj, heq⟩ => by
        have := hb heq; simp only [Set.mem_Iio] at hj; omega
      refine ⟨insert (b n) u, fun i hi => (mem_insert.1 hi).elim (fun h => h ▸ Or.inr ⟨n, by simp, rfl⟩)
        (fun hi => hsub (hu i hi)), by rw [sum_insert hn, hsum]; omega⟩

lemma intervals_of_carries (a : ℕ → ℤ)
    (h : ∀ N, ∃ n ≥ N, a (n + 2) = a n + a (n + 1) + 1) :
    ∀ D : ℕ, ∃ K : ℕ, ∃ L : ℤ, ∀ z : ℤ, L ≤ z → z ≤ L + D →
      ∃ t : Finset ℕ, t ⊆ range K ∧ ∑ i ∈ t, a i = z := by
  classical
  intro D; induction D with
  | zero => exact ⟨0, 0, fun z h1 h2 => ⟨∅, by simp, by simp; omega⟩⟩
  | succ D ih =>
    obtain ⟨K, L, ih⟩ := ih; obtain ⟨n, hn, heq⟩ := h K
    refine ⟨n + 3, L + a n + a (n + 1), fun z hz hz' => ?_⟩
    by_cases hold : z ≤ L + a n + a (n + 1) + D
    · obtain ⟨t, ht, hsum⟩ := ih (z - a n - a (n + 1)) (by omega) (by omega)
      have hnt : ∀ m ≥ K, m ∉ t := fun m hm hmt => by have := mem_range.1 (ht hmt); omega
      refine ⟨insert n (insert (n + 1) t), fun i hi => ?_, by
        rw [sum_insert (by simp [hnt n hn]), sum_insert (hnt (n + 1) (by omega)), hsum]; omega⟩
      simp only [mem_insert, mem_range] at hi ⊢
      rcases hi with rfl | rfl | hi
      · omega
      · omega
      · have := mem_range.1 (ht hi); omega
    · obtain ⟨t, ht, hsum⟩ := ih (z - a (n + 2)) (by omega) (by omega)
      have hnot : n + 2 ∉ t := fun hi => by have := mem_range.1 (ht hi); omega
      refine ⟨insert (n + 2) t, fun i hi => (mem_insert.1 hi).elim (fun h => h ▸ by simp)
        (fun hi => mem_range.2 (by have := mem_range.1 (ht hi); omega)), by rw [sum_insert hnot, hsum]; omega⟩

lemma bounded_fib_zero (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n < 1)
    (hr : ∀ n, f (n + 2) = f n + f (n + 1)) : ∀ n, f n = 0 := by
  have hsec (g : ℕ → ℝ) (g0 : ∀ n, 0 ≤ g n) (g1 : ∀ n, g n < 1) (gr : ∀ n, g (n + 2) = g n + g (n + 1)) : g 1 = 0 := by
    have hm : Monotone fun n => g (n + 1) := monotone_nat_of_le_succ fun n => by linarith [gr n, g0 n]
    have hl : ∀ n : ℕ, (n : ℝ) * g 1 ≤ g (n + 2) := fun n => by
      induction n with
      | zero => simpa using g0 2
      | succ n ih => have := hm (Nat.zero_le n); have := gr (n + 1); push_cast; linarith
    refine le_antisymm (by_contra fun hp => ?_) (g0 1)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / g 1)
    linarith [(div_lt_iff₀ (lt_of_not_ge hp)).1 hn, hl n, g1 (n + 2)]
  have hs (n : ℕ) : f (n + 1) = 0 := hsec (fun j => f (n + j)) (fun _ => h0 _) (fun _ => h1 _)
    fun j => by simpa [Nat.add_assoc] using hr (n + j)
  rintro (_ | n)
  · linarith [hr 0, hs 0, hs 1]
  · exact hs n

noncomputable def gFloor (u : ℝ) (n : ℕ) : ℤ := ⌊u * φ ^ n⌋

lemma real_rec (u : ℝ) (n : ℕ) : u * φ ^ (n + 2) = u * φ ^ n + u * φ ^ (n + 1) := by
  rw [pow_add, Real.goldenRatio_sq, pow_succ]; ring

lemma late_carries (u : ℝ) (hu : 0 < u) (N : ℕ) :
    ∃ n ≥ N, gFloor u (n + 2) = gFloor u n + gFloor u (n + 1) + 1 := by
  by_contra! h
  have hr (n : ℕ) (hn : N ≤ n) : gFloor u (n + 2) = gFloor u n + gFloor u (n + 1) := by
    have := real_rec u n
    have := Int.floor_le (u * φ ^ n); have := Int.floor_le (u * φ ^ (n + 1)); have := Int.floor_le (u * φ ^ (n + 2))
    have := Int.lt_floor_add_one (u * φ ^ n); have := Int.lt_floor_add_one (u * φ ^ (n + 1)); have := Int.lt_floor_add_one (u * φ ^ (n + 2))
    have hl : gFloor u n + gFloor u (n + 1) < gFloor u (n + 2) + 1 := by
      unfold gFloor; exact_mod_cast (show (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ < (⌊u * φ ^ (n + 2)⌋ : ℝ) + 1 by linarith)
    have hu' : gFloor u (n + 2) < gFloor u n + gFloor u (n + 1) + 2 := by
      unfold gFloor; exact_mod_cast (show (⌊u * φ ^ (n + 2)⌋ : ℝ) < (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ + 2 by linarith)
    have := h n hn; omega
  have hz := bounded_fib_zero (fun j => u * φ ^ (N + j) - gFloor u (N + j))
    (fun _ => sub_nonneg.2 (Int.floor_le _)) (fun _ => Int.fract_lt_one _)
    (fun j => by
      have hreal := real_rec u (N + j)
      have hc : (gFloor u (N + j + 2) : ℝ) = gFloor u (N + j) + gFloor u (N + j + 1) := by exact_mod_cast hr (N + j) (by omega)
      simp only [← Nat.add_assoc]; linarith)
  have h0 : u * φ ^ N = gFloor u N := by simpa using sub_eq_zero.1 (hz 0)
  have h1 : u * φ ^ (N + 1) = gFloor u (N + 1) := sub_eq_zero.1 (hz 1)
  refine Real.goldenRatio_irrational.ne_rational (gFloor u (N + 1)) (gFloor u N) <|
    (eq_div_iff (by rw [← h0]; positivity)).2 ?_
  rw [← h0, ← h1, pow_succ]; ring

lemma floor_tail (u : ℝ) (hu : 0 < u) :
    ∃ K : ℕ, ∀ n ≥ K, 1 ≤ gFloor u n ∧ gFloor u (n + 1) ≤ 2 * gFloor u n := by
  have ht : Tendsto (fun n : ℕ => u * φ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).const_mul_atTop hu
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((ht.eventually_ge_atTop 1).and (ht.eventually_ge_atTop (2 / (2 - φ))))
  refine ⟨K, fun n hn => ⟨Int.le_floor.2 (by simpa using (hK n hn).1), ?_⟩⟩
  have hmul : 2 ≤ u * φ ^ n * (2 - φ) := (div_le_iff₀ (sub_pos.2 Real.goldenRatio_lt_two)).1 (hK n hn).2
  have := Int.lt_floor_add_one (u * φ ^ n)
  have hnxt := Int.floor_le (u * φ ^ (n + 1))
  rw [pow_succ] at hnxt
  have hh : (gFloor u (n + 1) : ℝ) ≤ 2 * gFloor u n := by unfold gFloor; rw [pow_succ]; nlinarith
  exact_mod_cast hh

end Erdos354PartIIProof

open Erdos354PartIIProof in
theorem OMA.solution : OMA.R_Erdos354_erdos_354_parts_ii_R1.H2 := by
  classical
  let γ : ℝ := Real.sqrt φ
  have hγsq : γ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
  have hγ1 : 1 < γ := (Real.lt_sqrt (by norm_num)).2 (by simpa using Real.one_lt_goldenRatio)
  have hγ2 : γ < 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.goldenRatio_lt_two])
  refine ⟨γ, hγ1, hγ2, fun u β hu _ _ => ?_⟩
  have hev (n : ℕ) : ⌊γ ^ (2 * n) * u⌋ = gFloor u n := by rw [pow_mul, hγsq, mul_comm]; rfl
  have hodd (n : ℕ) : ⌊γ ^ (2 * n + 1) * u⌋ = gFloor (u * γ) n := by
    unfold gFloor; congr 1; rw [pow_add, pow_mul, hγsq, pow_one]; ring
  obtain ⟨K, hK⟩ := floor_tail (u * γ) (mul_pos hu (zero_lt_one.trans hγ1))
  let b (n : ℕ) : ℕ := 2 * (K + n) + 1
  let a (n : ℕ) : ℤ := ⌊γ ^ n * u⌋
  let c : Set ℕ := {n | n % 2 = 0}
  let D : ℕ := (gFloor (u * γ) K).toNat
  have hD : (D : ℤ) = gFloor (u * γ) K := Int.toNat_of_nonneg (by linarith [(hK K le_rfl).1])
  have hpos (n : ℕ) : 1 ≤ a (b n) := by simpa [a, b, hodd] using (hK (K + n) (by omega)).1
  have hgap : ∀ n, a (b n) ≤ (D : ℤ) + 1 + ∑ j ∈ range n, a (b j) := by
    have hdef : ∀ n, gFloor (u * γ) (K + n) ≤ gFloor (u * γ) K + ∑ j ∈ range n, gFloor (u * γ) (K + j) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ]; have := (hK (K + n) (by omega)).2; rw [Nat.add_assoc] at this; omega
    intro n; simpa [a, b, hodd, hD] using (by have := hdef n; omega : gFloor (u * γ) (K + n) ≤ gFloor (u * γ) K + 1 + ∑ j ∈ range n, gFloor (u * γ) (K + j))
  obtain ⟨_, L, hL⟩ := intervals_of_carries (gFloor u) (late_carries u hu) D
  have hinit (z : ℤ) (h1 : L ≤ z) (h2 : z ≤ L + D) : Rep a c z := by
    obtain ⟨t, _, ht⟩ := hL z h1 h2
    refine ⟨t.image (2 * ·), fun i hi => by obtain ⟨_, _, rfl⟩ := mem_image.1 hi; simp [c], ?_⟩
    rw [sum_image fun _ _ _ _ h => by omega]
    simpa [a, hev] using ht
  have hfl (i : ℕ) : ((⌊γ ^ i * u⌋₊ : ℕ) : ℤ) = a i := by
    have hnn : 0 ≤ γ ^ i * u := mul_nonneg (pow_nonneg (zero_lt_one.trans hγ1).le i) hu.le
    change ((⌊γ ^ i * u⌋₊ : ℕ) : ℤ) = ⌊γ ^ i * u⌋
    symm
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hnn, by exact_mod_cast Nat.lt_floor_add_one (γ ^ i * u)⟩
  refine ⟨L.toNat, fun k hk => ?_⟩
  have hzk : L ≤ (k : ℤ) := by omega
  obtain ⟨n, hn⟩ := exists_nat_ge ((k : ℤ) - L)
  have hsum : (n : ℤ) ≤ ∑ j ∈ range n, a (b j) := by simpa using sum_le_sum fun j (_ : j ∈ range n) => hpos j
  obtain ⟨t, _, ht⟩ := extend_interval a c b (fun _ _ h => by dsimp [b] at h; omega) (fun _ => by simp [b, c])
    L D hinit hgap n (k : ℤ) hzk (by omega)
  refine ⟨t, ∅, ?_⟩
  simp only [sum_empty, add_zero]
  have hcast : ((∑ i ∈ t, ⌊γ ^ i * u⌋₊ : ℕ) : ℤ) = (k : ℤ) := by
    rw [Nat.cast_sum]
    simpa only [hfl] using ht
  exact_mod_cast hcast.symm
