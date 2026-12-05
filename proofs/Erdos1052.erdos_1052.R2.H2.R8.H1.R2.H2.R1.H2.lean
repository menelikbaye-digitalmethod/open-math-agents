import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1

/-!
A uniform denominator bound for a positive rational product of bounded length.
Independent proof using natural-number inequalities and multiset induction.
Released under Apache-2.0.
-/

open scoped BigOperators

private def shiftedProd (s : Multiset ℕ) : ℕ :=
  (s.map (fun d => 1 + d)).prod

@[simp] private theorem shiftedProd_zero : shiftedProd 0 = 1 := by
  simp [shiftedProd]

@[simp] private theorem shiftedProd_cons (d : ℕ) (s : Multiset ℕ) :
    shiftedProd (d ::ₘ s) = (1 + d) * shiftedProd s := by
  simp [shiftedProd]

private def gap : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * gap n + 1

private theorem prod_bounds (s : Multiset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    0 < s.prod ∧ s.prod ≤ shiftedProd s ∧
      (s ≠ 0 → s.prod < shiftedProd s) := by
  revert hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    intro hs
    have hd := hs d (Multiset.mem_cons_self _ _)
    obtain ⟨hp, hle, _⟩ := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    have hlt : d * s.prod < (1 + d) * shiftedProd s := calc
      d * s.prod < (1 + d) * s.prod :=
        Nat.mul_lt_mul_of_pos_right (by omega) hp
      _ ≤ (1 + d) * shiftedProd s := Nat.mul_le_mul_left _ hle
    rw [Multiset.prod_cons, shiftedProd_cons]
    exact ⟨Nat.mul_pos hd hp, hlt.le, fun _ => hlt⟩

-- gap k = 2^k - 1. Keeping the recurrence avoids subtraction.
private theorem prod_upper (M k : ℕ) (s : Multiset ℕ)
    (hM : 0 < M) (hc : s.card ≤ k) (hs : ∀ d ∈ s, M ≤ d) :
    M * shiftedProd s ≤ (M + gap k) * s.prod := by
  induction k generalizing s with
  | zero =>
    have hz : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst s
    simp [gap]
  | succ k ih =>
    by_cases hz : s = 0
    · subst s
      simp only [shiftedProd_zero, Multiset.prod_zero, Nat.mul_one]
      omega
    obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hd
    have hdM := hs d (Multiset.mem_cons_self _ _)
    have ht : t.card ≤ k := by
      rw [Multiset.card_cons] at hc
      omega
    have hrec := ih t ht (fun e he => hs e (Multiset.mem_cons_of_mem he))
    have hd1 : 1 ≤ d := by omega
    have hg : gap k ≤ d * gap k := by
      simpa using Nat.mul_le_mul_right (gap k) hd1
    have hcoef : (1 + d) * (M + gap k) ≤ (M + gap (k + 1)) * d := by
      change (1 + d) * (M + gap k) ≤ (M + (2 * gap k + 1)) * d
      calc
        (1 + d) * (M + gap k) = d * (M + gap k) + (M + gap k) := by ring
        _ ≤ d * (M + gap k) + (d + d * gap k) :=
          Nat.add_le_add_left (Nat.add_le_add hdM hg) _
        _ = (M + (2 * gap k + 1)) * d := by ring
    rw [shiftedProd_cons, Multiset.prod_cons]
    calc
      M * ((1 + d) * shiftedProd t) = (1 + d) * (M * shiftedProd t) := by ring
      _ ≤ (1 + d) * ((M + gap k) * t.prod) := Nat.mul_le_mul_left _ hrec
      _ = ((1 + d) * (M + gap k)) * t.prod := by ring
      _ ≤ ((M + gap (k + 1)) * d) * t.prod := Nat.mul_le_mul_right _ hcoef
      _ = (M + gap (k + 1)) * (d * t.prod) := by ring

-- Uniformity in all numerators U ≤ N and all V permits induction after
-- removing a small denominator, with no finite-choice or sorting lemma.
private theorem uniform_bound (k : ℕ) :
    ∀ N : ℕ, ∃ B : ℕ, ∀ (U V : ℕ) (s : Multiset ℕ),
      0 < U → U ≤ N → s.card ≤ k → (∀ d ∈ s, 0 < d) →
      U * shiftedProd s = V * s.prod → ∀ d ∈ s, d ≤ B := by
  induction k with
  | zero =>
    intro N
    refine ⟨0, ?_⟩
    intro U V s hU hUN hc hs hE d hd
    have hz : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst s
    simp at hd
  | succ k ih =>
    intro N
    let M := N * gap (k + 1) + 1
    obtain ⟨B, hB⟩ := ih (N * (M + 1))
    refine ⟨max M B, ?_⟩
    intro U V s hU hUN hc hs hE d hd
    have hz : s ≠ 0 := by
      intro h
      subst s
      simp at hd
    obtain ⟨hp, _, hstrict⟩ := prod_bounds s hs
    have hUV : U < V := by
      by_contra h
      have hle : V ≤ U := by omega
      have h1 := Nat.mul_lt_mul_of_pos_left (hstrict hz) hU
      have h2 := Nat.mul_le_mul_right s.prod hle
      omega
    have hsmall : ∃ e ∈ s, e ≤ M := by
      by_contra hnone
      have hall : ∀ e ∈ s, M ≤ e := by
        intro e he
        by_contra h
        exact hnone ⟨e, he, by omega⟩
      have hM : 0 < M := by dsimp [M]; omega
      have hupp := prod_upper M (k + 1) s hM hc hall
      have hmul : (M * V) * s.prod ≤ (U * (M + gap (k + 1))) * s.prod := calc
        (M * V) * s.prod = M * (V * s.prod) := by ring
        _ = M * (U * shiftedProd s) := by rw [hE]
        _ = U * (M * shiftedProd s) := by ring
        _ ≤ U * ((M + gap (k + 1)) * s.prod) := Nat.mul_le_mul_left _ hupp
        _ = (U * (M + gap (k + 1))) * s.prod := by ring
      have hg := Nat.mul_le_mul_right (gap (k + 1)) hUN
      have hglt : U * gap (k + 1) < M := by dsimp [M]; omega
      have hcoef : U * (M + gap (k + 1)) < M * V := calc
        U * (M + gap (k + 1)) = M * U + U * gap (k + 1) := by ring
        _ < M * U + M := Nat.add_lt_add_left hglt _
        _ = M * (U + 1) := by ring
        _ ≤ M * V := Nat.mul_le_mul_left _ (by omega)
      exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right hcoef hp)
    obtain ⟨e, heS, heM⟩ := hsmall
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem heS
    have ht : t.card ≤ k := by
      rw [Multiset.card_cons] at hc
      omega
    have hnewU : 0 < U * (1 + e) := Nat.mul_pos hU (by omega)
    have hnewBound : U * (1 + e) ≤ N * (M + 1) :=
      Nat.mul_le_mul hUN (by omega)
    have hnewE : (U * (1 + e)) * shiftedProd t = (V * e) * t.prod := by
      rw [shiftedProd_cons, Multiset.prod_cons] at hE
      simpa only [Nat.mul_assoc] using hE
    rcases Multiset.mem_cons.mp hd with rfl | hdt
    · exact le_trans heM (le_max_left _ _)
    · exact le_trans (hB _ _ t hnewU hnewBound ht
        (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) hnewE d hdt)
        (le_max_right _ _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1.H2 := by
  intro U V k hU _hV
  obtain ⟨B, hB⟩ := uniform_bound (k + 1) U
  refine ⟨B, ?_⟩
  intro x S hx hS hc hE q hq
  let s : Multiset ℕ := x ::ₘ S.val
  have hcard : s.card ≤ k + 1 := by
    change (x ::ₘ S.val).card ≤ k + 1
    rw [Multiset.card_cons]
    change S.card + 1 ≤ k + 1
    omega
  have hpos : ∀ d ∈ s, 0 < d := by
    intro d hd
    change d ∈ x ::ₘ S.val at hd
    rcases Multiset.mem_cons.mp hd with rfl | hd
    · exact hx
    · exact hS d (show d ∈ S from hd)
  have hP : S.val.prod = ∏ p ∈ S, p := Finset.prod_val S
  have hQ : shiftedProd S.val = ∏ p ∈ S, (1 + p) := rfl
  have hEq : U * shiftedProd s = V * s.prod := by
    change U * shiftedProd (x ::ₘ S.val) = V * (x ::ₘ S.val).prod
    rw [shiftedProd_cons, Multiset.prod_cons, hP, hQ]
    calc
      U * ((1 + x) * (∏ p ∈ S, (1 + p))) = ((x + 1) * U) * (∏ p ∈ S, (1 + p)) := by ring
      _ = (V * x) * (∏ p ∈ S, p) := hE
      _ = V * (x * (∏ p ∈ S, p)) := by ring
  have hqs : q ∈ s := Multiset.mem_cons_of_mem (show q ∈ S.val from hq)
  exact hB U V s hU le_rfl hcard hpos hEq q hqs
