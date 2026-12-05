import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1

/-!
# Forced simple primes in the repeated-17 branch with 43 and 61

The binary exponent is at least 68. After the seven old simple primes, the
next three are 67, 103 and 127. The next one is 271 or 487, and in the latter
case 577 also divides the number.

For each excluded configuration the proof bounds the weights along the
successor chains and separately bounds the product at their first primes.
Each of the five finite tables below gives a rational upper bound strictly
less than 2. The chain bound and factor-balance lemmas come from @adammcarter's
ancestor reduction. We use Jiho Lee's geometric estimates for the 17-component
and @Asynonymous's split according to 43, 61 and 67.
-/

/- Arithmetic rejections for the least simple odd divisor of a successor. -/

namespace OMA.Z17Weight

section

variable {block : {f : List ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool //
  ∀ Y D M c p, f Y D M c p =
    (decide (p ≤ 1) || (p == 2) || (p == 17) || Y.contains p ||
      Y.any (fun y => (p + 1) % y == 0) ||
      ([(3,11), (7,13), (11,43), (31,61)] : List (ℕ × ℕ)).any
        (fun t => (p + 1) % t.1 == 0 && p != t.2) ||
      ((p + 1) % (c * c) == 0) ||
      D.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) ||
      M.any (fun r => decide (r < c) && (p + 1) % r == 0))}}

theorem not_blocked {P : Finset ℕ} {Y D M : List ℕ} {c p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h17 : 17 ∉ P)
    (hclosure : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ q ∈ P, r ∣ q + 1 → r ∈ P)
    (hunique : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ q ∈ P, ∀ s ∈ P,
      r ∣ q + 1 → r ∣ s + 1 → q = s)
    (hsquare : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ q ∈ P, ¬ r * r ∣ q + 1)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P)
    (hY : ∀ y ∈ Y, y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∉ P)
    (hM : ∀ r ∈ M, r.Prime ∧ r ≠ 2 ∧ r ≠ 17)
    (hp : p ∈ P) (hc : c ∈ P)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({17} : Finset ℕ) → r ∣ p + 1 → c ≤ r) :
    block.1 Y D M c p = false := by
  have no_collision (r s : ℕ) (hrs : (r, s) ∈
      ([(3,11), (7,13), (11,43), (31,61)] : List (ℕ × ℕ))) (hd : r ∣ p + 1) : p = s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrs
    rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hunique 3 (by decide) (by decide) (by decide) p hp 11 h11 hd (by decide)
    · exact hunique 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)
    · exact hunique 11 (by decide) (by decide) (by decide) p hp 43 h43 hd (by decide)
    · exact hunique 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
  apply Bool.eq_false_iff.mpr
  intro h
  rw [block.2] at h
  simp only [Bool.or_eq_true, or_assoc, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem,
    List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with h | h | h | h | ⟨y, hy, hd⟩ | ⟨⟨r,s⟩, hrs, hd, hne⟩ | hd |
      ⟨d, _, h1, hlt, hd⟩ | ⟨r, hr, hlt, hd⟩
  · exact (by have := (hP p hp).1.two_le; omega)
  · exact (hP p hp).2 h
  · exact h17 (h ▸ hp)
  · exact (hY p h).2.2.2 hp
  · obtain ⟨hyp, h2, hn17, hyP⟩ := hY y hy
    exact hyP (hclosure y hyp h2 hn17 p hp (Nat.dvd_of_mod_eq_zero hd))
  · exact hne (no_collision r s hrs (Nat.dvd_of_mod_eq_zero hd))
  · exact hsquare c (hP _ hc).1 (hP _ hc).2 (fun e => h17 (e ▸ hc)) p hp
      (Nat.dvd_of_mod_eq_zero hd)
  · obtain h | h := (Nat.dvd_prime (hP _ hp).1).mp (Nat.dvd_of_mod_eq_zero hd) <;> omega
  · obtain ⟨hrp, hr2, hr17⟩ := hM r hr
    exact (Nat.not_lt_of_le (hmin r hrp hr2 (by simpa using hr17) (Nat.dvd_of_mod_eq_zero hd))) hlt

end
end OMA.Z17Weight

/- Soundness of finite upper bounds on supplier-chain weights. -/

namespace OMA.Z17Weight

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_anti)

private theorem nat_ratio {a b u v : ℕ} (hb : 0 < b) (hv : 0 < v)
    (h : a * v ≤ u * b) : (a : ℚ) / b ≤ (u : ℚ) / v :=
  (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hv)).mpr (by exact_mod_cast h)

private theorem vertex_ratio {c : ℕ} (hc : 0 < c) :
    1 + 1 / (c : ℚ) = ((c + 1 : ℕ) : ℚ) / c := by
  push_cast
  field_simp

private theorem default_ratio {c : ℕ} (hc : 2 ≤ c) :
    ((c + 1 : ℕ) : ℚ) / (c - 1 : ℕ) = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

private theorem edge_ratio {c u v w : ℕ} (hc : 0 < c) (hv : 0 < v)
    (hw : 10000000000 * (c + 1) * u ≤ w * c * v) :
    (1 + 1 / (c : ℚ)) * ((u : ℚ) / v) ≤ (w : ℚ) / 10000000000 := by
  rw [vertex_ratio hc, div_mul_div_comm, div_le_div_iff₀
    (mul_pos (by exact_mod_cast hc) (by exact_mod_cast hv)) (by norm_num)]
  exact_mod_cast (show (c+1) * u * 10000000000 ≤ w * (c * v) by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hw)

/-- Tabulated weights satisfy the vertex and edge premises of the chain
bound. Each row contains its key, the weight numerator and a multiplier
cutoff. A row with key `c` uses finite exclusions for the small multipliers
and the decreasing default weight for every supplier beyond its cutoff. -/
theorem table_bounds {P : Finset ℕ} (T : List (ℕ × ℕ × ℕ)) (bad : ℕ → ℕ → Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsafe : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ s : ℕ, s.Prime → s ≠ 2 → s ∉ ({17} : Finset ℕ) → s ∣ p + 1 → c ≤ s) →
      bad c p = false)
    (frac : ℕ → ℕ × ℕ)
    (hfrac : ∀ x, frac x = match T.find? (fun r => r.1 == x) with
      | some r => (r.2.1, 10000000000)
      | none => (x + 1, x - 1))
    (rows : ∀ r ∈ T, 2 ≤ r.1 ∧ 3 ≤ r.1 * r.2.2 ∧
      10000000000 * (r.1 + 1) ≤ r.2.1 * r.1 ∧
      r.2.1 * (r.1 - 1) ≤ 10000000000 * (r.1 + 1) ∧
      10000000000 * (r.1 + 1) * (r.1 * r.2.2) ≤ r.2.1 * r.1 * (r.1 * r.2.2 - 2))
    (near : ∀ r ∈ T, ∀ d ∈ List.range r.2.2,
      bad r.1 (r.1 * d - 1) = true ∨
      10000000000 * (r.1 + 1) * (frac (r.1 * d - 1)).1 ≤
        r.2.1 * r.1 * (frac (r.1 * d - 1)).2) :
    let β (p : ℕ) : ℚ := (frac p).1 / (frac p).2
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ s : ℕ, s.Prime → s ≠ 2 → s ∉ ({17} : Finset ℕ) → s ∣ p + 1 → c ≤ s) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
  let β (p : ℕ) : ℚ := (frac p).1 / (frac p).2
  have row {p : ℕ} {r : ℕ × ℕ × ℕ} (hr : T.find? (fun t => t.1 == p) = some r) :
      r ∈ T ∧ r.1 = p := by
    obtain ⟨hit, a, b, eq, _⟩ := List.find?_eq_some_iff_append.mp hr
    exact ⟨eq ▸ (by simp), by simpa using hit⟩
  have fallback {p : ℕ} (hp : 2 ≤ p) (h : T.find? (fun t => t.1 == p) = none) :
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    simpa only [β, hfrac p, h] using default_ratio hp
  have positive {p : ℕ} (hp : 2 ≤ p) : 0 < (frac p).2 := by
    rw [hfrac p]
    split <;> simp <;> omega
  have vertices (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hp2 := (hP p hp).1.two_le
    cases hlookup : T.find? (fun t => t.1 == p) with
    | none =>
      rw [fallback hp2 hlookup]
      exact ⟨one_add_le_B hp2, le_rfl⟩
    | some r =>
      obtain ⟨hr, key⟩ := row hlookup
      obtain ⟨_, _, hlo, hup, _⟩ := rows r hr
      rw [key] at hlo hup
      have heq : β p = (r.2.1 : ℚ) / 10000000000 := by simp only [β, hfrac p, hlookup]; norm_num
      rw [heq, vertex_ratio (by omega : 0 < p), ← default_ratio hp2]
      exact ⟨nat_ratio (by omega) (by decide) (by simpa only [Nat.mul_comm] using hlo),
        nat_ratio (by decide) (by omega) (by simpa only [Nat.mul_comm] using hup)⟩
  refine ⟨vertices, ?_⟩
  intro p hp c hc hcp hmin hstrict
  change (1 + 1 / (c : ℚ)) * β p ≤ β c
  change β c ≠ _ at hstrict
  have hc2 := (hP c hc).1.two_le
  cases hlookup : T.find? (fun t => t.1 == c) with
  | none => exact (hstrict (fallback hc2 hlookup)).elim
  | some r =>
    obtain ⟨hr, key⟩ := row hlookup
    obtain ⟨_, hcut, _, _, hfar⟩ := rows r hr
    rw [key] at hcut hfar
    have hrβ : β c = (r.2.1 : ℚ) / 10000000000 := by simp only [β, hfrac c, hlookup]; norm_num
    rw [hrβ]
    obtain ⟨d, hd⟩ := hcp
    by_cases hdsmall : d < r.2.2
    · have hn := near r hr d (List.mem_range.mpr hdsmall)
      rw [key, ← hd, Nat.add_sub_cancel] at hn
      rcases hn with excluded | weight
      · rw [hsafe p hp c hc ⟨d, hd⟩ hmin] at excluded
        contradiction
      · exact edge_ratio (by omega) (positive (hP p hp).1.two_le) weight
    · have hmul := Nat.mul_le_mul_left c (Nat.le_of_not_lt hdsmall)
      have hfloor : 2 ≤ c * r.2.2 - 1 := by omega
      have hbound : c * r.2.2 - 1 ≤ p := by omega
      have hfar' := edge_ratio (by omega : 0 < c) (by omega : 0 < c * r.2.2 - 2) hfar
      have hident : ((c * r.2.2 : ℕ) : ℚ) / (c * r.2.2 - 2 : ℕ) =
          (((c * r.2.2 - 1 : ℕ) : ℚ) + 1) / (((c * r.2.2 - 1 : ℕ) : ℚ) - 1) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ c * r.2.2), Nat.cast_sub (by omega : 1 ≤ c * r.2.2)]
        ring_nf
      rw [hident] at hfar'
      exact (mul_le_mul_of_nonneg_left ((vertices p hp).2.trans (B_anti hfloor hbound))
        (by positivity)).trans hfar'

end OMA.Z17Weight

/- Products of chain weights over the prime leaves for the repeated prime 17. -/

namespace OMA.Z17Hand

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (fiber_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- Separate the twelve small prime leaves from the four geometric progressions
and the remaining two-dimensional tail. -/
theorem weighted_leaves {S : Finset ℕ} {β w : ℕ → ℚ}
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ q + 1 = 2 ^ k * 17 ^ j)
    (hprime : ∀ q ∈ S, q.Prime)
    (hw : ∀ q ∈ ({3,7,31,127,8191,67,271,1087,1114111,577,2311,78607} : Finset ℕ), 1 ≤ w q)
    (hsmall : ∀ q ∈ S, q ∈ ({3,7,31,127,8191,67,271,1087,1114111,577,2311,78607} : Finset ℕ) →
      β q ≤ w q) :
    ∏ q ∈ S, β q ≤ (∏ q ∈ ({3,7,31,127,8191,67,271,1087,1114111,577,2311,78607} : Finset ℕ), w q) *
      ((32768/32767) * (2^16*17/(2^16*17-2)) * (2^11*17^2/(2^11*17^2-2)) *
        (2^6*17^3/(2^6*17^3-2)) * (17^4/(17^4-3))) := by
  classical
  let A : Finset ℕ := {3,7,31,127,8191,67,271,1087,1114111,577,2311,78607}
  let F := S.filter (· ∈ A)
  let R := S.filter (· ∉ A)
  have subR : R ⊆ S := Finset.filter_subset _ _
  have subF : F ⊆ A := fun _ h => (Finset.mem_filter.mp h).2
  have boundF : ∏ q ∈ F, β q ≤ ∏ q ∈ A, w q :=
    (Finset.prod_le_prod (fun q h => (hβ q (Finset.mem_filter.mp h).1).1)
      (fun q h => hsmall q (Finset.mem_filter.mp h).1 (subF h))).trans
      (prod_subset_one_le subF (fun q h => (zero_le_one.trans (hw q (subF h)))) hw)
  have total : ∀ q : ℕ, ∃ k j : ℕ, q ∈ S → 1 ≤ k ∧ q+1 = 2^k * 17^j := by
    intro q
    by_cases hs : q ∈ S
    · obtain ⟨k,j,hq⟩ := hform q hs
      exact ⟨k,j,fun _ => hq⟩
    · exact ⟨0,0,fun h => (hs h).elim⟩
  choose k j hj using total
  let boundary (d : ℕ) := if d < 2 then 17 else if d = 2 then 12 else 7
  let val (d i : ℕ) := 2^i * 17^d - 1
  let divisors : List ℕ := [2,3,7,13,19,23,43,71,79,179,223]
  have checked : ∀ d : Fin 4, ∀ i : Fin 17, i.val < boundary d.val →
      val d i ∈ A ∨ val d i < 2 ∨
        divisors.any (fun f => decide (1 < f ∧ f < val d i ∧ val d i % f = 0)) = true := by
    decide +kernel
  have smalls : ∀ d : Fin 4, ∀ i : Fin 17, i.val < boundary d.val →
      2^i.val*17^d.val-1 ∈ A ∨ ¬ Nat.Prime (2^i.val*17^d.val-1) := by
    intro d i hi
    change val d i ∈ A ∨ ¬ (val d i).Prime
    rcases checked d i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (fun hp => (Nat.not_lt_of_ge hp.two_le) h)
    · right
      intro hp
      obtain ⟨f, _, htest⟩ := List.any_eq_true.mp h
      obtain ⟨hf, hlt, hmod⟩ := of_decide_eq_true htest
      have hf' := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod)
      omega
  let U (d : ℕ) := R.filter (fun q => d ≤ j q)
  let B (d : ℕ) := (U d).filter (fun q => j q = d)
  have subU (d : ℕ) : U d ⊆ R := Finset.filter_subset _ _
  have subB (d : ℕ) : B d ⊆ U d := Finset.filter_subset _ _
  have exponent (d : ℕ) (hd : d < 4) (q : ℕ) (hq : q ∈ B d) : boundary d ≤ k q := by
    by_contra! hlow
    have hu := subU d (subB d hq)
    have he := (hj q (subR hu)).2
    rw [(Finset.mem_filter.mp hq).2] at he
    have hi : k q < 17 := by
      have hmax : boundary d ≤ 17 := by unfold boundary; split_ifs <;> decide
      omega
    have hit := smalls ⟨d,hd⟩ ⟨k q,hi⟩ hlow
    change 2 ^ k q * 17 ^ d - 1 ∈ A ∨ ¬ Nat.Prime (2 ^ k q * 17 ^ d - 1) at hit
    rw [← he, Nat.add_sub_cancel] at hit
    exact hit.elim (Finset.mem_filter.mp hu).2 (fun hn => hn (hprime q (subR hu)))
  let scale (d : ℕ) := 2 ^ (boundary d - 1) * 17 ^ d
  have layer (d : ℕ) (hd : d < 4) (hscale : 3 ≤ scale d) :
      ∏ q ∈ B d, β q ≤ (scale d : ℚ) / ((scale d : ℚ) - 2) := by
    apply (Finset.prod_le_prod (fun q h => (hβ q (subR (subU d (subB d h)))).1)
      (fun q h => (hβ q (subR (subU d (subB d h)))).2)).trans
    apply fiber_bound hscale
    intro q hq
    have hv := exponent d hd q hq
    have hpos : 1 ≤ boundary d := by unfold boundary; split_ifs <;> decide
    have hsub : boundary d - 1 ≤ k q := by omega
    refine ⟨k q - (boundary d - 1), by omega, ?_⟩
    have he := (hj q (subR (subU d (subB d hq)))).2
    rw [(Finset.mem_filter.mp hq).2] at he
    simpa only [scale, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hsub] using he
  have last : ∏ q ∈ U 4, β q ≤ (17^4/(17^4-3)) := by
    apply (zleaf_box_bound (z := 17) (k0 := 1) (j0 := 4) (by decide) (by decide)
      (by decide) (by decide) (U 4) β (fun q h => hβ q (subR (subU 4 h))) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hk,he⟩ := hj q (subR (subU 4 hq))
    exact ⟨k q, j q, hk, (Finset.mem_filter.mp hq).2, he⟩
  have merge (d : ℕ) {x y : ℚ} (hx : ∏ q ∈ B d, β q ≤ x) (hy : ∏ q ∈ U (d+1), β q ≤ y) :
      ∏ q ∈ U d, β q ≤ x*y := by
    have eq : (U d).filter (fun q => ¬j q = d) = U (d + 1) := by
      ext q
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr, hle⟩, hne⟩
        exact ⟨hr, by omega⟩
      · rintro ⟨hr, hlt⟩
        exact ⟨⟨hr, by omega⟩, by omega⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (U d) (fun q => j q = d) β, eq]
    have nb : 0 ≤ ∏ q ∈ B d, β q :=
      Finset.prod_nonneg fun q h => (hβ q (subR (subU d (subB d h)))).1
    exact mul_le_mul hx hy (Finset.prod_nonneg fun q h => (hβ q (subR (subU _ h))).1) (nb.trans hx)
  have r3 := merge 3 (layer 3 (by decide) (by decide +kernel)) last
  have r2 := merge 2 (layer 2 (by decide) (by decide +kernel)) r3
  have r1 := merge 1 (layer 1 (by decide) (by decide +kernel)) r2
  have r0 := merge 0 (layer 0 (by decide) (by decide +kernel)) r1
  have u0 : U 0 = R := by ext; simp [U]
  rw [u0] at r0
  have reduced : ∏ q ∈ R, β q ≤ (32768/32767) * (2^16*17/(2^16*17-2)) *
      (2^11*17^2/(2^11*17^2-2)) * (2^6*17^3/(2^6*17^3-2)) * (17^4/(17^4-3)) := by
    apply r0.trans
    norm_num [scale, boundary]
  have eq : (∏ q ∈ F, β q) * ∏ q ∈ R, β q = ∏ q ∈ S, β q :=
    Finset.prod_filter_mul_prod_filter_not S (· ∈ A) β
  rw [← eq]
  exact mul_le_mul boundF reduced (Finset.prod_nonneg fun q h => (hβ q (subR h)).1)
    (Finset.prod_nonneg fun q h => zero_le_one.trans (hw q h))

end OMA.Z17Hand
namespace OMA.Z17Weight

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The three forced primes after the seven-prime core, followed by two alternatives. -/
theorem forced_prime_divisors {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : 17 ∉ P) (h5 : 5 ∉ P)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P)
    (hm : 64 ≤ m) (he : 32 ≤ e)
    (E : (2^m+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(m+1)*17^e*∏ p ∈ P, p) :
    67 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P ∧ (271 ∈ P ∨ (487 ∈ P ∧ 577 ∈ P)) := by
  let block (Y D M : List ℕ) (c p : ℕ) :=
    (decide (p ≤ 1) || (p == 2) || (p == 17) || Y.contains p ||
      Y.any (fun y => (p + 1) % y == 0) ||
      ([(3,11), (7,13), (11,43), (31,61)] : List (ℕ × ℕ)).any
        (fun t => (p + 1) % t.1 == 0 && p != t.2) ||
      ((p + 1) % (c * c) == 0) ||
      D.any (fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) ||
      M.any (fun r => decide (r < c) && (p + 1) % r == 0))
  let frac (T : List (ℕ × ℕ × ℕ)) (p : ℕ) : ℕ × ℕ :=
    match T.find? (fun r => r.1 == p) with
    | some r => (r.2.1,10000000000)
    | none => (p+1,p-1)
  let β (T : List (ℕ × ℕ × ℕ)) (p : ℕ) : ℚ := (frac T p).1 / (frac T p).2
  let w (T : List (ℕ × ℕ × ℕ)) (Y : List ℕ) (p : ℕ) : ℚ :=
    if p ∈ Y then 1 else β T p
  let small : Finset ℕ := {3,7,31,127,8191,67,271,1087,1114111,577,2311,78607}
  let tail : ℚ := (32768/32767) * (2^16*17/(2^16*17-2)) * (2^11*17^2/(2^11*17^2-2)) *
        (2^6*17^3/(2^6*17^3-2)) * (17^4/(17^4-3))
  have h17 : Nat.Prime 17 := by decide
  have outside {r : ℕ} (h : r ≠ 17) : r ∉ ({17} : Finset ℕ) :=
    fun hr => h (Finset.mem_singleton.mp hr)
  have primes := prime_dvd_prime_pow (e := e) h17
  obtain ⟨next, _, uniq, _, _, sq, _, _⟩ := facts hP primes E
  have kill (Y D M : List ℕ) (T : List (ℕ × ℕ × ℕ))
      (excluded : ∀ y ∈ Y, y ∉ P)
      (hY : ∀ y ∈ Y, y.Prime ∧ y ≠ 2 ∧ y ≠ 17)
      (hM : ∀ r ∈ M, r.Prime ∧ r ≠ 2 ∧ r ≠ 17)
      (rows : ∀ r ∈ T, 2 ≤ r.1 ∧ 3 ≤ r.1*r.2.2 ∧
        10000000000*(r.1+1) ≤ r.2.1*r.1 ∧ r.2.1*(r.1-1) ≤ 10000000000*(r.1+1) ∧
        10000000000*(r.1+1)*(r.1*r.2.2) ≤ r.2.1*r.1*(r.1*r.2.2-2))
      (near : ∀ r ∈ T, ∀ d ∈ List.range r.2.2,
        block Y D M r.1 (r.1*d-1) = true ∨
        10000000000*(r.1+1)*(frac T (r.1*d-1)).1 ≤ r.2.1*r.1*(frac T (r.1*d-1)).2)
      (weights : ∀ q ∈ small, 1 ≤ w T Y q)
      (numeric : (1 + 1 / (2 : ℚ)^64) * (1 + 1 / (17 : ℚ)^32) *
        ((∏ q ∈ small, w T Y q) * tail) < 2) : False := by
    obtain ⟨vertex,edge⟩ := table_bounds T (block Y D M) hP
      (fun _ hp _ hc _ hmin => not_blocked (block := ⟨block, fun _ _ _ _ _ => rfl⟩) hP hz
        (fun r hr hr2 hr17 => next r hr hr2 (outside hr17))
        (fun r hr hr2 hr17 => uniq r hr hr2 (outside hr17))
        (fun r hr hr2 hr17 => sq r hr hr2 (outside hr17))
        h11 h13 h43 h61 (fun y hy => ⟨(hY y hy).1,(hY y hy).2.1,(hY y hy).2.2,excluded y hy⟩)
        hM hp hc hmin) (frac T) (fun _ => rfl) rows near
    obtain ⟨S, hSP, leaf, lower⟩ := master_gen hP primes (show 0 < 17^e by positivity)
      E (β T) vertex edge
    have nonneg (q : ℕ) (hq : q ∈ S) : 0 ≤ β T q :=
      le_trans (by positivity) (vertex q (hSP hq)).1
    have form (q : ℕ) (hq : q ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ q+1=2^k*17^j := by
      obtain ⟨k,j,heq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q+1) (z := 17) (by omega)
        (fun c hc hc2 hd => Finset.mem_singleton.mp (leaf q hq c hc hc2 hd))
      refine ⟨k,j,?_,heq⟩
      by_contra! hzero
      have : k=0 := by omega
      rw [this, pow_zero, one_mul] at heq
      have ho := (hP q (hSP hq)).1.odd_of_ne_two (hP q (hSP hq)).2
      have ho' : Odd (17^j) := Odd.pow (by decide : Odd (17:ℕ))
      rw [← heq] at ho'
      rcases ho with ⟨u,hu⟩
      rcases ho' with ⟨v,hv⟩
      omega
    have upper := OMA.Z17Hand.weighted_leaves (S := S) (β := β T) (w := w T Y)
      (fun q hq => ⟨nonneg q hq,(vertex q (hSP hq)).2⟩) form
      (fun q hq => (hP q (hSP hq)).1) weights
      (fun q hq _ => by
        have hx : q ∉ Y := fun hy => excluded q hy (hSP hq)
        simp [w,hx])
    have le2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / (2:ℚ)^64 := by
      have hx : 1 / (2:ℚ)^m ≤ 1 / (2:ℚ)^64 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
      linarith
    have le17 : ((1+17^e : ℕ):ℚ) / (17^e : ℕ) ≤ 1 + 1 / (17:ℚ)^32 := by
      push_cast
      have heq : (1 + (17:ℚ)^e) / (17:ℚ)^e = 1 + 1 / (17:ℚ)^e := by field_simp; ring
      rw [heq]
      have hx : 1 / (17:ℚ)^e ≤ 1 / (17:ℚ)^32 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
      linarith
    have value : 0 ≤ ∏ q ∈ S, β T q := Finset.prod_nonneg nonneg
    exact (not_lt_of_ge (lower.trans (mul_le_mul
      (mul_le_mul le2 le17 (by positivity) (by positivity)) upper value (by positivity)))) numeric
  refine ⟨?_,?_,?_,?_⟩
  · by_contra hn1
    refine kill [5,67] [2,3,5,7,11,17] [13]
      [(3,14904109591,7), (7,12457420926,4), (11,11178082193,8), (13,10900243310,13),
       (31,10534979424,4), (43,10246575343,34), (61,10205761317,8), (103,10121654502,8),
       (127,10083410566,34)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      all_goals assumption
    all_goals decide +kernel
  · by_contra hn1
    refine kill [5,103] [2,3,5,7,11,17,23,31,41,59] [13]
      [(3,14894217210,7), (7,12336448599,4), (11,11170662907,8), (13,10794392524,66),
       (31,10514696445,4), (43,10239774331,66), (61,10186112181,16), (67,10154133319,63),
       (127,10081145585,66), (271,10060101712,4), (487,10021820049,32), (541,10023116043,8),
       (577,10026282591,4), (1087,10009478673,66), (1153,10008936081,66), (2143,10004807829,66)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      all_goals assumption
    all_goals decide +kernel
  · by_contra hn1
    refine kill [5,127] [2,3,5,7,11,13,17,23,29,31,41,59] [13]
      [(3,14894217210,7), (7,12442742472,4), (11,11170662907,8), (13,10887399663,15),
       (31,10514696445,4), (43,10239774331,66), (61,10186112181,16), (67,10154133319,63),
       (103,10109728258,16), (271,10057847190,4), (487,10021820049,32), (541,10020869810,16),
       (577,10026282591,4), (823,10012519332,66), (1087,10009478673,66), (1153,10008936081,66),
       (2143,10004807829,66), (4327,10002381120,66)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      all_goals assumption
    all_goals decide +kernel
  · by_cases h271 : 271 ∈ P
    · exact Or.inl h271
    · right
      constructor
      · by_contra hn2
        refine kill [5,271,487] [2,3,5,7,11,13,17,19,23,29,31,37,41,47,59,67,73,79,181,191,229,233,509] [13,19,23,29,37,43,61]
          [(3,14889047962,7), (7,12442516920,4), (11,11166785971,8), (13,10887202305,15),
           (31,10497895569,4), (43,10236220473,130), (61,10169836332,57), (67,10154129096,63),
           (103,10109544997,16), (127,10079961231,130), (577,10026154952,4), (823,10012337833,130),
           (1087,10009341298,130), (1153,10008808663,128), (1951,10005806713,16), (2143,10004803668,68),
           (2311,10008150292,3), (4621,10003821507,3), (5503,10001870648,68), (8191,10001840784,4),
           (9241,10001657114,4), (15607,10000680787,32), (16381,10000619856,130), (18481,10000574917,32)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          all_goals assumption
        all_goals decide +kernel
      · by_contra hn2
        refine kill [5,271,577] [2,3,5,7,11,17,23,29,41,59] [13]
          [(3,14894217210,7), (7,12442742472,4), (11,11170662907,8), (13,10887399663,15),
           (31,10514696445,4), (43,10239774331,66), (61,10186112181,16), (67,10154133319,63),
           (103,10109728258,16), (127,10081145585,66), (487,10021820049,32), (823,10012519332,66),
           (1087,10009478673,66), (2143,10004807829,66)] ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          all_goals assumption
        all_goals decide +kernel

end OMA.Z17Weight

namespace OMA.Z17LowCases

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- In the shared branch without 5 the binary valuation is at least 68. -/
theorem bound {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p) (hm : m % 8 = 4)
    (h3 : 3 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h31 : 31 ∈ P) (h5 : 5 ∉ P) :
    68 ≤ m := by
  by_contra! hsmall
  obtain ⟨next, root, uniq, _, _, square, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 17)) E
  have inRoot (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 17) (hd : p ∣ 2 ^ m + 1) : p ∈ P :=
    root p hp h2 (by simpa using hz) hd
  have inNext (q p : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 17)
      (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P := next q hq h2 (by simpa using hz) p hp hd
  have not241 (hp : 241 ∈ P) : False := square 11 (by decide) (by decide) (by decide)
    241 hp (by decide)
  have cases : m = 4 ∨ m = 12 ∨ m = 20 ∨ m = 28 ∨ m = 36 ∨ m = 44 ∨ m = 52 ∨ m = 60 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hsub : ({3, 31} : Finset ℕ) ⊆ P := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h3
      · simpa only [Finset.mem_singleton.mp hp] using h31
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p + 1) hsub
    have h64 : 64 ∣ ∏ p ∈ P, (p + 1) := Dvd.dvd.trans (by decide : 64 ∣ (3 + 1) * (31 + 1))
      (by simpa using hprod)
    have odd : ¬ 2 ∣ 17 ^ e := fun hd => (by decide : ¬ 2 ∣ 17) (Nat.prime_two.dvd_of_dvd_pow hd)
    exact (not_two_pow_dvd hP odd E) (h64.mul_left _)
  · exact not241 (inRoot 241 (by norm_num) (by decide) (by decide) (by decide))
  · have h := inRoot 61681 (by norm_num) (by decide) (by decide) (by decide)
    have h' := inNext 30841 61681 (by norm_num) (by decide) (by decide) h (by decide)
    have := uniq 7 (by decide) (by decide) (by decide) _ h' _ h13 (by decide) (by decide)
    omega
  · have h := inRoot 15790321 (by norm_num) (by decide) (by decide) (by decide)
    have h' := inNext 1361 15790321 (by norm_num) (by decide) (by decide) h (by decide)
    have := uniq 3 (by decide) (by decide) (by decide) _ h' _ h11 (by decide) (by decide)
    omega
  · exact not241 (inRoot 241 (by norm_num) (by decide) (by decide) (by decide))
  · have h := inRoot 353 (by norm_num) (by decide) (by decide) (by decide)
    have := uniq 3 (by decide) (by decide) (by decide) _ h _ h11 (by decide) (by decide)
    omega
  · have h := inRoot 858001 (by norm_num) (by decide) (by decide) (by decide)
    have h' := inNext 19 858001 (by decide) (by decide) (by decide) h (by decide)
    exact h5 (inNext 5 19 (by decide) (by decide) (by decide) h' (by decide))
  · exact not241 (inRoot 241 (by norm_num) (by decide) (by decide) (by decide))

end OMA.Z17LowCases

/- Excluding all further simple prime divisors below 487 except 271. -/

namespace OMA.Z17Weight

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem small_prime_gap {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h17 : 17 ∉ P) (h5 : 5 ∉ P)
    (hclosure : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P)
    (hunique : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, ∀ s ∈ P,
      r ∣ p + 1 → r ∣ s + 1 → p = s)
    (core : ∀ r ∈ ([3,7,11,13,31,43,61,67,103,127] : List ℕ), r ∈ P) :
    ∀ p ∈ P, p < 487 → p ∈ ([3,7,11,13,31,43,61,67,103,127,271] : List ℕ) := by
  let allowed : List ℕ := [3,7,11,13,31,43,61,67,103,127,271]
  let paid : List (ℕ × ℕ) := [(3,11),(7,13),(11,43),(13,103),(31,61)]
  let smaller : List ℕ := [5,19,23,29,37,41,53,71,79,83,97,139,157,199,211,229]
  have paid_facts : ∀ b ∈ paid, b.1.Prime ∧ b.1 ≠ 2 ∧ b.1 ≠ 17 ∧ b.1 ∣ b.2 + 1 ∧
      b.2 ∈ ([3,7,11,13,31,43,61,67,103,127] : List ℕ) ∧ b.2 ∈ allowed := by
    decide +kernel
  have smaller_facts : ∀ r ∈ smaller, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∉ allowed := by
    decide +kernel
  have sieve : ∀ v : Fin 487, v.val.Prime → v.val ≠ 2 → v.val ≠ 5 → v.val ≠ 17 →
      v.val ∈ allowed ∨ (∃ b ∈ paid, b.1 ∣ v.val + 1) ∨
        ∃ r ∈ smaller, r ∣ v.val + 1 ∧ r < v.val := by
    decide +kernel
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hlt
    obtain ⟨hpp, h2⟩ := hP p hp
    have h5' : p ≠ 5 := fun h => h5 (h ▸ hp)
    have h17' : p ≠ 17 := fun h => h17 (h ▸ hp)
    rcases sieve ⟨p, hlt⟩ hpp h2 h5' h17' with yes | ⟨b, hb, hd⟩ | ⟨r, hr, hd, hsmall⟩
    · exact yes
    · obtain ⟨hprime, hbtwo, hb17, hdiv, hcore, hallow⟩ := paid_facts b hb
      have heq := hunique _ hprime hbtwo hb17 p hp b.2 (core _ hcore) hd hdiv
      exact heq ▸ hallow
    · obtain ⟨hrp, hr2, hr17, hnot⟩ := smaller_facts r hr
      exact (hnot (ih r hsmall (hclosure r hrp hr2 hr17 p hp hd) (hsmall.trans hlt))).elim

end OMA.Z17Weight

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-- The remaining bound when 271 divides the unitary perfect number. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n → (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n → 67 ∣ n → 103 ∣ n → 127 ∣ n →
    68 ≤ padicValNat 2 n →
    (∀ q ∈ n.primeFactors, q < 487 →
      q ∈ ([2,17,3,7,11,13,31,43,61,67,103,127,271] : List ℕ)) →
    271 ∣ n → padicValNat 2 n ≤ A

/-- The remaining bound when 487 and 577 divide the unitary perfect number and 271 does not. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n → (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n → 67 ∣ n → 103 ∣ n → 127 ∣ n →
    68 ≤ padicValNat 2 n →
    (∀ q ∈ n.primeFactors, q < 487 →
      q ∈ ([2,17,3,7,11,13,31,43,61,67,103,127,271] : List ℕ)) →
    ¬ 271 ∣ n → 487 ∣ n → 577 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hunique he hm h5 hcore h43 h61
  have h17 : Nat.Prime 17 := by decide
  obtain ⟨hd17, hs⟩ := simple_of_unique_repeated hn.2.ne' hunique
  have hfactor := Nat.mem_primeFactors.mpr ⟨h17, hd17, hn.2.ne'⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn hfactor (by decide : (17 : ℕ) ≠ 2) hs
  rw [Nat.factorization_def n Nat.prime_two] at hbalance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  have memP (p : ℕ) : p ∈ P ↔ p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 17 := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, hp, hd, -⟩, hz⟩
      exact ⟨hp, hd, h2, hz⟩
    · rintro ⟨hp, hd, h2, hz⟩
      exact ⟨⟨h2, hp, hd, hn.2.ne'⟩, hz⟩
  have h3P : 3 ∈ P := (memP 3).2 ⟨by decide, hcore 3 (by decide), by decide, by decide⟩
  have h7P : 7 ∈ P := (memP 7).2 ⟨by decide, hcore 7 (by decide), by decide, by decide⟩
  have h11P : 11 ∈ P := (memP 11).2 ⟨by decide, hcore 11 (by decide), by decide, by decide⟩
  have h13P : 13 ∈ P := (memP 13).2 ⟨by decide, hcore 13 (by decide), by decide, by decide⟩
  have h31P : 31 ∈ P := (memP 31).2 ⟨by decide, hcore 31 (by decide), by decide, by decide⟩
  have h43P : 43 ∈ P := (memP 43).2 ⟨by decide, h43, by decide, by decide⟩
  have h61P : 61 ∈ P := (memP 61).2 ⟨by decide, h61, by decide, by decide⟩
  have h17P : 17 ∉ P := fun hp => ((memP 17).1 hp).2.2.2 rfl
  have h5P : 5 ∉ P := fun hp => h5 ((memP 5).1 hp).2.1
  have h68 := OMA.Z17LowCases.bound hP hbalance hm h3P h11P h13P h31P h5P
  have he32 : 32 ≤ n.factorization 17 := by
    have hpos := h17.factorization_pos_of_dvd hn.2.ne' hd17
    omega
  obtain ⟨h67P, h103P, h127P, heither⟩ :=
    OMA.Z17Weight.forced_prime_divisors hP h17P h5P h11P h13P h43P h61P (by omega) he32 hbalance
  have coreP : ∀ q ∈ ([3,7,11,13,31,43,61,67,103,127] : List ℕ), q ∈ P := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hnext, _, hsing, _, _, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 17) h17) hbalance
  have hgap : ∀ q ∈ n.primeFactors, q < 487 →
      q ∈ ([2,17,3,7,11,13,31,43,61,67,103,127,271] : List ℕ) := by
    intro q hq hlt
    by_cases htwo : q = 2
    · simp [htwo]
    by_cases hseventeen : q = 17
    · simp [hseventeen]
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hq
    have hqP := (memP q).2 ⟨hp, hd, htwo, hseventeen⟩
    have hallowed := OMA.Z17Weight.small_prime_gap hP h17P h5P
      (fun r hr hr2 hr17 => hnext r hr hr2 (by simpa using hr17))
      (fun r hr hr2 hr17 => hsing r hr hr2 (by simpa using hr17)) coreP q hqP hlt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hallowed)
  have dvd_n (p : ℕ) (hp : p ∈ P) : p ∣ n := ((memP p).1 hp).2.1
  by_cases h271 : 271 ∣ n
  · exact (hA n hn hunique he hm h5 hcore h43 h61 (dvd_n 67 h67P) (dvd_n 103 h103P)
      (dvd_n 127 h127P) h68 hgap h271).trans (le_max_left _ _)
  · obtain ⟨h487P, h577P⟩ := heither.resolve_left (fun hp => h271 (dvd_n 271 hp))
    exact (hB n hn hunique he hm h5 hcore h43 h61 (dvd_n 67 h67P) (dvd_n 103 h103P)
      (dvd_n 127 h127P) h68 hgap h271 (dvd_n 487 h487P) (dvd_n 577 h577P)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R2
