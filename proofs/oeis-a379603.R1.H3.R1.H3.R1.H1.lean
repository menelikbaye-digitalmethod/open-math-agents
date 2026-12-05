import OMAReductions.R_oeis_a379603_R1_H3_R1_H3_R1

-- Credit: @RGerhardt-Pressmind
namespace A379603Finite

private def scaled (q a : ℕ) := 25*(a+q+1)^2

/-- Extend one admissible suffix on the left.  The newly visible column of
its scaled square already depends only on this extended suffix. -/
private def residues (q : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | i+1 => (residues q i).flatMap fun r =>
    ((List.range 4).map fun d => r+10^i*d).filter fun a =>
      i < 2 || 6 ≤ scaled q a / 10^i % 10

private theorem scaled_digit (q a i : ℕ) :
    scaled q (a % 10^(i+1)) / 10^i % 10 = scaled q a / 10^i % 10 := by
  have h : a % 10^(i+1) ≡ a [MOD 10^(i+1)] := Nat.mod_modEq _ _
  have he : scaled q (a % 10^(i+1)) ≡ scaled q a [MOD 10^(i+1)] :=
    (((h.add_right q).add_right 1).pow 2).mul_left 25
  change _ % _ = _ % _ at he
  rw [← Nat.mod_mul_right_div_self (scaled q (a % 10^(i+1))) (10^i) 10,
    ← Nat.mod_mul_right_div_self (scaled q a) (10^i) 10, ← pow_succ]
  exact congrArg (· / 10^i) he

private theorem complete (q a w : ℕ) (ha : ∀ i : ℕ, a / 10^i % 10 ≤ 3)
    (hb : ∀ i : ℕ, 2 ≤ i → i < w → 6 ≤ scaled q a / 10^i % 10) :
    a % 10^w ∈ residues q w := by
  induction w with
  | zero => simpa [residues] using Nat.mod_one a
  | succ i ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a % 10^i, ih (fun j hj hji => hb j hj (by omega)), List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨a/10^i%10, List.mem_range.mpr (by have := ha i; omega),
        Nat.mod_pow_succ.symm⟩
    · by_cases hi : i < 2
      · simp [hi]
      · simpa [hi, scaled_digit] using hb i (by omega) (by omega)

/-- The suffix sieve has already tested columns below n+2; check the
remaining columns and the leading quotient on the survivors only. -/
private def check (n q : ℕ) : Bool :=
  (residues q (n+2)).all fun a =>
    !( (a+q+1)%2 == 0 && scaled q a / 10^(2*n+3) == q &&
       (List.range (n+1)).all fun j => 6 ≤ scaled q a / 10^(n+2+j) % 10 )

private theorem sound (n q a : ℕ) (ok : check n q) (he : Even (a+q+1))
    (ha : a < 10^(n+2)) (hd : ∀ i : ℕ, a/10^i%10 ≤ 3)
    (hq : scaled q a/10^(2*n+3) = q)
    (hs : ∀ i : ℕ, 2 ≤ i → i < 2*n+3 → 6 ≤ scaled q a/10^i%10) : False := by
  have hm := complete q a (n+2) hd (fun i hi h => hs i hi (by omega))
  rw [Nat.mod_eq_of_lt ha] at hm
  have cert := List.all_eq_true.mp ok a hm
  have hlast : ((List.range (n+1)).all fun j => decide (6 ≤ scaled q a / 10^(n+2+j)%10)) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    simpa using hs (n+2+j) (by omega) (by omega)
  have hev := Nat.even_iff.mp he
  simp [hev, hq, hlast] at cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ n : Fin 11, 5 ≤ n.val →
    ∀ q ∈ ([2,3,22,25] : List ℕ), check n.val q = true := by
  decide +kernel

end A379603Finite

theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1_H3_R1.H1 := by
  intro n q a hn htop hq he ha hd hlead hcols
  have mq : q ∈ ([2,3,22,25] : List ℕ) := by simpa using hq
  exact A379603Finite.sound n q a
    (A379603Finite.checked ⟨n, by omega⟩ hn q mq) he ha hd hlead hcols
