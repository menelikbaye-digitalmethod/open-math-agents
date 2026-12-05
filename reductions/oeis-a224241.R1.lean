import OMAStatements.S_oeis_a224241

/-! Alex Ratushnyak's A224241 asks for simultaneous integer squares.
The first step characterizes the candidates passing both tests modulo every
power of two. The second concerns the sizes of their least modular roots at
one specified precision. At that precision both XOR values are below the
modulus, so a root whose square is also below the modulus gives exact equality.
Source: https://oeis.org/A224241 -/

namespace OMA.R_oeis_a224241_R1

private theorem size_bound (k : ℕ) :
    let M := 2^((Nat.log 2 ((k+2)^2))+1)
    (k^2 ^^^ (k+1)^2) < M ∧ (k^2 ^^^ (k+2)^2) < M := by
  dsimp
  have upper : (k+2)^2 < 2^((Nat.log 2 ((k+2)^2))+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have left : k^2 ≤ (k+2)^2 := by gcongr; omega
  have right : (k+1)^2 ≤ (k+2)^2 := by gcongr; omega
  exact ⟨Nat.xor_lt_two_pow (left.trans_lt upper) (right.trans_lt upper),
    Nat.xor_lt_two_pow (left.trans_lt upper) upper⟩

private theorem small_root_iff {x m : ℕ} (hx : x < m) (exists_root : ∃ y : ℕ, x ≡ y^2 [MOD m]) :
    (sInf {y : ℕ | x ≡ y^2 [MOD m]})^2 < m ↔ IsSquare x := by
  let roots := {y : ℕ | x ≡ y^2 [MOD m]}
  have mem : x ≡ (sInf roots)^2 [MOD m] := csInf_mem (show roots.Nonempty from exists_root)
  constructor
  · intro small
    exact (isSquare_iff_exists_sq _).mpr ⟨_,mem.eq_of_lt_of_lt hx small⟩
  · rintro ⟨y,hy⟩
    have yr : y ∈ roots := by change x ≡ y^2 [MOD m]; rw [pow_two,←hy]
    have le : sInf roots ≤ y := csInf_le (OrderBot.bddBelow roots) yr
    calc
      (sInf roots)^2 ≤ y^2 := Nat.pow_le_pow_left le 2
      _ = x := by simpa [pow_two] using hy.symm
      _ < m := hx

/-- Exactly three binary residue families survive square tests to arbitrary precision. -/
def H1 : Prop := ∀ k : ℕ,
  (∀ n : ℕ, ∃ a b : ℕ, (k^2 ^^^ (k+1)^2) ≡ a^2 [MOD 2^n] ∧
    (k^2 ^^^ (k+2)^2) ≡ b^2 [MOD 2^n]) ↔
  (k%8=0 ∨ k%32=3 ∨ k%32=27)

/-- On unboundedly many surviving inputs, both least roots lie in the lowest square range. -/
def H2 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧ (k%8=0 ∨ k%32=3 ∨ k%32=27) ∧
  let M := 2^((Nat.log 2 ((k+2)^2))+1)
  (sInf {y : ℕ | (k^2 ^^^ (k+1)^2) ≡ y^2 [MOD M]})^2 < M ∧
  (sInf {y : ℕ | (k^2 ^^^ (k+2)^2) ≡ y^2 [MOD M]})^2 < M

/-- The size condition loses no genuine solution. -/
theorem necessary (sieve : H1) (genuine : Set.Infinite {k : ℕ |
    IsSquare (k^2 ^^^ (k+1)^2) ∧ IsSquare (k^2 ^^^ (k+2)^2)}) : H2 := by
  intro B
  obtain ⟨k,hk,hB⟩ := Set.infinite_iff_exists_gt.mp genuine B
  obtain ⟨h₁,h₂⟩ := hk
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h₁
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp h₂
  have localRoots (n : ℕ) : ∃ u v : ℕ, (k^2 ^^^ (k+1)^2) ≡ u^2 [MOD 2^n] ∧
      (k^2 ^^^ (k+2)^2) ≡ v^2 [MOD 2^n] := ⟨a,b,ha ▸ Nat.ModEq.rfl,hb ▸ Nat.ModEq.rfl⟩
  obtain ⟨u,v,hu,hv⟩ := localRoots ((Nat.log 2 ((k+2)^2))+1)
  exact ⟨k,hB,(sieve k).mp localRoots,
    (small_root_iff (size_bound k).1 ⟨u,hu⟩).mpr h₁,
    (small_root_iff (size_bound k).2 ⟨v,hv⟩).mpr h₂⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224241.main := by
  intro sieve small
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k,hB,allowed,h₁,h₂⟩ := small B
  obtain ⟨u,v,hu,hv⟩ := (sieve k).mpr allowed ((Nat.log 2 ((k+2)^2))+1)
  exact ⟨k,⟨(small_root_iff (size_bound k).1 ⟨u,hu⟩).mp h₁,
    (small_root_iff (size_bound k).2 ⟨v,hv⟩).mp h₂⟩,hB⟩

end OMA.R_oeis_a224241_R1
