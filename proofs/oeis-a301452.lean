import OMAStatements.S_oeis_a301452

/- Joey Lu reported this counterexample to Zhi-Wei Sun's 2–3 conjecture.
   James Whitbread Lee Glaisher gave the representation formula for
   x² + 2y², and Byungchan Kim states the corresponding prime criterion
   in The Overpartition Function Modulo 128. We check all 76 remainders. -/

namespace SunWitness

/-- A prime inert in the quadratic form divides both coordinates of any zero modulo that prime. -/
theorem bad_norm {p m : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7)
    (hp1 : p ∣ m) (hp2 : ¬ p ^ 2 ∣ m) (x y : ℕ) : x ^ 2 + 2 * y ^ 2 ≠ m := by
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hp1
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -h
    have hres := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1 hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hx
  obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hy
  apply hp2
  exact ⟨u ^ 2 + 2 * v ^ 2, by rw [hu, hv]; ring⟩

end SunWitness

namespace TwoThree

/-- The prime factor list of the group order supplies all tests in Édouard Lucas's criterion. -/
private theorem checkLucas (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (ha : a ^ (p - 1) = 1)
    (hf : ∀ q ∈ factors, Nat.Prime q ∧ a ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a ha
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf r hr).1).mp hqr
  exact (hf q hr).2

private theorem middlePrime : Nat.Prime 31404937 := by
  apply checkLucas _ 5 [2, 2, 2, 3, 23, 56893] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

theorem largePrime₁ : Nat.Prime 1237480423 := by
  apply checkLucas _ 3 [2, 3, 17, 347, 34963] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

theorem largePrime₂ : Nat.Prime 188429623 := by
  apply checkLucas _ 3 [2, 3, 31404937] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals
    constructor
    · first | exact middlePrime | norm_num
    · reduce_mod_char
      decide

end TwoThree

namespace TwoThree

private def residues : List ℕ := [0, 1, 2, 3, 4, 6, 8, 9, 11, 12]

private theorem represented_residue (x y : ℕ) : (x^2 + 2*y^2) % 16 ∈ residues := by
  have h : ∀ i j : Fin 16, ((i : ℕ)^2 + 2*(j : ℕ)^2) % 16 ∈ residues := by decide
  have hxy := h ⟨x % 16, Nat.mod_lt _ (by decide)⟩ ⟨y % 16, Nat.mod_lt _ (by decide)⟩
  have he : (x % 16)^2 + 2*(y % 16)^2 ≡ x^2+2*y^2 [MOD 16] :=
    ((Nat.mod_modEq x 16).pow 2).add (((Nat.mod_modEq y 16).pow 2).mul_left 2)
  exact he ▸ hxy

private def candidates : List ℕ :=
  [7, 13, 23, 31, 37, 47, 61, 71, 103, 109, 157, 191, 223, 239, 263, 349, 479, 541,
   661, 823, 887, 1439, 1559, 2111, 3373, 6911, 7477, 9127, 9199, 11447, 14029, 17519,
   18301, 23629, 28559, 37663, 67399, 100799, 247759, 381373, 386047, 533399, 2100559,
   2639999, 5849413, 9034511, 188429623, 1237480423]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem candidate_prime {p : ℕ} (hp : p ∈ candidates) : p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  simp [candidates] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> first | exact largePrime₁ | exact largePrime₂ | norm_num

private def remainder (m k : ℕ) : ℕ := 386749710995 ^ 2 - m * 4 ^ k

private def test (r p : ℕ) : Bool := decide (p ∣ r ∧ ¬ p^2 ∣ r)

private theorem table :
    ∀ (i : Fin 2) (k : Fin 38), remainder (2+i.val) k.val % 16 ∈ residues →
      candidates.any (test (remainder (2+i.val) k.val)) = true := by decide

theorem table_obstruction (m k : ℕ) (hm : m = 2 ∨ m = 3) (hk : k < 38) (x y : ℕ)
    (he : x^2 + 2*y^2 = 386749710995^2 - m*4^k) :
    ∃ p : ℕ, p.Prime ∧ (p%8 = 5 ∨ p%8 = 7) ∧ p ∣ x^2 + 2*y^2 ∧ ¬p^2 ∣ x^2 + 2*y^2 := by
  let k' : Fin 38 := ⟨k, hk⟩
  have hr := represented_residue x y
  rw [he] at hr ⊢
  have ht : candidates.any (test (remainder m k)) = true := by
    rcases hm with rfl | rfl
    · exact table 0 k' hr
    · exact table 1 k' hr
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp ht
  exact ⟨p, (candidate_prime hp).1, (candidate_prime hp).2, of_decide_eq_true ht⟩

end TwoThree

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301452.main) := by
  intro claim
  obtain ⟨m, k, x, y, hm, h⟩ := claim 386749710995 (by decide)
  have hcost : m * 4 ^ k ≤ 386749710995 ^ 2 := by
    rw [← h]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hk : k < 38 := by
    by_contra! hk
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) hk
    change 75557863725914323419136 ≤ 4 ^ k at hpow
    change m * 4 ^ k ≤ 149575338954716023890025 at hcost
    rcases hm with rfl | rfl <;> omega
  have he : x ^ 2 + 2 * y ^ 2 = 386749710995 ^ 2 - m * 4 ^ k := by
    rw [← h, Nat.add_assoc, Nat.add_sub_cancel_left]
  obtain ⟨p, hp, hmod, hd, hnd⟩ := TwoThree.table_obstruction m k hm hk x y he
  exact SunWitness.bad_norm hp hmod hd hnd x y rfl
