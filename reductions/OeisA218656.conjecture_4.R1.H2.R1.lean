import OMAReductions.R_OeisA218656_conjecture_4_R1

/-!
For coprime summands of opposite parity, every prime divisor of the sum of their sixteenth
powers is one modulo 32. At such a prime, the forbidden splits of any fixed nonzero sum form
exactly sixteen residue classes, parameterized by the primitive 32nd roots of unity.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H2_R1

theorem sixteenth_root_iff {q : ℕ} [Fact q.Prime] (hlarge : 2 < q) (root : ZMod q) :
    root ^ 16 = -1 ↔ IsPrimitiveRoot root 32 := by
  have : Fact (2 < q) := ⟨hlarge⟩
  constructor
  · intro h
    have power : root ^ 32 = 1 := by calc
      root ^ 32 = (root ^ 16) ^ 2 := by ring
      _ = 1 := by rw [h]; ring
    have divides := orderOf_dvd_of_pow_eq_one power
    have notHalf : ¬ orderOf root ∣ 16 := fun d => ZMod.neg_one_ne_one (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp d))
    have bounded : orderOf root ≤ 32 := Nat.le_of_dvd (by decide) divides
    have table : ∀ k : Fin 33, k.val ∣ 32 → ¬ k.val ∣ 16 → k.val = 32 := by decide
    exact IsPrimitiveRoot.iff_orderOf.mpr (table ⟨orderOf root, by omega⟩ divides notHalf)
  · intro h
    have half : IsPrimitiveRoot (root ^ 16) 2 := h.pow_of_dvd (by decide : (16 : ℕ) ≠ 0) (by decide)
    exact half.eq_neg_one_of_two_right

theorem split_residue_iff {q : ℕ} [Fact q.Prime] (hlarge : 2 < q) {total : ZMod q} (hne : total ≠ 0)
    (x : ZMod q) : x ^ 16 + (total - x) ^ 16 = 0 ↔
    ∃ r ∈ primitiveRoots 32 (ZMod q), x = total * r / (1 + r) := by
  constructor
  · intro h
    have hy : total - x ≠ 0 := by
      intro hz; rw [hz] at h; simp at h
      exact hne ((sub_eq_zero.mp hz).trans h)
    let r := x / (total - x)
    have hr : r ^ 16 = -1 := by
      change (x / (total - x)) ^ 16 = -1
      rw [div_pow, div_eq_iff (pow_ne_zero 16 hy)]; linear_combination h
    have hden : 1 + r ≠ 0 := by
      intro hzero
      have hm : r = -1 := by linear_combination hzero
      rw [hm] at hr; norm_num at hr
      have : Fact (2 < q) := ⟨hlarge⟩
      exact ZMod.neg_one_ne_one hr.symm
    refine ⟨r, (mem_primitiveRoots (by decide : 0 < 32)).mpr ((sixteenth_root_iff hlarge r).mp hr), ?_⟩
    rw [eq_div_iff hden]; dsimp [r]; field_simp [hy]; ring
  · rintro ⟨r, hr, rfl⟩
    have hpow := (sixteenth_root_iff hlarge r).mpr ((mem_primitiveRoots (by decide : 0 < 32)).mp hr)
    have hden : 1 + r ≠ 0 := by
      intro hz
      have hm : r = -1 := by linear_combination hz
      rw [hm] at hpow; norm_num at hpow
      have : Fact (2 < q) := ⟨hlarge⟩
      exact ZMod.neg_one_ne_one hpow.symm
    have hy : total - total * r / (1 + r) = total / (1 + r) := by field_simp [hden]; ring
    rw [hy, div_pow, div_pow, mul_pow, hpow]; ring

theorem forbidden_split_count {q : ℕ} [Fact q.Prime] (hlarge : 2 < q) (h32 : 32 ∣ q - 1)
    {total : ZMod q} (hne : total ≠ 0) :
    (Finset.univ.filter fun x : ZMod q => x ^ 16 + (total - x) ^ 16 = 0).card = 16 := by
  classical
  obtain ⟨generator, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod q)ˣ)).mp inferInstance
  have hg' : orderOf generator = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg; exact hg
  have hd : 32 ∣ orderOf generator := hg'.symm ▸ h32
  let u := generator ^ (orderOf generator / 32)
  have hu : orderOf u = 32 := orderOf_pow_orderOf_div (by omega : orderOf generator ≠ 0) hd
  have primitive : IsPrimitiveRoot (u : ZMod q) 32 := IsPrimitiveRoot.iff_orderOf.mpr ((orderOf_units (y := u)).trans hu)
  let image (r : ZMod q) := total * r / (1 + r)
  have hset : (Finset.univ.filter fun x : ZMod q => x ^ 16 + (total - x) ^ 16 = 0) =
      (primitiveRoots 32 (ZMod q)).image image := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, split_residue_iff hlarge hne]
    exact exists_congr fun r => and_congr_right fun _ => eq_comm
  have den {r : ZMod q} (hr : r ∈ primitiveRoots 32 (ZMod q)) : 1 + r ≠ 0 := by
    intro hz
    have hm : r = -1 := by linear_combination hz
    have hp := (sixteenth_root_iff hlarge r).mpr ((mem_primitiveRoots (by decide : 0 < 32)).mp hr)
    rw [hm] at hp; norm_num at hp
    have : Fact (2 < q) := ⟨hlarge⟩
    exact ZMod.neg_one_ne_one hp.symm
  have hinj : Set.InjOn image (primitiveRoots 32 (ZMod q) : Finset (ZMod q)) := by
    intro a ha b hb equal
    change total * a / (1 + a) = total * b / (1 + b) at equal
    have hcross := (div_eq_div_iff (den ha) (den hb)).mp equal
    apply mul_left_cancel₀ hne
    linear_combination hcross
  rw [hset, Finset.card_image_iff.mpr hinj, primitive.card_primitiveRoots]
  decide

theorem zero_total_split_count {q : ℕ} [Fact q.Prime] (hlarge : 2 < q) :
    (Finset.univ.filter fun x : ZMod q => x ^ 16 + (0 - x) ^ 16 = 0).card = 1 := by
  classical
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hset : (Finset.univ.filter fun x : ZMod q => x ^ 16 + (0 - x) ^ 16 = 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have id : x ^ 16 + (0 - x) ^ 16 = 2 * x ^ 16 := by ring
    rw [id, mul_eq_zero]; simp [htwo]
  rw [hset, Finset.card_singleton]

theorem prime_divisor_residue {x y q : ℕ} (cop : x.Coprime y) (odd : Odd (x + y)) (hq : q.Prime)
    (divides : q ∣ x ^ 16 + y ^ 16) : q % 32 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 : q ≠ 2 := by
    rintro rfl
    have he := Nat.mod_eq_zero_of_dvd divides
    have hp (v : ℕ) : v ^ 16 % 2 = v % 2 := by
      calc
        v ^ 16 % 2 = (v % 2) ^ 16 % 2 := Nat.pow_mod v 16 2
        _ = v % 2 := by rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h | h <;> rw [h]
    rw [Nat.add_mod, hp, hp, ← Nat.add_mod] at he
    have hone := Nat.odd_iff.mp odd
    omega
  have hlarge : 2 < q := by have := hq.two_le; omega
  have hz := (ZMod.natCast_eq_zero_iff (x ^ 16 + y ^ 16) q).mpr divides
  push_cast at hz
  have hy : (y : ZMod q) ≠ 0 := by
    intro hy
    have hx : (x : ZMod q) = 0 := by rw [hy] at hz; simpa using hz
    have hcommon := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x q).mp hx) ((ZMod.natCast_eq_zero_iff y q).mp hy)
    exact hq.not_dvd_one (cop ▸ hcommon)
  have hr : ((x : ZMod q) / y) ^ 16 = -1 := by rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]; linear_combination hz
  have hx0 : (x : ZMod q) ≠ 0 := by intro h; rw [h] at hz; simp [hy] at hz
  have horder := ((sixteenth_root_iff hlarge _).mp hr).eq_orderOf
  have orderDvd := ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx0 hy)
  rw [← horder] at orderDvd
  exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr orderDvd).symm

theorem sieve_prime {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (cop : x.Coprime y) (odd : Odd (x + y))
    (clean : ∀ q : ℕ, q.Prime → q % 32 = 1 → q ^ 2 ≤ x ^ 16 + y ^ 16 → ¬ q ∣ x ^ 16 + y ^ 16) :
    Nat.Prime (x ^ 16 + y ^ 16) := by
  have hx' : 1 ≤ x ^ 16 := Nat.one_le_pow _ _ hx
  have hy' : 1 ≤ y ^ 16 := Nat.one_le_pow _ _ hy
  let value := x ^ 16 + y ^ 16
  have positive : 1 < value := by dsimp [value]; omega
  by_contra hcomp
  have hp := Nat.minFac_prime (show value ≠ 1 by omega)
  have hd := Nat.minFac_dvd value
  exact clean value.minFac hp (prime_divisor_residue cop odd hp hd)
    (Nat.minFac_sq_le_self (by omega : 0 < value) hcomp) hd

def H1 : Prop :=
  ∀ n : ℕ, 499999 < n → (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

def H2 : Prop :=
  ∀ n : ℕ, 499999 < n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R1.H2 := by
  intro hprime hcomp n _ _ hn
  have h := if hp : (2 * n + 1).Prime then hprime n hn hp else hcomp n hn hp
  obtain ⟨x, hx, hxn, cop, clean⟩ := h
  have odd : Odd (x + (2 * n + 1 - x)) := ⟨n, by omega⟩
  exact ⟨x, hx, hxn, sieve_prime hx (by omega) cop odd clean⟩

end OMA.R_OeisA218656_conjecture_4_R1_H2_R1
