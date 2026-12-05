import OMAStatements.S_oeis_a302983

/-!
A disproof via a finite exponent cover and the Chinese remainder theorem.
Odd squarefree cyclotomic indices produce small primes of distinct prescribed orders,
inert for x² + 2y². Greedy choices cover a fixed fraction at each scale.
Dirichlet divergence gives a subsequence with enough small primes to patch the rest.
-/

namespace SunNormWitness

private theorem dvd_coords {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7)
    {x y : ℕ} (hdiv : p ∣ x ^ 2 + 2 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hdiv
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -h
    have hh := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1 hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ p).1 hx, (ZMod.natCast_eq_zero_iff _ p).1 hy⟩

private theorem odd_valuation {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7)
    (k x y : ℕ) (hdiv : p ^ (2*k+1) ∣ x ^ 2 + 2 * y ^ 2) :
    p ^ (2*k+2) ∣ x ^ 2 + 2 * y ^ 2 := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_coords hp hmod (by simpa using hdiv)
    exact ⟨a^2 + 2*b^2, by ring⟩
  | succ k ih =>
    have hdiv0 : p ∣ x ^ 2 + 2 * y ^ 2 :=
      (dvd_pow_self _ (by omega : 2*(k+1)+1 ≠ 0)).trans hdiv
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_coords hp hmod hdiv0
    have he : (p*a)^2+2*(p*b)^2 = p^2*(a^2+2*b^2) := by ring
    rw [he, show 2*(k+1)+1=2+(2*k+1) by omega, pow_add] at hdiv
    have co : p^2 ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hv : p^(2*k+1) ∣ a^2+2*b^2 := (mul_dvd_mul_iff_left co).mp hdiv
    rw [he, show 2*(k+1)+2=2+(2*k+2) by omega, pow_add]
    exact mul_dvd_mul_left _ (ih a b hv)

private def residues : List ℕ := [0, 1, 2, 3, 4, 6, 8, 9, 11, 12]

private theorem represented_residue (x y : ℕ) : (x^2 + 2*y^2) % 16 ∈ residues := by
  have h : ∀ i j : Fin 16, ((i : ℕ)^2 + 2*(j : ℕ)^2) % 16 ∈ residues := by decide
  have hxy := h ⟨x % 16, Nat.mod_lt _ (by decide)⟩ ⟨y % 16, Nat.mod_lt _ (by decide)⟩
  have he : (x % 16)^2 + 2*(y % 16)^2 ≡ x^2+2*y^2 [MOD 16] :=
    ((Nat.mod_modEq x 16).pow 2).add (((Nat.mod_modEq y 16).pow 2).mul_left 2)
  exact he ▸ hxy


theorem half_repr (x y : ℕ) (h : 2 ∣ x^2 + 2*y^2) :
    ∃ a b : ℕ, (x^2+2*y^2)/2 = a^2+2*b^2 := by
  have h1 : 2 ∣ x^2 := (Nat.dvd_add_iff_left (dvd_mul_right 2 (y^2))).2 h
  have hx : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow h1
  obtain ⟨k, rfl⟩ := hx
  refine ⟨y,k,?_⟩
  rw [show (2*k)^2+2*y^2 = (y^2+2*k^2)*2 by ring]
  simp

private theorem mod8_repr (x y : ℕ) : (x^2+2*y^2)%8 ∈ [0,1,2,3,4,6] := by
  have h : ∀ i j : Fin 8, ((i : ℕ)^2+2*(j : ℕ)^2)%8 ∈ [0,1,2,3,4,6] := by decide
  have hxy := h ⟨x%8, by omega⟩ ⟨y%8, by omega⟩
  have he : (x%8)^2 + 2*(y%8)^2 ≡ x^2+2*y^2 [MOD 8] :=
    ((Nat.mod_modEq x 8).pow 2).add (((Nat.mod_modEq y 8).pow 2).mul_left 2)
  exact he ▸ hxy

theorem mod8_no (x y : ℕ) : (x^2+2*y^2)%8 ≠ 5 ∧ (x^2+2*y^2)%8 ≠ 7 := by
  have h := mod8_repr x y
  simp at h
  omega

theorem mod16_no (x y : ℕ) : (x^2+2*y^2)%16 ≠ 10 ∧ (x^2+2*y^2)%16 ≠ 14 := by
  have h := represented_residue x y
  simp [residues] at h
  omega

theorem mod32_no (x y : ℕ) : (x^2+2*y^2)%32 ≠ 20 ∧ (x^2+2*y^2)%32 ≠ 28 := by
  constructor <;> intro h
  all_goals
    obtain ⟨a,b,he⟩ := half_repr x y (by omega)
    have hd := mod16_no a b
    omega


private theorem pow2mod (k e : ℕ) (h : k ≤ e) : 2^e % 2^k = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 h)

theorem three_arms_31 {n x y z w : ℕ} (hn : n % 32 = 31)
    (he : n = x^2+2*y^2+2^z+3*2^w) :
    z = 2 ∨ w = 1 ∨ w = 2 ∨ z ≤ 4 ∧ w ≤ 3 := by
  have both (hz : 3 ≤ z) (hw : 3 ≤ w) : False := by
    have hz' : 2^z % 8 = 0 := pow2mod 3 z hz
    have hw' : 2^w % 8 = 0 := pow2mod 3 w hw
    exact (mod8_no x y).2 (by omega)
  have z1 (hz : z = 1) (hw : 3 ≤ w) : False := by
    have hz' : 2^z = 2 := by simp [hz]
    have hw' : 2^w % 8 = 0 := pow2mod 3 w hw
    exact (mod8_no x y).1 (by omega)
  have z0 (hz : z = 0) (hw : 4 ≤ w) : False := by
    have hz' : 2^z = 1 := by simp [hz]
    have hw' : 2^w % 16 = 0 := pow2mod 4 w hw
    exact (mod16_no x y).2 (by omega)
  have w0 (hw : w = 0) (hz : 5 ≤ z) : False := by
    have hw' : 2^w = 1 := by simp [hw]
    have hz' : 2^z % 32 = 0 := pow2mod 5 z hz
    exact (mod32_no x y).2 (by omega)
  by_cases hz : 5 ≤ z
  · rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ 3 ≤ w by omega) with h | h | h | h
    · exact (w0 h hz).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact (both (by omega) h).elim
  by_cases hw : 4 ≤ w
  · rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ 3 ≤ z by omega) with h | h | h | h
    · exact (z0 h hw).elim
    · exact (z1 h (by omega)).elim
    · exact Or.inl h
    · exact (both h (by omega)).elim
  · omega

end SunNormWitness

namespace SunCyclotomic
open scoped BigOperators
open Polynomial

private theorem divisor_even {n : ℕ} (hn : 1 < n) (hs : Squarefree n) :
    Even n.divisors.card := by
  rw [Nat.card_divisors (by omega)]
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  rw [← Finset.prod_erase_mul _ _ hp', Nat.factorization_eq_one_of_squarefree hs hp hpn]
  exact even_two.mul_left _

theorem cyclo_evaluation_mod8 {n : ℕ} (hn : 1 < n) (hodd : Odd n) (hs : Squarefree n) :
    eval (2 : ZMod 8) (cyclotomic n (ZMod 8)) = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : 0 < n := by omega
    let D := (n.divisors.erase n).erase 1
    have hnn : n ∈ n.divisors := Nat.mem_divisors_self _ hpos.ne'
    have hone : 1 ∈ n.divisors.erase n := Finset.mem_erase.mpr ⟨by omega,
      Nat.one_mem_divisors.mpr hpos.ne'⟩
    have hD : Even D.card := by
      have hd := divisor_even hn hs
      change Even ((n.divisors.erase n).erase 1).card
      rw [Finset.card_erase_of_mem hone, Finset.card_erase_of_mem hnn]
      obtain ⟨k, hk⟩ := hd
      have hc : 2 ≤ n.divisors.card := by
        have hc' := Finset.card_pos.mpr ⟨1, hone⟩
        rw [Finset.card_erase_of_mem hnn] at hc'
        omega
      refine ⟨k - 1, ?_⟩
      omega
    have hprod : (∏ i ∈ D, eval (2 : ZMod 8) (cyclotomic i (ZMod 8))) = 1 := by
      calc
        _ = ∏ _ ∈ D, (-1 : ZMod 8) := by
          apply Finset.prod_congr rfl
          intro d hd
          unfold D at hd
          simp only [Finset.mem_erase, Nat.mem_divisors] at hd
          obtain ⟨hd1, hdn, hdv, _⟩ := hd
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv hpos
          have hle : d ≤ n := Nat.le_of_dvd hpos hdv
          exact ih d (by omega) (by omega) (hodd.of_dvd_nat hdv) (hs.squarefree_of_dvd hdv)
        _ = 1 := by rw [Finset.prod_const, hD.neg_one_pow]
    have hz : (2 : ZMod 8)^n = 0 := by
      have h3 : 3 ≤ n := by
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [← Nat.sub_add_cancel h3, pow_add]
      simp [show (2 : ZMod 8)^3 = 0 by decide]
    have hc := congrArg (eval (2 : ZMod 8)) (prod_cyclotomic_eq_X_pow_sub_one hpos (ZMod 8))
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, hz, zero_sub] at hc
    rw [← Finset.prod_erase_mul _ _ hnn, ← Finset.prod_erase_mul _ _ hone] at hc
    simpa [D, hprod, cyclotomic_one, show (2 - 1 : ZMod 8) = 1 by decide] using hc


private theorem product_mod8 {l : List ℕ}
    (h : ∀ p ∈ l, (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 3) :
    (l.prod : ZMod 8) = 1 ∨ (l.prod : ZMod 8) = 3 := by
  induction l with
  | nil => exact Or.inl (by simp)
  | cons p l ih =>
    have hp := h p (List.mem_cons_self ..)
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.cast_mul]
    rcases hp with hp|hp <;> rcases hl with hl|hl <;> rw [hp, hl] <;> decide

theorem exists_inert_factor {n : ℕ} (hn : 1 < n) (hodd : Odd n) (hs : Squarefree n) :
    ∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧
      (cyclotomic n (ZMod q)).IsRoot (2 : ZMod q) := by
  let A := eval (2 : ℤ) (cyclotomic n ℤ)
  let a := A.toNat
  have hA : 0 < A := cyclotomic_pos' n (by norm_num)
  have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA.le
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
    omega
  have he {m : ℕ} : (a : ZMod m) = eval (2 : ZMod m) (cyclotomic n (ZMod m)) := by
    have hh := congrArg (Int.castRingHom (ZMod m)) ha
    change (Int.castRingHom (ZMod m)) (a : ℤ) = _ at hh
    rw [← map_cyclotomic_int n (ZMod m), show (2 : ZMod m) = ((2 : ℤ) : ZMod m) by norm_num,
      eval_intCast_map]
    simpa [A] using hh
  have hm := (he (m := 8)).trans (cyclo_evaluation_mod8 hn hodd hs)
  have hmod : a % 8 = 7 := by
    have hh := congrArg ZMod.val hm
    simpa using hh
  have han : ¬ 2 ∣ a := by omega
  by_contra! ht
  have hL (p : ℕ) (hp : p ∈ a.primeFactorsList) : (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 3 := by
    obtain ⟨hpp, hpa⟩ := (Nat.mem_primeFactorsList ha0).mp hp
    have hh : p % 8 = 1 ∨ p % 8 = 3 := by
      have hp2 : p ≠ 2 := by
        intro h
        subst p
        exact han hpa
      have hpo := hpp.odd_of_ne_two hp2
      have hx : ¬ (p % 8 = 5 ∨ p % 8 = 7) := by
        intro hx
        apply ht p hpp hx
        exact (he (m := p)).symm.trans (ZMod.natCast_eq_zero_iff a p |>.2 hpa)
      obtain ⟨k,hk⟩ := hpo
      omega
    rcases hh with hh | hh
    · left
      rw [← ZMod.natCast_mod p 8, hh]
      rfl
    · right
      rw [← ZMod.natCast_mod p 8, hh]
      rfl
  have hh := product_mod8 hL
  rw [Nat.prod_primeFactorsList ha0, hm] at hh
  exact (by decide : ¬ ((-1 : ZMod 8) = 1 ∨ (-1 : ZMod 8) = 3)) hh


/-- Cyclotomic source of distinct odd inert primes, with the elementary
no-exception condition checked separately by a density count. -/
theorem exists_inert_primitive {n : ℕ} (hn : 1 < n) (hodd : Odd n) (hs : Squarefree n)
    (hgood : ∀ q, q.Prime → q ∣ n → ¬ n / q ∣ q - 1) :
    ∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ q < 2^n ∧
      IsPrimitiveRoot (2 : ZMod q) n := by
  obtain ⟨q, hq, hq8, hroot⟩ := exists_inert_factor hn hodd hs
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hqle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hqnd : ¬ q ∣ n := by
    intro h
    let m := n/q
    have hm : q*m = n := Nat.mul_div_cancel' h
    have hm' : ¬ q ∣ m := by
      intro h'
      apply Nat.squarefree_iff_prime_squarefree.mp hs q hq
      rw [← hm]
      exact Nat.mul_dvd_mul_left _ h'
    let : NeZero (m : ZMod q) := ⟨fun h => hm' ((ZMod.natCast_eq_zero_iff m q).mp h)⟩
    have hr : IsRoot (cyclotomic (q^1*m) (ZMod q)) (2 : ZMod q) := by
      simpa only [pow_one, hm] using hroot
    have hh := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hr).dvd_of_pow_eq_one
      (q - 1) (ZMod.pow_card_sub_one_eq_one htwo)
    exact hgood q hq h hh
  let : NeZero (n : ZMod q) := ⟨fun h => hqnd ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
  have hprim := isRoot_cyclotomic_iff.mp hroot
  have hd : q ∣ 2^n-1 := by
    apply (ZMod.natCast_eq_zero_iff (2^n-1) q).mp
    have hh : 1 ≤ (2:ℕ)^n := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    rw [Nat.cast_sub hh, Nat.cast_pow, Nat.cast_one]
    exact sub_eq_zero.mpr hprim.pow_eq_one
  refine ⟨q,hq,hq8,?_,hprim⟩
  have hpos : 0 < 2^n-1 := by
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
    omega
  have hle := Nat.le_of_dvd hpos hd
  omega

end SunCyclotomic

namespace SunCyclotomic
open scoped BigOperators
open Finset

private theorem inverseSquare_le (a M : ℕ) (ha : 1 ≤ a) (hM : a ≤ M) :
    (∑ k ∈ Icc a M, (1 : ℚ) / (k : ℚ)^2) ≤ 1/(a : ℚ)^2 + 1/(a : ℚ) - 1/(M : ℚ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have haM : a ≤ M+1 := by omega
    rw [← Finset.insert_Icc_right_eq_Icc_add_one haM, sum_insert (by simp)]
    have hMp : 0 < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    have hratio : (1 : ℚ) / ((M+1 : ℕ) : ℚ)^2 ≤
        1/(M : ℚ) - 1/((M+1 : ℕ) : ℚ) := by
      push_cast
      field_simp
      linarith
    linarith

private theorem bandCard_le (s : Finset ℕ) (a M : ℕ) (f : ℕ → ℕ → ℕ) (ha : 0 < a)
    (hs : ∀ k ∈ s, 0 < k) :
    ((s.biUnion (fun k => (Icc 1 (M/(a*k*k))).image (f k))).card : ℚ) ≤
      ((M : ℚ)/(a : ℚ)) * (∑ k ∈ s, (1 : ℚ)/(k : ℚ)^2) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ s, (((Icc 1 (M/(a*k*k))).image (f k)).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have hkpos := hs k hk
      have h : ((Icc 1 (M/(a*k*k))).image (f k)).card ≤ M/(a*k*k) := by
        calc
          _ ≤ (Icc 1 (M/(a*k*k))).card := card_image_le
          _ = _ := by simp
      have hcast : (((Icc 1 (M/(a*k*k))).image (f k)).card : ℚ)
          ≤ ((M/(a*k*k) : ℕ) : ℚ) := by exact_mod_cast h
      refine hcast.trans ((Nat.cast_div_le (α := ℚ)).trans ?_)
      push_cast
      have hA : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
      have hK : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkpos)
      field_simp
      exact le_rfl

private def oddPool (M : ℕ) : Finset ℕ := (range ((M+1)/2)).image (fun k => 2*k+1)
private def badSquares (M : ℕ) : Finset ℕ :=
  (Icc 3 M).biUnion fun d => (Icc 1 (M/(1*d*d))).image (fun k => d*d*k)
private def badMultiples (M : ℕ) : Finset ℕ := (Icc 1 (M/101)).image (fun k => 101*k)
private def badExceptions (M : ℕ) : Finset ℕ :=
  (Icc 1 M).biUnion fun k => (Icc 1 (M/(101*k*k))).image (fun a => k+101*k*k*a)

def goodMultipliers (M : ℕ) : Finset ℕ :=
  SDiff.sdiff (SDiff.sdiff (SDiff.sdiff (SDiff.sdiff (oddPool M) (range 101)) (badSquares M))
    (badMultiples M)) (badExceptions M)

theorem goodMultipliers_count (M : ℕ) (hM : 3 ≤ M) :
    (M : ℚ) / 40 ≤ (goodMultipliers M).card + 102 := by
  have hO : (oddPool M).card = (M+1)/2 := by
    unfold oddPool
    rw [card_image_of_injective _ (by intro i j hij; dsimp at hij; omega), card_range]
  have hS : ((badSquares M).card : ℚ) ≤ (M : ℚ) * (4/9) := by
    have hb := bandCard_le (Icc 3 M) 1 M (fun d k => d*d*k) (by decide)
      (by intro k hk; have := (mem_Icc.mp hk).1; omega)
    have hs := inverseSquare_le 3 M (by decide) hM
    have hre : 0 ≤ (1:ℚ)/(M:ℚ) := by positivity
    have ht : (∑ k ∈ Icc 3 M, (1 : ℚ) / (k : ℚ)^2) ≤ 4/9 := by norm_num at hs ⊢; simp only [one_div] at hre; linarith
    exact hb.trans (by simpa using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (M : ℚ)))
  have hE : ((badExceptions M).card : ℚ) ≤ (M : ℚ)/101*2 := by
    have hb := bandCard_le (Icc 1 M) 101 M (fun k a => k+101*k*k*a) (by decide)
      (by intro k hk; exact (mem_Icc.mp hk).1)
    have hs := inverseSquare_le 1 M (by decide) (by omega)
    have hre : 0 ≤ (1:ℚ)/(M:ℚ) := by positivity
    have ht : (∑ k ∈ Icc 1 M, (1 : ℚ) / (k : ℚ)^2) ≤ 2 := by norm_num at hs ⊢; simp only [one_div] at hre; linarith
    exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hD : ((badMultiples M).card : ℚ) ≤ (M : ℚ)/101 := by
    have hd : (badMultiples M).card ≤ M/101 := by
      unfold badMultiples
      exact card_image_le.trans (by simp)
    exact (by exact_mod_cast hd : ((badMultiples M).card : ℚ) ≤ (M/101 : ℕ)).trans Nat.cast_div_le
  have hG : (oddPool M).card ≤ (goodMultipliers M).card + 101 +
      (badSquares M).card + (badMultiples M).card + (badExceptions M).card := by
    have h1 := card_le_card_sdiff_add_card (s := oddPool M) (t := range 101)
    have h2 := card_le_card_sdiff_add_card (s := SDiff.sdiff (oddPool M) (range 101)) (t := badSquares M)
    have h3 := card_le_card_sdiff_add_card
      (s := SDiff.sdiff (SDiff.sdiff (oddPool M) (range 101)) (badSquares M)) (t := badMultiples M)
    have h4 := card_le_card_sdiff_add_card
      (s := SDiff.sdiff (SDiff.sdiff (SDiff.sdiff (oddPool M) (range 101)) (badSquares M)) (badMultiples M)) (t := badExceptions M)
    unfold goodMultipliers
    simp at h1
    omega
  have hG' : ((oddPool M).card : ℚ) ≤ (goodMultipliers M).card + 101 +
      (badSquares M).card + (badMultiples M).card + (badExceptions M).card := by exact_mod_cast hG
  have hO' : (M : ℚ)/2 ≤ (oddPool M).card := by
    have ho : M ≤ 2*(oddPool M).card := by rw [hO]; omega
    have ho' : (M : ℚ) ≤ 2*(oddPool M).card := by exact_mod_cast ho
    linarith
  have hMp : 0 ≤ (M : ℚ) := by positivity
  linarith


theorem goodMultiplier_properties {M m : ℕ} (hm : m ∈ goodMultipliers M) :
    1 < 101*m ∧ 101*m ≤ 101*M ∧ Odd (101*m) ∧ Squarefree (101*m) ∧
    ∀ q, q.Prime → q ∣ 101*m → ¬ (101*m)/q ∣ q-1 := by
  simp only [goodMultipliers, Finset.mem_sdiff] at hm
  obtain ⟨⟨⟨⟨hodd, hmin⟩, hs⟩, h101⟩, he⟩ := hm
  have hm101 : 101 ≤ m := by simpa [Finset.mem_range] using hmin
  unfold oddPool at hodd
  obtain ⟨b, hb, rflb⟩ := mem_image.mp hodd
  have hb' : b < (M+1)/2 := mem_range.mp hb
  have hp : Nat.Prime 101 := by norm_num
  have hmM : m ≤ M := by omega
  have hm0 : 0 < m := by omega
  have hodd' : Odd m := by refine ⟨b, ?_⟩; omega
  have hnd : ¬ 101 ∣ m := by
    rintro ⟨a, ha⟩
    apply h101
    refine mem_image.mpr ⟨a, mem_Icc.mpr ⟨by omega, ?_⟩, ha.symm⟩
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 101)).mpr (by omega)
  have hsf : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro d hd ⟨a, ha⟩
    have hda : 0 < d*d := Nat.mul_pos hd.pos hd.pos
    have ha1 : 1 ≤ a := by
      by_contra! hh
      have : a = 0 := by omega
      rw [this, mul_zero] at ha
      omega
    have hd3 : 3 ≤ d := by
      have hd2 := hd.two_le
      by_contra! hh
      have : d = 2 := by omega
      subst d
      omega
    have hdm : d ≤ M := by
      calc
        d ≤ d*d := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ (d*d)*a := Nat.le_mul_of_pos_right _ ha1
        _ = m := ha.symm
        _ ≤ M := hmM
    apply hs
    refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd3,hdm⟩, mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha1,?_⟩,ha.symm⟩⟩
    apply (Nat.le_div_iff_mul_le (by simpa using hda)).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using ha.symm.le.trans hmM
  refine ⟨by omega, by omega, (show Odd 101 from by decide).mul hodd',
    (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnd)).mpr ⟨hp.squarefree,hsf⟩, ?_⟩
  intro q hq hqn hbad
  by_cases hq101 : q = 101
  · subst q
    have hd := Nat.le_of_dvd (by decide : 0 < 101-1) hbad
    simp at hd
    omega
  · have hqnd : ¬ q ∣ 101 := by
      intro h
      rcases hp.eq_one_or_self_of_dvd q h with h|h
      · exact hq.ne_one h
      · exact hq101 h
    have hqm := (hq.dvd_mul.mp hqn).resolve_left hqnd
    obtain ⟨k, hk⟩ := hqm
    obtain ⟨a, ha⟩ := hbad
    have hkq : (101*m)/q = 101*k := by
      rw [hk, show 101 * (q*k) = q*(101*k) by ring, Nat.mul_div_cancel_left _ hq.pos]
    rw [hkq] at ha
    have ha1 : 1 ≤ a := by
      by_contra! hh
      obtain rfl : a = 0 := by omega
      simp at ha
      have := hq.two_le
      omega
    have hk1 : 1 ≤ k := by
      by_contra! hh
      obtain rfl : k = 0 := by omega
      simp at hk
      omega
    have hkM : k ≤ M := (Nat.le_mul_of_pos_left _ hq.pos).trans (hk.symm.le.trans hmM)
    have hqeq : q = 1 + 101*k*a := by have := hq.two_le; omega
    have hmeq : m = k+101*k*k*a := calc
      m = q*k := hk
      _ = (1+101*k*a)*k := by rw [hqeq]
      _ = _ := by ring
    have haM : a ≤ M/(101*k*k) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm]
      omega
    exact he (mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk1,hkM⟩,
      mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha1,haM⟩, hmeq.symm⟩⟩)

end SunCyclotomic

namespace SunCyclotomic
open Finset ArithmeticFunction vonMangoldt
open scoped BigOperators

def patchPrimes (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p % 8 = 7

def patchCutoff (j : ℕ) : ℕ := (2^28)^j

private noncomputable def weight (n : ℕ) : ℝ :=
  if n.Prime ∧ n % 8 = 7 then Real.log n / n else 0

private theorem weight_nonneg : ∀ n, 0 ≤ weight n := by
  intro n
  unfold weight
  split_ifs with hn
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn.1.one_lt.le)) (by positivity)
  · exact le_rfl

private theorem not_summable_weight : ¬ Summable weight := by
  have hu : IsUnit (7 : ZMod 8) := by
    exact ⟨⟨7,7,by decide,by decide⟩,rfl⟩
  convert not_summable_residueClass_prime_div hu using 3
  rename_i n
  by_cases hn : Nat.Prime n
  · have he : (n : ZMod 8) = 7 ↔ n % 8 = 7 := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast, show (7 : ZMod 8).val = 7 by decide] using congrArg ZMod.val h
      · intro h
        rw [← ZMod.natCast_mod n 8, h]
        rfl
    by_cases h : n % 8 = 7 <;> simp [weight, residueClass, hn, he, h, vonMangoldt_apply_prime hn]
  · simp [weight, hn]

private noncomputable def blockWeight (j : ℕ) : ℝ :=
  ((j : ℝ)+1) * ((1 / 2^14 : ℝ)^j) * (2^14 * (28 * Real.log (2:ℝ)))

/-- Since log(p)/p diverges on p≡7 mod8, there are arbitrarily large
scales j admitting more than 2^(14j) such primes strictly below 2^(28j). -/
theorem patchPrimes_arbitrarily_large (j₀ : ℕ) :
    ∃ j ≥ j₀, (2^14)^j < (patchPrimes (patchCutoff j)).card := by
  by_contra! h
  have hblock (j : ℕ) (hj : j₀ ≤ j) :
      (∑ p ∈ Ico (patchCutoff j) (patchCutoff (j+1)), weight p) ≤ blockWeight j := by
    let I := (Ico (patchCutoff j) (patchCutoff (j+1))).filter fun p => p.Prime ∧ p % 8 = 7
    have hI : I ⊆ patchPrimes (patchCutoff (j+1)) := by
      intro p hp
      obtain ⟨hp, hc⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hp).2,hc⟩
    have hcard : I.card ≤ (2^14)^(j+1) := (card_le_card hI).trans (h (j+1) (by omega))
    have hsum : (∑ p ∈ Ico (patchCutoff j) (patchCutoff (j+1)), weight p) =
        ∑ p ∈ I, Real.log p / p := by
      simp [I, weight, sum_filter]
    rw [hsum]
    have ht : 0 < (patchCutoff j : ℝ) := by unfold patchCutoff; positivity
    have hu : 0 < (patchCutoff (j+1) : ℝ) := by unfold patchCutoff; positivity
    have hunn : 0 ≤ Real.log (patchCutoff (j+1)) := by
      apply Real.log_nonneg
      unfold patchCutoff
      exact_mod_cast (show 1 ≤ (2^28 : ℕ)^(j+1) from Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    have hs : (∑ p ∈ I, Real.log p / p) ≤
        (I.card : ℝ) * (Real.log (patchCutoff (j+1)) / patchCutoff j) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpl,hpu⟩ := mem_Ico.mp (mem_filter.mp hp).1
      have hpl' : (patchCutoff j : ℝ) ≤ p := by exact_mod_cast hpl
      have hpu' : (p:ℝ) ≤ patchCutoff (j+1) := by exact_mod_cast hpu.le
      have hpp := lt_of_lt_of_le ht hpl'
      have hlog := Real.log_le_log hpp hpu'
      exact (div_le_div_of_nonneg_right hlog hpp.le).trans
        (div_le_div_of_nonneg_left hunn ht hpl')
    have hcard' : (I.card : ℝ) ≤ (((2^14 : ℕ)^(j+1) : ℕ) : ℝ) := by exact_mod_cast hcard
    refine hs.trans ((mul_le_mul_of_nonneg_right hcard'
      (div_nonneg hunn ht.le)).trans ?_)
    unfold blockWeight patchCutoff
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ)^28 = ((2:ℝ)^14)^2 := by norm_num
    rw [Real.log_pow, Real.log_pow, hpow, pow_right_comm _ 2 j,
      pow_succ ((2:ℝ)^14) j, div_pow, one_pow, sq]
    apply le_of_eq
    field_simp
    push_cast
    ring
  have hb (j : ℕ) : 0 ≤ blockWeight j := by
    unfold blockWeight
    positivity
  have hbSum : Summable blockWeight := by
    have hh : ‖(1 / 2^14 : ℝ)‖ < 1 := by norm_num
    have ha := summable_pow_mul_geometric_of_norm_lt_one 1 hh
    have hb := summable_geometric_of_lt_one (r := (1 / 2^14 : ℝ)) (by norm_num) (by norm_num)
    have hc := (ha.add hb).mul_right (2^14 * (28 * Real.log (2:ℝ)))
    have heq : blockWeight = fun i : ℕ =>
        ((i : ℝ)^1 * (1 / 2^14)^i + (1 / 2^14)^i) * (2^14 * (28 * Real.log 2)) := by
      funext i
      simp only [blockWeight, pow_one, add_mul, one_mul]
    rw [heq]
    exact hc
  have hm (i j : ℕ) (hij : i ≤ j) : patchCutoff i ≤ patchCutoff j := by
    unfold patchCutoff
    exact Nat.pow_le_pow_right (by norm_num) hij
  let C := (∑ p ∈ range (patchCutoff j₀), weight p)
  have htot (k : ℕ) :
    (∑ p ∈ range (patchCutoff (j₀+k)), weight p) ≤
      C + ∑ p ∈ range k, blockWeight (j₀+p) := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      change (∑ p ∈ range (patchCutoff (j₀+k+1)), weight p) ≤
        C + ∑ p ∈ range (k+1), blockWeight (j₀+p)
      rw [← sum_range_add_sum_Ico weight (hm (j₀+k) (j₀+k+1) (by omega)), sum_range_succ]
      exact (add_le_add ih (hblock (j₀+k) (by omega))).trans_eq (add_assoc _ _ _)
  apply not_summable_weight
  have hbShift : Summable (fun j => blockWeight (j₀+j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff j₀).2 hbSum
  refine summable_of_sum_range_le (c := C + ∑' j, blockWeight (j₀+j)) weight_nonneg fun n => ?_
  have hn : n ≤ patchCutoff (j₀+n) := by
    have h2 : n ≤ 2^n := Nat.le_of_lt (n.lt_two_pow_self)
    have hh : (2:ℕ)^n ≤ (2^28)^(j₀+n) :=
      (Nat.pow_le_pow_left (by norm_num : (2:ℕ) ≤ 2^28) _).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact h2.trans hh
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (by intros; exact weight_nonneg _)).trans
    ((htot n).trans (add_le_add_right ?_ C))
  exact hbShift.sum_le_tsum (range n) (by intros; exact hb _)

end SunCyclotomic

namespace SunCyclotomic
open Finset
open scoped BigOperators

/-- A residue x modulo q² blocks the proposed binary shift s when their
difference is divisible by q but not q². -/
def Blocks (q x s : ℕ) : Prop :=
  (x : ZMod q) = s ∧ (x : ZMod (q*q)) ≠ s

instance (q x s) : Decidable (Blocks q x s) := by unfold Blocks; infer_instance

def binaryShift {A : Type*} (b c : A → ℕ) (a : A) (e : ℕ) : ℕ := b a + c a * 2^e

private theorem periodic_pow {q n e : ℕ} (h : IsPrimitiveRoot (2 : ZMod q) n) :
    (2 : ZMod q)^e = 2^(e%n) := by
  conv_lhs => rw [← Nat.mod_add_div e n]
  rw [pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

/-- Each congruence class offers two lifts, at least one blocking the shift
after reduction of its exponent to the period of q. -/
theorem exists_blocking_lift {A : Type*} {q n : ℕ} (hq : 1 < q) (hn : 0 < n)
    (h : IsPrimitiveRoot (2 : ZMod q) n) (b c : A → ℕ) (a : A) (e : ℕ) :
    ∃ r : Fin n, ∃ d : Fin 2,
      Blocks q (binaryShift b c a r + q*d) (binaryShift b c a e) := by
  let r : Fin n := ⟨e%n,Nat.mod_lt _ hn⟩
  refine ⟨r, ?_⟩
  have hEq : (binaryShift b c a (r : ℕ) : ZMod q) = binaryShift b c a e := by
    unfold binaryShift
    push_cast
    rw [periodic_pow (e := e) h]
  let S := binaryShift b c a (r : ℕ)
  change (S : ZMod q) = binaryShift b c a e at hEq
  by_cases hh : (S : ZMod (q*q)) = binaryShift b c a e
  · refine ⟨1, ?_, ?_⟩
    · change ((S+q*1 : ℕ) : ZMod q) = _
      push_cast
      simpa using hEq
    · change ((S+q*1 : ℕ) : ZMod (q*q)) ≠ _
      rw [← hh]
      push_cast
      simp only [mul_one]
      intro hz
      have hz' : (q : ZMod (q*q)) = 0 := add_left_cancel (hz.trans (add_zero _).symm)
      have hd := (ZMod.natCast_eq_zero_iff q (q*q)).mp hz'
      have hle := Nat.le_of_dvd (show 0 < q by omega) hd
      nlinarith
  · refine ⟨0, ?_, ?_⟩
    · simpa using hEq
    · simpa using hh

theorem greedy_one_prime {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    {q n : ℕ} (hq : 1 < q) (hn : 0 < n) (h : IsPrimitiveRoot (2 : ZMod q) n)
    (b c : A → ℕ) (s : Finset (A × ℕ)) :
    ∃ x : ℕ, s.card ≤ (2 * Fintype.card A * n) *
      (s.filter fun se => Blocks q x (binaryShift b c se.1 se.2)).card := by
  let tab : A × Fin n × Fin 2 → ℕ := fun a => binaryShift b c a.1 a.2.1 + q*a.2.2
  let cover : (A × Fin n × Fin 2) → Finset (A × ℕ) :=
    fun t => s.filter fun se => Blocks q (tab t) (binaryShift b c se.1 se.2)
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnon : (univ : Finset (A × Fin n × Fin 2)).Nonempty := univ_nonempty
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image univ (fun t => (cover t).card) hnon
  refine ⟨tab t, ?_⟩
  change s.card ≤ (2 * Fintype.card A * n) * (cover t).card
  have hall : s ⊆ univ.biUnion cover := by
    intro se hse
    obtain ⟨r,d,hB⟩ := exists_blocking_lift hq hn h b c se.1 se.2
    exact mem_biUnion.mpr ⟨⟨se.1,r,d⟩,mem_univ _,mem_filter.mpr ⟨hse,hB⟩⟩
  calc
    _ ≤ (univ.biUnion cover).card := card_le_card hall
    _ ≤ ∑ v : A × Fin n × Fin 2, (cover v).card := card_biUnion_le
    _ ≤ ∑ _v : A × Fin n × Fin 2, (cover t).card :=
      sum_le_sum htmax
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]


/-- Greedily use distinct primes, with the same upper bound on their periods.
The leftover size is at most C/(C+k) of the initial size, where k is the
number of primes and C is twice the number of arms times the period bound. -/
theorem greedy_many {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (b c : A → ℕ) (B : ℕ) (ord : ℕ → ℕ) (Q : List ℕ) (nodup : Q.Nodup)
    (hQ : ∀ q ∈ Q, 1 < q ∧ 0 < ord q ∧ ord q ≤ B ∧ IsPrimitiveRoot (2 : ZMod q) (ord q))
    (s : Finset (A × ℕ)) :
    let C := 2 * Fintype.card A * B
    ∃ a : ℕ → ℕ, ∃ r ⊆ s,
      (∀ e ∈ s, e ∉ r → ∃ q ∈ Q, Blocks q (a q) (binaryShift b c e.1 e.2)) ∧
      (C + Q.length)*r.card ≤ C*s.card := by
  let C := 2 * Fintype.card A * B
  change ∃ a : ℕ → ℕ, ∃ r ⊆ s,
    (∀ e ∈ s, e ∉ r → ∃ q ∈ Q, Blocks q (a q) (binaryShift b c e.1 e.2)) ∧
    (C + Q.length)*r.card ≤ C*s.card
  induction Q generalizing s with
  | nil => exact ⟨fun _ => 0,s,Subset.rfl,fun _ he h => (h he).elim,by simp⟩
  | cons q Q ih =>
    have hq := hQ q List.mem_cons_self
    obtain ⟨x,hx⟩ := greedy_one_prime hq.1 hq.2.1 hq.2.2.2 b c s
    let t := s.filter fun e => Blocks q x (binaryShift b c e.1 e.2)
    let left := SDiff.sdiff s t
    have hts : t ⊆ s := fun _ he => (mem_filter.mp he).1
    have hleft : left ⊆ s := fun _ he => (mem_sdiff.mp he).1
    have hC : s.card ≤ C*t.card := hx.trans <|
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq.2.2.1)
    obtain ⟨a,r,hr,hra,hbound⟩ := ih nodup.of_cons
      (fun q h => hQ q (List.mem_cons_of_mem _ h)) left
    have hrs : r ⊆ s := hr.trans hleft
    refine ⟨Function.update a q x, r, hrs, ?_, ?_⟩
    · intro e hes her
      by_cases het : e ∈ t
      · exact ⟨q,List.mem_cons_self,by simpa using (mem_filter.mp het).2⟩
      · obtain ⟨p,hp,hpB⟩ := hra e (mem_sdiff.mpr ⟨hes,het⟩) her
        have hneq : p ≠ q := by
          intro heq
          subst p
          exact (List.nodup_cons.mp nodup).1 hp
        exact ⟨p,List.mem_cons_of_mem _ hp,by simpa [Function.update_of_ne hneq] using hpB⟩
    · have hcnt : left.card + t.card = s.card := card_sdiff_add_card_eq_card hts
      have hrc : r.card ≤ C*t.card := (card_le_card hrs).trans hC
      calc
        _ = (C+Q.length)*r.card+r.card := by simp [Nat.add_mul, Nat.add_assoc]
        _ ≤ C*left.card+C*t.card := add_le_add hbound hrc
        _ = _ := by rw [← Nat.mul_add, hcnt]

end SunCyclotomic

namespace SunCyclotomic
open Finset
open scoped BigOperators

def scale (j : ℕ) : ℕ := 128^j

def scaleBlock (j : ℕ) : Finset ℕ :=
  (goodMultipliers (scale j)).filter fun m => scale (j-1) < m

theorem mem_scaleBlock_bounds {j m : ℕ} (hm : m ∈ scaleBlock j) :
    scale (j-1) < m ∧ m ≤ scale j := by
  obtain ⟨hg,hlt⟩ := mem_filter.mp hm
  have hu := (goodMultiplier_properties hg).2.1
  exact ⟨hlt,by omega⟩

theorem scaleBlock_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (scaleBlock j) (scaleBlock k) := by
  wlog h : j < k
  · exact (this hjk.symm (by omega)).symm
  refine Finset.disjoint_left.mpr fun m hm hk => ?_
  have ⟨_,hm'⟩ := mem_scaleBlock_bounds hm
  have ⟨hk',_⟩ := mem_scaleBlock_bounds hk
  have hle : scale j ≤ scale (k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (hk'.trans_le (hm'.trans hle)).false

theorem scaleBlock_lower {j : ℕ} (hj : 2 ≤ j) :
    scale j ≤ 100*(scaleBlock j).card := by
  have hj' : 128^2 ≤ scale j := Nat.pow_le_pow_right (by decide) hj
  have hc := goodMultipliers_count (scale j) (by norm_num at hj' ⊢; omega)
  have hsub : SDiff.sdiff (goodMultipliers (scale j)) (range (scale (j-1)+1)) =
      scaleBlock j := by
    ext m
    simp [scaleBlock]
  have hh := card_le_card_sdiff_add_card
    (s := goodMultipliers (scale j)) (t := range (scale (j-1)+1))
  rw [hsub, card_range] at hh
  have hcast : ((goodMultipliers (scale j)).card:ℚ) ≤
      (scaleBlock j).card + (scale (j-1):ℚ)+1 := by exact_mod_cast hh
  have he : scale j = 128*scale (j-1) := by
    unfold scale
    calc
      128^j = 128^((j-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_succ, mul_comm]
  have he' : (scale j : ℚ) = 128*(scale (j-1):ℚ) := by exact_mod_cast he
  have hlarge' : (16384 : ℚ) ≤ (scale j : ℚ) := by norm_num at hj'; exact_mod_cast hj'
  have hh' : (scale j : ℚ) ≤ 100*(scaleBlock j).card := by linarith
  exact_mod_cast hh'

/-- Each geometric scale gives distinct covering primes and contracts the
uncovered positions by a constant independent of that scale. -/
theorem greedy_scale {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (hA : Fintype.card A = 3)
    {j : ℕ} (hj : 2 ≤ j) {f : ℕ → ℕ}
    (hf : ∀ m ∈ scaleBlock j, (f m).Prime ∧ IsPrimitiveRoot (2 : ZMod (f m)) (101*m))
    (b c : A → ℕ) (s : Finset (A × ℕ)) :
    ∃ a : ℕ → ℕ, ∃ r ⊆ s,
      (∀ e ∈ s, e ∉ r → ∃ q ∈ (scaleBlock j).image f,
        Blocks q (a q) (binaryShift b c e.1 e.2)) ∧
      60601*r.card ≤ 60600*s.card := by
  let P := (scaleBlock j).image f
  have hfinj : Set.InjOn f (scaleBlock j : Set ℕ) := by
    intro m hm n hn h
    have h₁ := (hf m hm).2
    have h₂ := (hf n hn).2
    rw [h] at h₁
    have he := h₁.eq_orderOf.trans h₂.eq_orderOf.symm
    omega
  have hcard : P.card = (scaleBlock j).card := card_image_of_injOn hfinj
  classical
  let pre : ℕ → ℕ := fun p =>
    if h : ∃ m ∈ scaleBlock j, f m = p then Classical.choose h else 0
  let ord : ℕ → ℕ := fun p => 101*pre p
  have hQ (q : ℕ) (hq : q ∈ P.toList) :
      1 < q ∧ 0 < ord q ∧ ord q ≤ 101*scale j ∧ IsPrimitiveRoot (2 : ZMod q) (ord q) := by
    have hq' : q ∈ P := mem_toList.mp hq
    obtain ⟨m,hm,he⟩ := mem_image.mp hq'
    have he' : ∃ m ∈ scaleBlock j, f m = q := ⟨m,hm,he⟩
    have hpre : pre q ∈ scaleBlock j ∧ f (pre q) = q := by
      unfold pre
      rw [dif_pos he']
      exact Classical.choose_spec he'
    have hp := hf (pre q) hpre.1
    rw [hpre.2] at hp
    have hpos := (goodMultiplier_properties (mem_filter.mp hpre.1).1).1
    have hle := (mem_scaleBlock_bounds hpre.1).2
    exact ⟨hp.1.one_lt,by unfold ord; omega,by unfold ord; omega,hp.2⟩
  obtain ⟨a,r,hr,hcov,hsmall⟩ := greedy_many b c (101*scale j) ord P.toList
    (Finset.nodup_toList P) hQ s
  refine ⟨a,r,hr,?_,?_⟩
  · intro e he he'
    obtain ⟨q,hq,hblock⟩ := hcov e he he'
    exact ⟨q,mem_toList.mp hq,hblock⟩
  · have hsize : scale j ≤ 100*P.toList.length := by
      simpa [Finset.length_toList, hcard] using scaleBlock_lower hj
    simp only [hA] at hsmall
    have hsmall' : (606*scale j + P.toList.length)*r.card ≤ (606*scale j)*s.card := by
      simpa only [← Nat.mul_assoc, show 2*3*101 = 606 by decide] using hsmall
    have hpos : 0 < scale j := by unfold scale; positivity
    apply Nat.le_of_mul_le_mul_left (c := scale j) ?_ hpos
    have h1 := Nat.mul_le_mul_left 100 hsmall'
    have h2 := Nat.mul_le_mul_right r.card hsize
    nlinarith

end SunCyclotomic

namespace SunCyclotomic
open Finset
open scoped BigOperators

def coveringPrimes (f : ℕ → ℕ) (J : ℕ) : Finset ℕ :=
  (Icc 2 J).biUnion fun j => (scaleBlock j).image f

theorem cover_mem_primes {f J q} (hq : q ∈ coveringPrimes f J) :
    ∃ j, 2 ≤ j ∧ j ≤ J ∧ ∃ m ∈ scaleBlock j, f m = q := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hq
  obtain ⟨m,hm,he⟩ := mem_image.mp hp
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,m,hm,he⟩

theorem cover_count_le (f : ℕ → ℕ) (J : ℕ) :
    (coveringPrimes f J).card ≤ scale J := by
  have hsub : coveringPrimes f J ⊆ (Icc 1 (scale J)).image f := by
    intro q hq
    obtain ⟨j,_,hj,m,hm,rfl⟩ := cover_mem_primes hq
    have ⟨hlt,hle⟩ := mem_scaleBlock_bounds hm
    have hh : scale j ≤ scale J := Nat.pow_le_pow_right (by decide) hj
    exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨by omega,hle.trans hh⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

theorem cover_disjoint_step {f : ℕ → ℕ} {J : ℕ}
    (hf : ∀ j ≥ 2, ∀ m ∈ scaleBlock j, IsPrimitiveRoot (2 : ZMod (f m)) (101*m)) :
    Disjoint (coveringPrimes f J) ((scaleBlock (J+1)).image f) := by
  refine Finset.disjoint_left.mpr fun q hq hq' => ?_
  obtain ⟨j,hj,hj',m,hm,he⟩ := cover_mem_primes hq
  obtain ⟨m',hm',he'⟩ := mem_image.mp hq'
  have hp := hf j hj m hm
  have hp' := hf (J+1) (by omega) m' hm'
  rw [he] at hp
  rw [he'] at hp'
  have hvals := hp.eq_orderOf.trans hp'.eq_orderOf.symm
  have hh : m = m' := by omega
  rw [hh] at hm
  exact Finset.disjoint_left.mp (scaleBlock_disjoint (show j ≠ J+1 by omega)) hm hm'

private theorem coveringPrimes_succ {f : ℕ → ℕ} {J : ℕ} (hJ : 1 ≤ J) :
    coveringPrimes f (J+1) = coveringPrimes f J ∪ ((scaleBlock (J+1)).image f) := by
  unfold coveringPrimes
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 2 ≤ J+1 by omega), biUnion_insert]
  exact union_comm _ _

theorem covering_path {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (hA : Fintype.card A = 3) (b c : A → ℕ) (f : ℕ → ℕ)
    (hf : ∀ j ≥ 2, ∀ m ∈ scaleBlock j, (f m).Prime ∧ IsPrimitiveRoot (2 : ZMod (f m)) (101*m))
    (s : Finset (A × ℕ)) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ a : ℕ → ℕ, ∃ r ⊆ s,
      (∀ e ∈ s, e ∉ r →
        ∃ q ∈ coveringPrimes f J, Blocks q (a q) (binaryShift b c e.1 e.2)) ∧
      r.card * 60601^(J-1) ≤ s.card * 60600^(J-1) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    exact ⟨fun _ => 0,s,Subset.rfl,fun _ h h' => (h' h).elim,by simp⟩
  | succ J hJ ih =>
    obtain ⟨a,r,hr,hcov,hsmall⟩ := ih
    obtain ⟨aa,rr,hrr,hcc,hs⟩ := greedy_scale hA (show 2 ≤ J+1 by omega) (hf _ (by omega)) b c r
    let P := (scaleBlock (J+1)).image f
    let a' : ℕ → ℕ := fun q => if q ∈ P then aa q else a q
    have hd : Disjoint (coveringPrimes f J) P :=
      cover_disjoint_step (fun j hj m hm => (hf j hj m hm).2)
    refine ⟨a',rr,hrr.trans hr,?_,?_⟩
    · intro e he hnot
      by_cases her : e ∈ r
      · obtain ⟨q,hq,hqq⟩ := hcc e her hnot
        have hq' : q ∈ P := hq
        exact ⟨q,by rw [coveringPrimes_succ hJ]; exact mem_union_right _ hq',
          by simpa [a', hq'] using hqq⟩
      · obtain ⟨q,hq,hqq⟩ := hcov e he her
        have hq' : q ∉ P := fun h => Finset.disjoint_left.mp hd hq h
        exact ⟨q,by rw [coveringPrimes_succ hJ]; exact mem_union_left _ hq,
          by simpa [a', hq'] using hqq⟩
    · have hIndex : J+1-1 = (J-1)+1 := by omega
      rw [hIndex, pow_succ, pow_succ]
      calc
        _ = (60601*rr.card)*60601^(J-1) := by ring
        _ ≤ (60600*r.card)*60601^(J-1) := Nat.mul_le_mul_right _ hs
        _ = 60600*(r.card*60601^(J-1)) := by ring
        _ ≤ 60600*(s.card*60600^(J-1)) := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ring

end SunCyclotomic

namespace SunCyclotomic
open Finset
open scoped BigOperators

private theorem div_sq_of_div_norm {q : ℕ} (hp : q.Prime) (hmod : q % 8 = 5 ∨ q % 8 = 7)
    {x y : ℕ} (hd : q ∣ x ^ 2 + 2*y ^ 2) :
    q*q ∣ x^2 + 2*y^2 := by
  let : Fact q.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at h
  have hy : (y : ZMod q) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod q) := by
      refine ⟨(x : ZMod q) / y, ?_⟩
      field_simp [hne]
      linear_combination -h
    have hh := (ZMod.exists_sq_eq_neg_two_iff (p := q) (by omega)).1 hs
    omega
  have hx : (x : ZMod q) = 0 := by simpa [hy] using h
  obtain ⟨a, rfl⟩ := (ZMod.natCast_eq_zero_iff _ q).mp hx
  obtain ⟨b, rfl⟩ := (ZMod.natCast_eq_zero_iff _ q).mp hy
  exact ⟨a^2+2*b^2,by ring⟩

theorem nonrepresentation_of_cover (T : Finset ℕ) (a : ℕ → ℕ) (L : ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7))
    (hb : 32 * (∏ q ∈ T, q*q) ≤ 2^L)
    (hc : ∀ z w : ℕ, z < L → w < L →
      (z = 2 ∨ w = 1 ∨ w = 2 ∨ z ≤ 4 ∧ w ≤ 3) →
      ∃ q ∈ T, Blocks q (a q) (2^z + 3*2^w)) :
    ¬ (∀ n : ℕ, 3 < n → ∃ x y z w : ℕ, n = x^2+2*y^2+2^z+3*2^w) := by
  let mod q := if q = 2 then 32 else q*q
  let res q := if q = 2 then 31 else a q
  let Q := insert 2 T
  have h2T : 2 ∉ T := by intro h; have := (hT 2 h).2; omega
  have hprime (q : ℕ) (hq : q ∈ Q) : q.Prime := by
    rcases mem_insert.mp hq with rfl|h
    · exact Nat.prime_two
    · exact (hT q h).1
  have hnz (q : ℕ) (hq : q ∈ Q) : mod q ≠ 0 := by
    unfold mod
    split
    · decide
    · have := (hprime q hq).pos
      positivity
  have hco : (Q : Set ℕ).Pairwise (fun p q => (mod p).Coprime (mod q)) := by
    intro p hp q hq hpq
    have h := (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
    change (mod p).Coprime (mod q)
    by_cases hp2 : p = 2 <;> by_cases hq2 : q = 2
    · omega
    · subst p
      rw [show mod 2 = 2^5 by decide, show mod q = q^2 by simp [mod,hq2,sq]]
      exact h.pow 5 2
    · subst q
      rw [show mod p = p^2 by simp [mod,hp2,sq], show mod 2 = 2^5 by decide]
      exact h.pow 2 5
    · simpa [mod, hp2, hq2, sq] using h.pow 2 2
  let N := Nat.chineseRemainderOfFinset res mod Q hnz hco
  have hNlt := Nat.chineseRemainderOfFinset_lt_prod res mod hnz hco
  change (N : ℕ) < ∏ q ∈ Q, mod q at hNlt
  unfold Q at hNlt
  rw [prod_insert h2T] at hNlt
  have hprod : ∏ q ∈ T, mod q = ∏ q ∈ T, q*q := by
    apply prod_congr rfl
    intro q hq
    have hq2 : q ≠ 2 := by intro h; exact h2T (h ▸ hq)
    simp [mod,hq2]
  rw [hprod] at hNlt
  have hNlt' : (N : ℕ) < 2^L := hNlt.trans_le hb
  have h31 := N.property 2 (mem_insert_self ..)
  change (N : ℕ) ≡ 31 [MOD 32] at h31
  have h31' : (N : ℕ) % 32 = 31 := by exact h31
  have hN3 : 3 < (N : ℕ) := by omega
  intro hall
  obtain ⟨x,y,z,w,h⟩ := hall N hN3
  have hz : z < L := by
    by_contra! hh
    have hz' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have hw : w < L := by
    by_contra! hh
    have hw' := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    have hNge : 2^w ≤ (N : ℕ) := by
      rw [h]
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_left _ _)
    exact hNlt'.not_ge (hw'.trans hNge)
  have har := SunNormWitness.three_arms_31 h31' h
  obtain ⟨q,hq,hblock⟩ := hc z w hz hw har
  have hq2 : q ≠ 2 := by intro hi; exact h2T (hi ▸ hq)
  have hmod2 : (N : ℕ) ≡ a q [MOD q*q] := by
    simpa [mod,res,hq2] using N.property q (mem_insert_of_mem hq)
  have hmod1 : (N : ℕ) ≡ a q [MOD q] := hmod2.of_dvd (dvd_mul_right _ _)
  have he1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod1
  have he2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
  have key (r : ℕ) (hc : ((N : ℕ) : ZMod r) = ((2^z+3*2^w : ℕ) : ZMod r)) :
      r ∣ x^2+2*y^2 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    have hh := congrArg (fun n : ℕ => (n : ZMod r))
      (show (N : ℕ) = (x^2+2*y^2)+(2^z+3*2^w) by omega)
    rw [Nat.cast_add, hc] at hh
    exact add_right_cancel (hh.symm.trans (zero_add _).symm)
  have hd1 := key q (he1.trans hblock.1)
  have hd2 := div_sq_of_div_norm (hT q hq).1 (hT q hq).2 hd1
  apply hblock.2
  have hd0 := (ZMod.natCast_eq_zero_iff _ (q*q)).mpr hd2
  have hhe := congrArg (fun n : ℕ => (n : ZMod (q*q)))
    (show (N : ℕ) = (x^2+2*y^2)+(2^z+3*2^w) by omega)
  rw [Nat.cast_add, hd0, zero_add] at hhe
  exact he2.symm.trans hhe

end SunCyclotomic

namespace SunCyclotomic
open Filter
open scoped Topology

private noncomputable def rho : ℝ := 60600 / 60601

private noncomputable def budgetLoss (k : ℕ) : ℝ :=
  34440 * (((k:ℝ)+1)*rho^k) + 1120 * (1/128:ℝ)^k

private theorem budgetLoss_summable : Summable budgetLoss := by
  have ha := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := rho) (by norm_num [rho])
  have hb := summable_geometric_of_lt_one (r := rho)
    (by norm_num [rho]) (by norm_num [rho])
  have hc := summable_geometric_of_lt_one (r := (1/128:ℝ))
    (by norm_num) (by norm_num)
  have h₁ := ((ha.add hb).mul_left 34440).add (hc.mul_left 1120)
  have h₂ : budgetLoss = fun i : ℕ => 34440 *
      (((i:ℝ)^1)*rho^i+rho^i) +1120*(1/128:ℝ)^i := by
    funext i
    simp only [budgetLoss, pow_one, add_mul, one_mul]
  rwa [h₂]

theorem eventual_budget : ∃ J : ℕ, ∀ j ≥ J, 2 ≤ j ∧ ∀ rem : ℕ,
    rem*60601^(j-1) ≤ (615*(scale j)^2)*60600^(j-1) →
    56*j*(rem+20) ≤ (scale j)^2 := by
  have hlim := budgetLoss_summable.tendsto_atTop_zero
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨K+2,fun j hj => ⟨by omega,?_⟩⟩
  intro r hr
  let k := j-1
  let U := scale j
  have hjk : j = k+1 := by unfold k; omega
  have hk : K ≤ k := by unfold k; omega
  have hsmall := hK k hk
  have hUeq : (U:ℝ) = (128:ℝ)^(k+1) := by
    unfold U scale
    rw [hjk, Nat.cast_pow, Nat.cast_ofNat]
  have hUpos : 0 < (U:ℝ) := by rw [hUeq]; positivity
  have hreal : (r:ℝ)*60601^k ≤ (615*(U:ℝ)^2)*60600^k := by exact_mod_cast hr
  have hratio : (r:ℝ) ≤ (615*(U:ℝ)^2)*rho^k := by
    have hh := (le_div_iff₀ (by positivity : 0 < (60601:ℝ)^k)).mpr hreal
    simpa [rho, div_pow, mul_div_assoc] using hh
  have hkU : k+1 ≤ U := by
    have h₂ := (k+1).lt_two_pow_self.le
    rw [show U = 128^(k+1) by unfold U scale; rw [hjk]]
    exact h₂.trans (Nat.pow_le_pow_left (by decide) _)
  have hkU' : (k:ℝ)+1 ≤ U := by exact_mod_cast hkU
  have hsmallterm : ((k:ℝ)+1) ≤ (U:ℝ)^2 * (1/128:ℝ)^k := by
    refine hkU'.trans ?_
    have hprod : (U:ℝ) * (1/128:ℝ)^k = 128 := by
      rw [hUeq, pow_succ, div_pow, one_pow]
      field_simp
    rw [sq, mul_assoc, hprod]
    linarith
  have jcast : (j:ℝ) = (k:ℝ)+1 := by exact_mod_cast hjk
  have lem1 := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 56*((k:ℝ)+1) by positivity)
  have lem2 := mul_le_mul_of_nonneg_left hsmallterm (show 0 ≤ (1120:ℝ) by norm_num)
  have hmain : 56*(j:ℝ)*((r:ℝ)+20) ≤ (U:ℝ)^2 * budgetLoss k := by
    rw [jcast, budgetLoss]
    linear_combination lem1 + lem2
  have hlast : 56*(j:ℝ)*((r:ℝ)+20) ≤ (U:ℝ)^2 := hmain.trans <| calc
    _ ≤ (U:ℝ)^2*1 := mul_le_mul_of_nonneg_left hsmall.le (sq_nonneg _)
    _ = _ := mul_one _
  exact_mod_cast hlast

end SunCyclotomic

namespace SunCyclotomic
open Finset

private theorem patch_value (q s : ℕ) (hq : 1 < q) : Blocks q (s+q) s := by
  constructor
  · push_cast
    simp
  · push_cast
    intro hz
    have hz' : (q : ZMod (q*q)) = 0 := add_left_cancel (hz.trans (add_zero _).symm)
    have hd := (ZMod.natCast_eq_zero_iff q (q*q)).mp hz'
    have hle := Nat.le_of_dvd (show 0 < q by omega) hd
    nlinarith

theorem add_patches (P E R : Finset ℕ) (a : ℕ → ℕ) (hE : ∀ q ∈ E, 1 < q)
    (hsize : R.card ≤ (SDiff.sdiff E P).card) :
    ∃ Q ⊆ E, Disjoint P Q ∧ Q.card=R.card ∧ ∃ b : ℕ → ℕ,
      (∀ q ∈ P, b q = a q) ∧ (∀ s ∈ R, ∃ q ∈ Q, Blocks q (b q) s) := by
  classical
  have hcard : Fintype.card (↥R) ≤ Fintype.card (↥(SDiff.sdiff E P)) := by simpa using hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f (s : ↥R) : ℕ := (e s).val
  have hf : Function.Injective f := fun x y h => e.injective (Subtype.ext h)
  have hfmem (s : ↥R) : f s ∈ SDiff.sdiff E P := (e s).property
  let Q := R.attach.image f
  have hQ (q : ℕ) (hq : q ∈ Q) : q ∈ SDiff.sdiff E P := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hq
    exact hfmem s
  have hQE : Q ⊆ E := fun q hq => (mem_sdiff.mp (hQ q hq)).1
  have hQcard : Q.card = R.card := by
    rw [show Q = R.attach.image f by rfl, card_image_of_injective _ hf, card_attach]
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun q hp hq =>
    (mem_sdiff.mp (hQ q hq)).2 hp
  let b (q : ℕ) : ℕ := if h : ∃ s : ↥R, f s=q then (Classical.choose h).val+q else a q
  refine ⟨Q,hQE,hd,hQcard,b,?_,?_⟩
  · intro q hq
    have hnot : ¬∃ s : ↥R, f s=q := by
      rintro ⟨s,rfl⟩
      exact (mem_sdiff.mp (hfmem s)).2 hq
    exact dif_neg hnot
  · intro s hs
    let sr : ↥R := ⟨s,hs⟩
    let q := f sr
    have hqQ : q ∈ Q := mem_image.mpr ⟨sr,mem_attach _ _,rfl⟩
    have hq : ∃ s : ↥R, f s=q := ⟨sr,rfl⟩
    have hi : Classical.choose hq = sr := hf (Classical.choose_spec hq)
    have he : b q = s+q := by simpa only [b,dif_pos hq,hi] using (show sr.val+q=s+q by rfl)
    exact ⟨q,hqQ,he.symm ▸ patch_value q s (hE q (hQE hqQ))⟩

end SunCyclotomic

namespace SunCyclotomic
open Finset
open scoped BigOperators

private def armB (i : Fin 3) : ℕ := if i = 0 then 4 else if i = 1 then 6 else 12
private def armC (i : Fin 3) : ℕ := if i = 0 then 3 else 1

private def allShifts (L : ℕ) : Finset (Fin 3 × ℕ) := univ.product (range L)

private theorem card_allShifts (L : ℕ) : (allShifts L).card = 3*L := by
  simp [allShifts]

private def exceptions : Finset ℕ :=
  ((range 5).product (range 4)).image fun zw => 2^zw.1+3*2^zw.2

private def needsPatch (r : Finset (Fin 3 × ℕ)) : Finset ℕ :=
  r.image (fun ae => binaryShift armB armC ae.1 ae.2) ∪ exceptions

private theorem card_needsPatch (r : Finset (Fin 3 × ℕ)) : (needsPatch r).card ≤ r.card + 20 := by
  unfold needsPatch
  have he : exceptions.card ≤ 20 := by
    unfold exceptions
    exact card_image_le.trans (by simp)
  exact le_trans (card_union_le _ _) (add_le_add card_image_le he)

private theorem arm0 (w : ℕ) : binaryShift armB armC (0 : Fin 3) w = 2^2+3*2^w := by
  norm_num [binaryShift, armB, armC]

private theorem arm1 (z : ℕ) : binaryShift armB armC (1 : Fin 3) z = 2^z+3*2^1 := by
  have h : (1 : Fin 3) ≠ 0 := by decide
  norm_num [binaryShift, armB, armC, h, Nat.add_comm]

private theorem arm2 (z : ℕ) : binaryShift armB armC (2 : Fin 3) z = 2^z+3*2^2 := by
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [binaryShift, armB, armC, h0, h1, Nat.add_comm]

private theorem arm_mem (L : ℕ) (i : Fin 3) {e : ℕ} (he : e < L) : (i,e) ∈ allShifts L :=
  mem_product.mpr ⟨mem_univ _,mem_range.mpr he⟩

private theorem prod_bound (S : Finset ℕ) (B : ℕ) (hb : ∀ q ∈ S, q ≤ 2^B) :
    (∏ q ∈ S, q*q) ≤ 2^(2*B*S.card) := by
  calc
    _ ≤ ∏ _q ∈ S, (2^B)*(2^B) :=
      prod_le_prod' fun q hq => Nat.mul_le_mul (hb q hq) (hb q hq)
    _ = _ := by rw [prod_const, ← pow_add, ← pow_mul, two_mul]

theorem final_covered :
    ∃ (T : Finset ℕ) (a : ℕ → ℕ) (L : ℕ),
      (∀ q ∈ T, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7)) ∧
      32 * (∏ q ∈ T, q*q) ≤ 2^L ∧
      (∀ z w : ℕ, z < L → w < L →
        (z = 2 ∨ w = 1 ∨ w = 2 ∨ z ≤ 4 ∧ w ≤ 3) →
        ∃ q ∈ T, Blocks q (a q) (2^z + 3*2^w)) := by
  classical
  have coverChoice (m : ℕ) (h : ∃ j ≥ 2, m ∈ scaleBlock j) :
      ∃ q : ℕ, q.Prime ∧ (q%8=5 ∨ q%8=7) ∧ q < 2^(101*m) ∧
        IsPrimitiveRoot (2 : ZMod q) (101*m) := by
    obtain ⟨j,_,hm⟩ := h
    obtain ⟨h1,_,ho,hs,hg⟩ := goodMultiplier_properties (mem_filter.mp hm).1
    exact exists_inert_primitive h1 ho hs hg
  let f : ℕ → ℕ := fun m => if h : ∃ j ≥ 2, m ∈ scaleBlock j
    then Classical.choose (coverChoice m h) else 0
  have hf (j : ℕ) (hj : 2 ≤ j) (m : ℕ) (hm : m ∈ scaleBlock j) :
      (f m).Prime ∧ ((f m)%8=5 ∨ (f m)%8=7) ∧ (f m) < 2^(101*m) ∧
        IsPrimitiveRoot (2 : ZMod (f m)) (101*m) := by
    unfold f
    have hw : ∃ j ≥ 2, m ∈ scaleBlock j := ⟨j,hj,hm⟩
    rw [dif_pos hw]
    exact Classical.choose_spec (coverChoice m hw)
  obtain ⟨J,hJ⟩ := eventual_budget
  obtain ⟨j,hj,hE⟩ := patchPrimes_arbitrarily_large J
  have hj2 := (hJ j hj).1
  let U := scale j
  let L := 205*U^2
  let P := coveringPrimes f j
  let E := patchPrimes (patchCutoff j)
  have hUE : U^2 < E.card := by
    have hh : U^2 = (2^14)^j := by
      unfold U scale
      rw [pow_right_comm]
      norm_num
    rw [hh]
    exact hE
  obtain ⟨a,r,_,hcov,hsmall⟩ := covering_path (by decide : Fintype.card (Fin 3) = 3)
    armB armC f (fun j hj m hm => ⟨(hf j hj m hm).1,(hf j hj m hm).2.2.2⟩)
    (allShifts L) j (by omega)
  let R := needsPatch r
  have hrsize : R.card ≤ r.card+20 := card_needsPatch r
  have hcost : 56*j*(r.card+20) ≤ U^2 := by
    apply (hJ j hj).2
    rw [card_allShifts] at hsmall
    simpa only [L, ← Nat.mul_assoc, show 3*205 = 615 by decide] using hsmall
  have hRcost : 56*j*R.card ≤ U^2 := (Nat.mul_le_mul_left _ hrsize).trans hcost
  have hU2 : 2 ≤ U := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 128) (show 1 ≤ j by omega)
    simpa [U,scale] using (show 2 ≤ 128 by decide).trans h
  have hUadd : U+U ≤ U^2 := by
    simpa [pow_two,two_mul] using Nat.mul_le_mul_right U hU2
  have hRadd : R.card+R.card ≤ U^2 := by
    have hh := Nat.mul_le_mul_right R.card (show 2 ≤ 56*j by omega)
    simpa [two_mul] using hh.trans hRcost
  have hPcard : P.card ≤ U := cover_count_le f j
  have hRspace : R.card ≤ (SDiff.sdiff E P).card := by
    have he := card_le_card_sdiff_add_card (s := E) (t := P)
    omega
  have hEprime (q : ℕ) (hq : q ∈ E) : q.Prime ∧ q % 8 = 7 := (mem_filter.mp hq).2
  obtain ⟨Q,hQE,hdis,hQcard,b,hbP,hbR⟩ := add_patches P E R a
    (fun q hq => (hEprime q hq).1.one_lt) hRspace
  have hPfacts (q : ℕ) (hq : q ∈ P) :
      q.Prime ∧ (q%8=5 ∨ q%8=7) ∧ q ≤ 2^(101*U) := by
    obtain ⟨i,hi,hij,m,hm,rfl⟩ := cover_mem_primes hq
    have hp := hf i hi m hm
    have hmU := (mem_scaleBlock_bounds hm).2.trans (Nat.pow_le_pow_right (by decide) hij :
      scale i ≤ scale j)
    exact ⟨hp.1,hp.2.1,hp.2.2.1.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 101 hmU))⟩
  have hT (q : ℕ) (hq : q ∈ P ∪ Q) : q.Prime ∧ (q%8=5 ∨ q%8=7) := by
    rcases mem_union.mp hq with h|h
    · exact ⟨(hPfacts q h).1,(hPfacts q h).2.1⟩
    · exact ⟨(hEprime q (hQE h)).1,Or.inr (hEprime q (hQE h)).2⟩
  have hPprod : (∏ q ∈ P, q*q) ≤ 2^(202*U^2) := by
    apply (prod_bound P (101*U) (fun q h => (hPfacts q h).2.2)).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [show 2*(101*U) = 202*U by ring, pow_two]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (202*U) hPcard
  have hQprod : (∏ q ∈ Q, q*q) ≤ 2^(U^2) := by
    apply (prod_bound Q (28*j) ?_).trans
    · apply Nat.pow_le_pow_right (by decide)
      simpa [hQcard, ← Nat.mul_assoc] using hRcost
    · intro q hq
      have hg := mem_range.mp (mem_filter.mp (hQE hq)).1
      unfold patchCutoff at hg
      rw [pow_mul]
      exact hg.le
  have hPtotal : 32*(∏ q ∈ P ∪ Q, q*q) ≤ 2^L := by
    rw [prod_union hdis]
    calc
      _ ≤ 32*(2^(202*U^2)*2^(U^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hPprod hQprod)
      _ = 2^(5+202*U^2+U^2) := by
        rw [pow_add, pow_add]
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        unfold L
        have h := Nat.mul_le_mul hU2 hU2
        rw [← pow_two] at h
        omega)
  refine ⟨P ∪ Q,b,L,hT,hPtotal,?_⟩
  have bridge (i : Fin 3) {e : ℕ} (he : e < L) :
      ∃ q ∈ P ∪ Q, Blocks q (b q) (binaryShift armB armC i e) := by
    by_cases hmem : (i,e) ∈ r
    · have hneed : binaryShift armB armC i e ∈ R :=
        mem_union_left _ (mem_image.mpr ⟨(i,e),hmem,rfl⟩)
      obtain ⟨q,hq,h⟩ := hbR _ hneed
      exact ⟨q,mem_union_right _ hq,h⟩
    · obtain ⟨q,hq,h⟩ := hcov (i,e) (arm_mem L i he) hmem
      exact ⟨q,mem_union_left _ hq,by simpa only [hbP q hq] using h⟩
  intro z w hz hw hp
  rcases hp with rfl | rfl | rfl | ⟨hze,hwe⟩
  · simpa only [arm0] using bridge 0 hw
  · simpa only [arm1] using bridge 1 hz
  · simpa only [arm2] using bridge 2 hz
  · have hneed : 2^z+3*2^w ∈ R := by
      apply mem_union_right
      exact mem_image.mpr ⟨(z,w),
        mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩
    obtain ⟨q,hq,h⟩ := hbR _ hneed
    exact ⟨q,mem_union_right _ hq,h⟩

end SunCyclotomic

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302983.main) := by
  obtain ⟨T,a,L,hT,hB,hC⟩ := SunCyclotomic.final_covered
  exact SunCyclotomic.nonrepresentation_of_cover T a L hT hB hC
