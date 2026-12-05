import OMAStatements.S_oeis_a240672

namespace Proof_S_oeis_a240672

/-- Adding a number below the first nonzero place of a multiple of a base power
adds the two digit sums. -/
private theorem digitSum_add {b k x y : ℕ} (hb : 1 < b)
    (hx : b ^ k ∣ x) (hy : y < b ^ k) :
    (Nat.digits b (x + y)).sum = (Nat.digits b x).sum + (Nat.digits b y).sum := by
  obtain ⟨m, rfl⟩ := hx
  by_cases hm : m = 0
  · simp [hm]
  have hmpos := Nat.pos_of_ne_zero hm
  have hlen := (Nat.digits_length_le_iff hb y).mpr hy
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlen
  rw [add_comm (b ^ _ * m) y, ← Nat.digits_append_zeroes_append_digits hb hmpos,
    Nat.digits_base_pow_mul hb hmpos]
  simp [List.sum_append, add_comm]

private def exponent (p n : ℕ) : ℕ := n.factorial.factorization p

/-- Legendre's digit-sum formula gives exact additivity at the same boundaries. -/
private theorem exponent_add {p k x y : ℕ} (hp : p.Prime)
    (hx : p ^ k ∣ x) (hy : y < p ^ k) :
    exponent p (x + y) = exponent p x + exponent p y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  simp only [exponent, Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp,
    digitSum_add hp.one_lt hx hy]
  have hx' := Nat.digit_sum_le p x
  have hy' := Nat.digit_sum_le p y
  omega

/-- A return-to-zero criterion. A single positive shift acts by translation on
the finite set of values attained at positive indices. -/
private theorem exists_pos_eq_zero {G : Type*} [Finite G] [AddGroup G] (f : ℕ → G)
    (h : ∀ b : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ t ≤ b, f (n + t) = f n + f t) :
    ∃ n : ℕ, 0 < n ∧ f n = 0 := by
  classical
  let S : Set G := {g | ∃ t : ℕ, 0 < t ∧ f t = g}
  let _ : Fintype S := Fintype.ofFinite S
  have hw (g : S) : ∃ t : ℕ, 0 < t ∧ f t = (g : G) := g.property
  choose index hpos hindex using hw
  let bound := (Finset.univ : Finset S).sup index
  obtain ⟨n, hn, hadd⟩ := h bound
  let shift (g : S) : S := by
    refine ⟨f n + g, n + index g, by omega, ?_⟩
    have hle : index g ≤ bound := Finset.le_sup (Finset.mem_univ g)
    rw [hadd _ hle, hindex g]
  have hinj : Function.Injective shift := by
    intro x y hxy
    apply Subtype.ext
    have he : f n + (x : G) = f n + (y : G) := congrArg Subtype.val hxy
    exact add_left_cancel he
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective hinj (⟨f n, n, hn, rfl⟩ : S)
  refine ⟨index g, hpos g, (hindex g).trans ?_⟩
  have he : f n + (g : G) = f n := congrArg Subtype.val hg
  exact add_left_cancel (he.trans (add_zero (f n)).symm)

private def primePowerProduct {ι : Type*} [Fintype ι] (p : ι → ℕ) (k : ℕ) : ℕ :=
  ∏ i, p i ^ k

private theorem primePowerProduct_pos {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (k : ℕ) : 0 < primePowerProduct p k :=
  Finset.prod_pos fun i _ => pow_pos (hp i).pos k

private theorem dvd_primePowerProduct {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (k : ℕ) (i : ι) : p i ^ k ∣ primePowerProduct p k :=
  Finset.dvd_prod_of_mem (fun j => p j ^ k) (Finset.mem_univ i)

private theorem mul_lt_pow {p M t b : ℕ} (hp : 1 < p) (ht : t ≤ b) :
    M * t < p ^ (M * b + 1) :=
  ((Nat.mul_le_mul_left M ht).trans (Nat.le_succ _)).trans_lt (Nat.lt_pow_self hp)

private theorem exists_exponents_dvd {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (M k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, 2 ^ k ∣ exponent (p i) (M * n) := by
  let _ : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let f (n : ℕ) (i : ι) : ZMod (2 ^ k) := exponent (p i) (M * n)
  obtain ⟨n, hn, hz⟩ := exists_pos_eq_zero f (by
    intro b
    let D := primePowerProduct p (M * b + 1)
    refine ⟨D, primePowerProduct_pos hp _, ?_⟩
    intro t ht
    funext i
    have hd : p i ^ (M * b + 1) ∣ M * D :=
      dvd_mul_of_dvd_right (dvd_primePowerProduct p _ i) M
    have he := exponent_add (hp i) hd (mul_lt_pow (M := M) (hp i).one_lt ht)
    simp only [f, Pi.add_apply, Nat.mul_add, he, Nat.cast_add])
  refine ⟨n, hn, fun i => (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  exact congrFun hz i

private theorem exists_evil_exponents {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, OMA.S_oeis_a240672.IsEvil (exponent (p i) (2 * n)) := by
  let f (n : ℕ) (i : ι) : ZMod 2 := (Nat.digits 2 (exponent (p i) (2 * n))).sum
  obtain ⟨n, hn, hz⟩ := exists_pos_eq_zero f (by
    intro b
    let k := 2 * b + 1
    let D := primePowerProduct p k
    obtain ⟨m, hm, hmdiv⟩ := exists_exponents_dvd hp (2 * D) k
    refine ⟨D * m, Nat.mul_pos (primePowerProduct_pos hp _) hm, ?_⟩
    intro t ht
    funext i
    have hd : p i ^ k ∣ 2 * (D * m) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_primePowerProduct p k i) m) 2
    have he := exponent_add (hp i) hd (mul_lt_pow (M := 2) (hp i).one_lt ht)
    have hsmall : exponent (p i) (2 * t) < 2 ^ k :=
      ((Nat.factorization_factorial_le_div_pred (hp i) _).trans
        (Nat.div_le_self _ _)).trans_lt (mul_lt_pow (M := 2) (by decide) ht)
    have hbig : 2 ^ k ∣ exponent (p i) (2 * (D * m)) := by
      rw [← Nat.mul_assoc]
      exact hmdiv i
    simp only [f, Pi.add_apply, Nat.mul_add, he,
      digitSum_add (by decide : 1 < (2 : ℕ)) hbig hsmall, Nat.cast_add])
  exact ⟨n, hn, fun i => ZMod.natCast_eq_zero_iff_even.mp (congrFun hz i)⟩

private theorem exists_odious_exponent {n : ℕ} (hn : 0 < n) :
    ∃ i : ℕ, ¬ OMA.S_oeis_a240672.IsEvil (exponent (Nat.nth Nat.Prime i) (2 * n)) := by
  obtain ⟨q, hq, hnq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul n (Nat.ne_of_gt hn)
  have hsmall : 2 * n - q < q ^ 1 := by
    rw [pow_one]
    omega
  have hqexp : exponent q q = 1 := by
    simpa [exponent] using Nat.factorization_factorial_mul (n := 1) hq
  have hrest : exponent q (2 * n - q) = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by simpa using hsmall)
  have he : exponent q (2 * n) = 1 := by
    calc
      exponent q (2 * n) = exponent q (q + (2 * n - q)) := by
        rw [Nat.add_sub_of_le hqn]
      _ = exponent q q + exponent q (2 * n - q) :=
        exponent_add hq (by simp) hsmall
      _ = 1 := by rw [hqexp, hrest, add_zero]
  refine ⟨Nat.count Nat.Prime q, ?_⟩
  rw [Nat.nth_count hq, he]
  change ¬ Even (Nat.digits 2 1).sum
  decide

theorem unbounded (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ B < OMA.S_oeis_a240672.a n := by
  let p (i : Fin (B + 1)) := Nat.nth Nat.Prime i.val
  have hp (i : Fin (B + 1)) : (p i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  obtain ⟨n, hn, hev⟩ := exists_evil_exponents hp
  refine ⟨n, hn, ?_⟩
  let S : Set ℕ := {i | ¬ OMA.S_oeis_a240672.IsEvil (exponent (Nat.nth Nat.Prime i) (2 * n))}
  have hS : S.Nonempty := exists_odious_exponent hn
  have hmin : sInf S ∈ S := Nat.sInf_mem hS
  change B < sInf S
  by_contra! hle
  exact hmin (hev ⟨sInf S, Nat.lt_succ_of_le hle⟩)

end Proof_S_oeis_a240672

theorem OMA.solution : type_of% @OMA.S_oeis_a240672.main := by
  exact Proof_S_oeis_a240672.unbounded
