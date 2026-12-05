import OMAStatements.S_oeis_a347293

/-!
# A347293: gcd sums as Dirichlet convolutions

Source: https://oeis.org/A347293
Shorter proof: @wadimiusz. First proof: @esracummings31-blip (pull request 36865).
Statement formalization: @esracummings31-blip.

Write `h = μ ⋆ f`, so that `f g = ∑_{d ∣ g} h d` by Möbius inversion. Swapping
the sums, `h d` is counted once for every pair `(x, y)` modulo `n` with
`d ∣ 1 + x*y`. That condition only depends on `x, y` modulo `d`, so the count
is `(n/d)^2` times the number of pairs modulo `d` with `x*y = -1`. Such an `x`
is a unit and `y = -x⁻¹`, so there are `φ d` pairs. Multiplicativity follows
because the right side is a Dirichlet convolution of multiplicative functions,
and the row sums are the case `f = id`, where `μ ⋆ id = φ`.
-/

namespace A347293

open Finset

/-- Reindex a sum over `Icc 1 n` as a sum over `range n`. -/
lemma sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ Icc 1 n, g i = ∑ x ∈ range n, g (x + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A sum over `range (d*q)` of a function of `x % d` is `q` copies of one period. -/
lemma sum_range_mul_mod {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d q : ℕ) :
    ∑ x ∈ range (d * q), g (x % d) = q • ∑ u ∈ range d, g u := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hu)]

/-- Divisibility of `1 + x*y` by `d` only depends on `x` and `y` modulo `d`. -/
lemma dvd_iff_mod (d x y : ℕ) : d ∣ 1 + x * y ↔ d ∣ 1 + (x % d) * (y % d) := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp [ZMod.natCast_mod]

/-- For a fixed `u`, the equation `u*v = -1` modulo `d` has one solution `v < d`
if `u` is a unit modulo `d`, and none otherwise. -/
lemma count_row (d u : ℕ) (hd : 0 < d) :
    ∑ v ∈ range d, (if d ∣ 1 + u * v then 1 else 0) = if d.Coprime u then 1 else 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  split_ifs with hc
  · set U : (ZMod d)ˣ := ZMod.unitOfCoprime u hc.symm with hU
    have hu : ((U : (ZMod d)ˣ) : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime u hc.symm
    have key : ∀ v : ℕ, d ∣ 1 + u * v ↔ (v : ZMod d) = -((U⁻¹ : (ZMod d)ˣ) : ZMod d) := by
      intro v
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [← hu]
      constructor
      · intro h
        linear_combination ((U⁻¹ : (ZMod d)ˣ) : ZMod d) * h - (v : ZMod d) * U.inv_mul
      · intro h
        linear_combination ((U : (ZMod d)ˣ) : ZMod d) * h - U.mul_inv
    rw [Finset.sum_eq_single (-((U⁻¹ : (ZMod d)ˣ) : ZMod d)).val]
    · rw [if_pos ((key _).mpr (ZMod.natCast_zmod_val _))]
    · intro v hv hne
      rw [if_neg]
      intro h
      apply hne
      rw [← (key v).mp h, ZMod.val_cast_of_lt (Finset.mem_range.mp hv)]
    · intro h
      exact absurd (Finset.mem_range.mpr (ZMod.val_lt _)) h
  · refine Finset.sum_eq_zero fun v _ => if_neg fun h => hc ?_
    have h1 : Nat.gcd d u ∣ 1 + u * v := (Nat.gcd_dvd_left d u).trans h
    have h2 : Nat.gcd d u ∣ u * v := (Nat.gcd_dvd_right d u).mul_right v
    have h3 : Nat.gcd d u ∣ 1 := (Nat.dvd_add_left h2).mp h1
    exact Nat.dvd_one.mp h3

/-- The pairs `(u, v)` modulo `d` with `d ∣ 1 + u*v` are counted by `φ d`. -/
lemma count_mod (d : ℕ) (hd : 0 < d) :
    ∑ u ∈ range d, ∑ v ∈ range d, (if d ∣ 1 + u * v then 1 else 0) = Nat.totient d := by
  rw [Finset.sum_congr rfl fun u _ => count_row d u hd, Nat.totient_eq_card_coprime,
    Finset.card_filter]

/-- The pairs `(x, y)` modulo `d*q` with `d ∣ 1 + x*y` are counted by `q^2 * φ d`. -/
lemma count (d q : ℕ) (hd : 0 < d) :
    ∑ x ∈ range (d * q), ∑ y ∈ range (d * q), (if d ∣ 1 + x * y then 1 else 0) =
      q ^ 2 * Nat.totient d := by
  have h1 : ∀ x, ∑ y ∈ range (d * q), (if d ∣ 1 + x * y then 1 else 0) =
      q • ∑ v ∈ range d, (if d ∣ 1 + (x % d) * v then 1 else 0) := by
    intro x
    have h2 := sum_range_mul_mod (fun v => if d ∣ 1 + (x % d) * v then 1 else 0) d q
    beta_reduce at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun y _ => if_congr (dvd_iff_mod d x y) rfl rfl
  have h3 := sum_range_mul_mod
    (fun u => ∑ v ∈ range d, (if d ∣ 1 + u * v then 1 else 0)) d q
  beta_reduce at h3
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.smul_sum, h3, count_mod d hd]
  simp only [smul_eq_mul]
  ring

/-- `h = μ ⋆ f`, written as in the statement. -/
noncomputable def H (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * f (d / e)

/-- Möbius inversion: `f g = ∑_{d ∣ g} h d`. -/
lemma moebius_inv (f : ℕ → ℂ) (g : ℕ) (hg : 0 < g) : ∑ d ∈ g.divisors, H f d = f g := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun d => H f d) (g := f)).mpr (fun n _ => ?_) g hg
  unfold H
  exact Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * f b)

/-- `f (gcd m n)` as a sum over the divisors of `n` that divide `m`. -/
lemma expand (f : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (m : ℕ) :
    f (Nat.gcd m n) = ∑ d ∈ n.divisors, if d ∣ m then H f d else 0 := by
  rw [← moebius_inv f _ (Nat.gcd_pos_of_pos_right m hn), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  have h1 : Nat.gcd m n ≠ 0 := (Nat.gcd_pos_of_pos_right m hn).ne'
  have h2 : n ≠ 0 := hn.ne'
  tauto

/-- Part (1) of the statement. -/
lemma part1 (f : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, ∑ k ∈ Icc 1 n, f (Nat.gcd (1 + (i - 1) * (k - 1)) n) =
      ∑ d ∈ n.divisors, (((n / d) ^ 2 : ℕ) : ℂ) * ((Nat.totient d : ℂ) * H f d) := by
  have hn' : 0 < n := hn
  simp only [sum_Icc_eq_sum_range, Nat.add_sub_cancel]
  simp only [expand f n hn']
  calc ∑ x ∈ range n, ∑ y ∈ range n, ∑ d ∈ n.divisors, (if d ∣ 1 + x * y then H f d else 0)
      = ∑ x ∈ range n, ∑ d ∈ n.divisors, ∑ y ∈ range n,
          (if d ∣ 1 + x * y then H f d else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.sum_comm
    _ = ∑ d ∈ n.divisors, ∑ x ∈ range n, ∑ y ∈ range n,
          (if d ∣ 1 + x * y then H f d else 0) := Finset.sum_comm
    _ = ∑ d ∈ n.divisors, (((n / d) ^ 2 : ℕ) : ℂ) * ((Nat.totient d : ℂ) * H f d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have hc := count d (n / d) hd0
        rw [Nat.mul_div_cancel' hdn] at hc
        have e : ∀ x y : ℕ, (if d ∣ 1 + x * y then H f d else 0) =
            ((if d ∣ 1 + x * y then 1 else 0 : ℕ) : ℂ) * H f d := by
          intro x y
          split_ifs <;> simp
        simp only [e, ← Finset.sum_mul, ← Nat.cast_sum, hc]
        push_cast
        ring

/-! ### Multiplicativity -/

/-- `f`, as an arithmetic function. -/
noncomputable def Fc (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, if_pos rfl⟩

/-- `φ`, as a complex arithmetic function. -/
noncomputable def Phi : ArithmeticFunction ℂ := ⟨fun n => (Nat.totient n : ℂ), by simp⟩

/-- `n ↦ n^2`, as a complex arithmetic function. -/
noncomputable def Sq : ArithmeticFunction ℂ := ⟨fun n => ((n ^ 2 : ℕ) : ℂ), by simp⟩

/-- `μ`, as a complex arithmetic function. -/
noncomputable def Mu : ArithmeticFunction ℂ := (ArithmeticFunction.moebius : ArithmeticFunction ℂ)

/-- The right side of part (1), as an arithmetic function. -/
noncomputable def G (f : ℕ → ℂ) : ArithmeticFunction ℂ := Sq * (Phi.pmul (Mu * Fc f))

lemma conv_apply (f : ℕ → ℂ) (d : ℕ) : (Mu * Fc f) d = H f d := by
  rw [ArithmeticFunction.mul_apply]
  refine (Nat.sum_divisorsAntidiagonal (fun a b => Mu a * Fc f b)).trans ?_
  unfold H
  refine Finset.sum_congr rfl fun e he => ?_
  have hpos : 0 < d / e := Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_mem_divisors he)
  simp [Mu, Fc, hpos.ne']

lemma G_apply (f : ℕ → ℂ) (n : ℕ) :
    G f n = ∑ d ∈ n.divisors, (((n / d) ^ 2 : ℕ) : ℂ) * ((Nat.totient d : ℂ) * H f d) := by
  unfold G
  rw [ArithmeticFunction.mul_apply]
  refine (Nat.sum_divisorsAntidiagonal' (fun a b => Sq a * (Phi.pmul (Mu * Fc f)) b)).trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  show Sq (n / d) * (Phi.pmul (Mu * Fc f)) d = _
  rw [ArithmeticFunction.pmul_apply, conv_apply]
  simp [Sq, Phi]

lemma Fc_mult (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) : (Fc f).IsMultiplicative := by
  refine ⟨by simp [Fc, h1], fun {m n} hmn => ?_⟩
  simp only [Fc, ArithmeticFunction.coe_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  rw [if_neg (Nat.mul_pos hm0 hn0).ne', if_neg hm0.ne', if_neg hn0.ne', hm m n hmn]

lemma G_mult (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) : (G f).IsMultiplicative := by
  have hSq : Sq.IsMultiplicative :=
    ⟨by simp [Sq], fun {m n} _ => by simp [Sq, mul_pow]⟩
  have hPhi : Phi.IsMultiplicative :=
    ⟨by simp [Phi], fun {m n} h => by simp [Phi, Nat.totient_mul h]⟩
  have hMu : Mu.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  exact hSq.mul (hPhi.pmul (hMu.mul (Fc_mult f h1 hm)))

/-! ### Row sums -/

lemma H_id (d : ℕ) (hd : 0 < d) : H (fun g => (g : ℂ)) d = (Nat.totient d : ℂ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun k => (Nat.totient k : ℂ)) (g := fun k => (k : ℂ))).mp
    (fun k _ => by exact_mod_cast Nat.sum_totient k) d hd
  beta_reduce at key
  rw [← key]
  unfold H
  exact (Nat.sum_divisorsAntidiagonal
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (b : ℂ))).symm

lemma part3 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, ∑ i ∈ Icc 1 n, Nat.gcd (1 + (i - 1) * (k - 1)) n =
      ∑ d ∈ n.divisors, (n / d) ^ 2 * (Nat.totient d) ^ 2 := by
  have h := part1 (fun g => (g : ℂ)) n hn
  have h2 : ∑ d ∈ n.divisors, (((n / d) ^ 2 : ℕ) : ℂ) *
        ((Nat.totient d : ℂ) * H (fun g => (g : ℂ)) d) =
      ∑ d ∈ n.divisors, (((n / d) ^ 2 * (Nat.totient d) ^ 2 : ℕ) : ℂ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [H_id d (Nat.pos_of_mem_divisors hd)]
    push_cast
    ring
  rw [h2] at h
  rw [Finset.sum_comm]
  exact_mod_cast h

end A347293

theorem OMA.solution : type_of% @OMA.S_oeis_a347293.main := by
  refine ⟨fun f n hn => A347293.part1 f n hn, fun f ⟨h1, hm⟩ => ⟨?_, ?_⟩,
    fun n hn => A347293.part3 n hn⟩
  · simp [h1]
  · intro m n hm1 hn1 hmn
    rw [A347293.part1 f (m * n) (Nat.mul_pos hm1 hn1), A347293.part1 f m hm1,
      A347293.part1 f n hn1, ← A347293.G_apply f (m * n), ← A347293.G_apply f m,
      ← A347293.G_apply f n]
    exact (A347293.G_mult f h1 hm).map_mul_of_coprime hmn
