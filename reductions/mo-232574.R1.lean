import OMAStatements.S_mo_232574

/-!
Every ordered representation of a nonexceptional integer by a cubic gives a signed
divisor of an affine function of that integer, and a choice of ordering for its two
coordinates reconstructs the pair. @perturbedmuffin identified the cubic divisor
argument in the desk notes, and @zhoubobby gave a divisor bound for polynomials
that become odd after subtracting their constant term.

Further, each representation for a compositional polynomial lifts a representation
for its outer polynomial, with multiplicity at most the square of the inner degree.
-/

-- Credit: @n1stal
namespace OMA.R_mo_232574_R1

private lemma cubic_count (f : Polynomial ℤ) (hf : f.natDegree = 3) (n : ℕ) :
    let a := f.coeff 3
    let b := f.coeff 2
    let c := f.coeff 1
    let d := f.coeff 0
    let T := 27*a^2*n - 2*(27*a^2*d - 9*a*b*c + 2*b^3)
    let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
    T ≠ 0 → S.Finite ∧ S.ncard ≤ 4 * T.natAbs.divisors.card := by
  intro a b c d T S nonzero
  classical
  have ha : a ≠ 0 := by
    change f.coeff 3 ≠ 0
    rw [← hf]
    rw [f.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hf)
  have eval (x : ℤ) : f.eval x = a*x^3+b*x^2+c*x+d := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 4)]
    simp [Finset.sum_range_succ, a, b, c, d]
    ring
  let u (x : ℤ) := 3*a*x+b
  let sum (p : ℤ × ℤ) := u p.1 + u p.2
  let Q (p : ℤ × ℤ) := (u p.1)^2-u p.1*u p.2+(u p.2)^2 + (9*a*c-3*b^2)
  have fac (p : S) : sum p.val * Q p.val = T := by
    obtain ⟨⟨x,y⟩, hp⟩ := p
    change f.eval x + f.eval y = ↑n at hp
    rw [eval, eval] at hp
    dsimp [sum, Q, u, T]
    rw [← hp]
    ring
  let code (p : S) : ↑T.natAbs.divisors × Bool × Bool :=
    (⟨(sum p.val).natAbs, Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨_, (fac p).symm⟩, by simpa using nonzero⟩⟩,
     decide (sum p.val < 0), decide (u p.val.1 ≤ u p.val.2))
  have inject : Function.Injective code := by
    intro x y he
    have ab : (sum x.val).natAbs = (sum y.val).natAbs := congrArg (fun z => z.1.val) he
    have sg : (sum x.val < 0) ↔ (sum y.val < 0) := by simpa [code] using congrArg (fun z => z.2.1) he
    have order : (u x.val.1 ≤ u x.val.2) ↔ (u y.val.1 ≤ u y.val.2) := by simpa [code] using congrArg (fun z => z.2.2) he
    have same : sum x.val = sum y.val := by rcases Int.natAbs_eq_natAbs_iff.mp ab with h | h <;> omega
    have hx : sum x.val ≠ 0 := by intro hz; have e := fac x; rw [hz, zero_mul] at e; exact nonzero e.symm
    have qeq : Q x.val = Q y.val := mul_left_cancel₀ hx (by rw [fac, same, fac])
    have s := same
    dsimp [sum] at s
    dsimp [Q] at qeq
    have squares : (u x.val.1 - u x.val.2)^2 = (u y.val.1 - u y.val.2)^2 := by
      nlinarith [congrArg (fun z : ℤ => z^2) s]
    have delta : u x.val.1 - u x.val.2 = u y.val.1 - u y.val.2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with e | e <;> omega
    have injU : Function.Injective u := by
      intro z w eqn
      apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ) ≠ 0) ha)
      unfold u at eqn
      omega
    exact Subtype.ext (Prod.ext (injU (by omega)) (injU (by omega)))
  have : Finite S := Finite.of_injective code inject
  refine ⟨Set.toFinite S, ?_⟩
  have h := Nat.card_le_card_of_injective code inject
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_finsetCard] at h
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  simpa only [two, Nat.card_coe_set_eq, mul_comm] using h

private lemma composed_count (g h : Polynomial ℤ) (hh : 1 < h.natDegree) (n : ℕ)
    (finite : {p : ℤ × ℤ | g.eval p.1 + g.eval p.2 = (n:ℤ)}.Finite) :
    let S := {p : ℤ × ℤ | (g.comp h).eval p.1 + (g.comp h).eval p.2 = (n:ℤ)}
    S.Finite ∧ S.ncard ≤ h.natDegree^2 * {p : ℤ × ℤ | g.eval p.1 + g.eval p.2 = (n:ℤ)}.ncard := by
  intro S
  classical
  let E (v : ℤ) := (h - Polynomial.C v).roots.toFinset
  let lifts (p : ℤ × ℤ) := E p.1 ×ˢ E p.2
  let T := finite.toFinset.biUnion lifts
  have root (x : ℤ) : x ∈ E (h.eval x) := by
    have nz : h - Polynomial.C (h.eval x) ≠ 0 := by
      intro eqn
      have := congrArg Polynomial.natDegree eqn
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_zero] at this
      omega
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (by simp [Polynomial.IsRoot]))
  have sub : S ⊆ (T : Set (ℤ × ℤ)) := by
    intro p hp
    change p ∈ finite.toFinset.biUnion lifts
    apply Finset.mem_biUnion.mpr
    refine ⟨(h.eval p.1, h.eval p.2), (finite.mem_toFinset).mpr ?_, Finset.mem_product.mpr ⟨root _, root _⟩⟩
    simpa [S, Polynomial.eval_comp] using hp
  have card (v : ℤ) : (E v).card ≤ h.natDegree := by
    calc (E v).card ≤ (h - Polynomial.C v).roots.card := Multiset.toFinset_card_le _
      _ ≤ _ := by simpa only [Polynomial.natDegree_sub_C] using (h - Polynomial.C v).card_roots'
  refine ⟨T.finite_toSet.subset sub, ?_⟩
  calc S.ncard ≤ (T : Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard sub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset _
    _ ≤ ∑ p ∈ finite.toFinset, (lifts p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ finite.toFinset, h.natDegree^2 := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [lifts, Finset.card_product, pow_two] using Nat.mul_le_mul (card p.1) (card p.2)
    _ = _ := by simp [Nat.mul_comm, Set.ncard_eq_toFinset_card _ finite]

private lemma affine_divisor_bound
    (h : ∀ n b : ℕ, n ≠ 0 → 0 < b → n.divisors.card ^ b ≤ (b^b)^(2^b) * n)
    (A B : ℤ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      A*(n:ℤ)+B ≠ 0 ∧ (((A*(n:ℤ)+B).natAbs.divisors.card : ℕ) : ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1/ε)
  have bpos : 0 < b := by
    have hb' : (0:ℝ) < b := lt_trans (by positivity) hb
    exact_mod_cast hb'
  have eb : 1 ≤ ε*(b:ℝ) := by have := (div_lt_iff₀ hε).mp hb; linarith
  let D := (b^b)^(2^b) * (A.natAbs + B.natAbs + 1)
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, by exact_mod_cast Dpos, B.natAbs+1, by omega, ?_⟩
  intro n hn
  have nn : 1 ≤ n := by omega
  have lower : (n:ℤ) ≤ A*(n:ℤ) := by simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) (show (0:ℤ) ≤ n by positivity)
  have absB : -B ≤ (B.natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
  have nz : A*(n:ℤ)+B ≠ 0 := by omega
  refine ⟨nz, ?_⟩
  let M := (A*(n:ℤ)+B).natAbs
  have bound : M ≤ (A.natAbs+B.natAbs+1)*n := by
    have add := Int.natAbs_add_le (A*(n:ℤ)) B
    rw [Int.natAbs_mul] at add
    simp only [Int.natAbs_natCast] at add
    dsimp [M]
    nlinarith [Nat.mul_le_mul_left B.natAbs nn]
  have hb' := (h M b (by simpa [M] using nz) bpos).trans (Nat.mul_le_mul_left _ bound)
  have hb'' : M.divisors.card ^ b ≤ D*n := by simpa only [D, Nat.mul_assoc] using hb'
  have nreal : (1:ℝ) ≤ n := by exact_mod_cast nn
  have dreal : (1:ℝ) ≤ D := by exact_mod_cast Dpos
  have power : (n:ℝ) ≤ (n:ℝ)^(ε*(b:ℝ)) := by simpa using Real.rpow_le_rpow_of_exponent_le nreal eb
  apply le_of_pow_le_pow_left₀ bpos.ne' (by positivity)
  calc (M.divisors.card:ℝ)^b ≤ (D:ℝ)*n := by exact_mod_cast hb''
    _ ≤ (D:ℝ)^b * (n:ℝ)^(ε*(b:ℝ)) := mul_le_mul (le_self_pow₀ dreal bpos.ne') power (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast (by positivity)]

/-- A uniform elementary divisor-count estimate. -/
def H1 : Prop := ∀ n b : ℕ, n ≠ 0 → 0 < b → n.divisors.card ^ b ≤ (b^b)^(2^b) * n

/-- The irreducible cases under polynomial composition, excluding all cubics. -/
def H2 : Prop := ∀ f : Polynomial ℤ, 1 < f.natDegree → f.natDegree ≠ 3 →
  (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n:ℤ)}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (n:ℝ)^ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_232574.main := by
  intro divisors core f hf
  classical
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | h k ih =>
    intro ε hε
    by_cases cub : f.natDegree = 3
    · let a := f.coeff 3
      let V := 2*(27*a^2*f.coeff 0 - 9*a*f.coeff 2*f.coeff 1 + 2*(f.coeff 2)^3)
      have ha : a ≠ 0 := by
        change f.coeff 3 ≠ 0
        rw [← cub, f.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at cub)
      obtain ⟨C,hC,N,hN,bound⟩ := affine_divisor_bound divisors (27*a^2) (-V) (by positivity) ε hε
      refine ⟨4*C, by positivity, N, hN, ?_⟩
      intro n hn
      obtain ⟨nz, estimate⟩ := bound n hn
      rw [← sub_eq_add_neg] at nz estimate
      obtain ⟨finite, count⟩ := cubic_count f cub n nz
      refine ⟨finite, ?_⟩
      have rc : (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n:ℤ)}.ncard : ℕ) : ℝ) ≤
          4*(((27*a^2*(n:ℤ)-V).natAbs.divisors.card : ℕ) : ℝ) := by exact_mod_cast count
      linarith
    · by_cases decomp : ∃ g h : Polynomial ℤ, 1 < g.natDegree ∧ 1 < h.natDegree ∧ f = g.comp h
      · obtain ⟨g,h,hg,hh,rfl⟩ := decomp
        have less : g.natDegree < k := by
          rw [← hd, Polynomial.natDegree_comp]
          nlinarith
        obtain ⟨C,hC,N,hN,bound⟩ := ih g.natDegree less g hg rfl ε hε
        refine ⟨(h.natDegree:ℝ)^2*C, by positivity, N, hN, ?_⟩
        intro n hn
        obtain ⟨finite,estimate⟩ := bound n hn
        obtain ⟨fin',ct⟩ := composed_count g h hh n finite
        refine ⟨fin', ?_⟩
        have bound' := mul_le_mul_of_nonneg_left estimate (sq_nonneg (h.natDegree : ℝ))
        rw [← mul_assoc] at bound'
        exact le_trans (by exact_mod_cast ct) bound'
      · exact core f hf cub (fun g h hg hh eqn => decomp ⟨g,h,hg,hh,eqn⟩) ε hε

end OMA.R_mo_232574_R1
