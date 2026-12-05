import OMAStatements.S_arxiv_2512_08168
import Mathlib

/-
The Billey-Postnikov subsets of an element of an arbitrary Coxeter group are closed under intersection and union.

Let (W, S) be a Coxeter system with index set I, w in W, and J a subset of I. Write w = u v with v in the parabolic
subgroup W_J and u of minimal length in u W_J. J is a BP subset of w if every i in J that occurs in a reduced word
of u is a left descent of v. Claim (Conjecture 1.3 of arXiv:2512.08168): if J and K are BP subsets of w, then so are
the intersection and the union of J and K. Nothing is assumed about the rank or about the finiteness of W.

Notation: x <= y is the Bruhat order, here defined by chains of steps x = y t with t a reflection and
length x < length y. An element x is J-minimal if it has minimal length in the coset x W_J.

1. Simple reflections of different indices are different (simple_injective, proved with the geometric
   representation: the order of the product of two different simple reflections is the entry of the matrix).
2. Strong exchange (strong_exchange): if t is a reflection and length(p t) < length p for the product p of a word,
   then p t is the product of the word with one letter deleted. This is proved with the sign representation of W on
   W x Z/2, where a simple reflection s acts by (t, e) -> (s t s, e + [t = s]); it is well defined since each
   reflection of a dihedral subgroup is counted an even number of times along the braid word.
3. Bruhat order (sublist_of_le, le_of_sublist, deletion, lift_left, lift_both): x lies below the product of a reduced
   word if and only if x is the product of a subword; every word has a reduced subword with the same product; if s is
   a left descent of v and x <= v, then s x <= v; if s is a left descent of x and of y and x <= y, then s x <= s y.
4. Parabolic subgroups (min_add, exists_decomp, decomp_unique, reduced_letters, par_reduced): length(u v) =
   length u + length v for u J-minimal and v in W_J; the decomposition w = u v exists and is unique; all letters of a
   reduced word of an element of W_J lie in J.
5. Order and decompositions (le_min, le_mul, cancel): let u be J-minimal and v in W_J. If x <= u v and no element of
   J is a right descent of x, then x <= u. If a <= u and b <= v, then a b <= u v. If b is L-minimal and y, c lie in
   W_L, then b y <= b c implies y <= c (induction on the length of b, with lift_both).
6. Criterion (crit): for w = u v as above, J is a BP subset of w if and only if every y in W_J with y <= w satisfies
   y <= v. Forwards: y is the product of a reduced word that is a subword of a reduced word of u followed by a subword
   of a reduced word of v; all its letters lie in J, so the letters of the first part are left descents of v, and the
   lifting property gives y <= v. Backwards: if i in J occurs in a reduced word of u, then s_i v <= w, hence
   s_i v <= v, so the length of s_i v is smaller than the length of v.
7. Union. Let M be the union of J and K and w = u v with respect to M. It is shown by induction on the length of y
   that every y in W_M with y <= w satisfies y <= v. If y is not 1, it has a right descent i in J (or in K, which is
   the same). Write y = y1 y2 and v = p v' with respect to J. Then y1 is shorter than y, so y1 <= v by induction, and
   y1 <= p by step 5. By uniqueness v' is the component of w = (u p) v' in W_J, so y2 <= w gives y2 <= v' by the
   criterion for J. Hence y = y1 y2 <= p v' = v.
8. Intersection. Let L be the intersection of J and K, w = a z with respect to J, w = a' z' with respect to K and
   z' = b c with respect to L. Then w = (a' b) c is the decomposition with respect to L. Let y be in W_L, y <= w. The
   criterion for J gives y <= z. The element b is J-minimal: a right descent j in J of b in W_K has its index in K by
   strong exchange and step 1, so j lies in L, which is impossible. Since b <= w, step 5 gives b <= a, hence
   b y <= a z = w. The element b y lies in W_K, so the criterion for K gives b y <= z' = b c, and b cancels: y <= c.

References: C. Gaetz, Y. Gao, Billey-Postnikov posets, rationally smooth Schubert varieties, and Poincare duality,
arXiv:2512.08168 (Theorem 1.2: finite Weyl groups; Conjecture 1.3: all Coxeter groups; Theorem 3.15: rank at most
three). The facts of steps 1 to 5 are standard: A. Bjorner, F. Brenti, Combinatorics of Coxeter groups, Springer 2005,
Chapters 1, 2 and 4; J. Humphreys, Reflection groups and Coxeter groups, Cambridge 1990.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace R1.BP

open CoxeterSystem

section Geom

variable {B : Type*} (M : CoxeterMatrix B)

noncomputable def A (i j : B) : ℝ := -2 * Real.cos (Real.pi / (M i j : ℝ))

lemma A_self (i : B) : A M i i = 2 := by
  simp [A, M.diagonal]

lemma A_symm (i j : B) : A M i j = A M j i := by
  simp [A, M.symmetric i j]

noncomputable def fn (i : B) : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun j => A M i j)

lemma fn_single (i j : B) (r : ℝ) : fn M i (Finsupp.single j r) = r * A M i j := by
  simp [fn]

lemma fn_self (i : B) : fn M i (Finsupp.single i 1) = 2 := by
  rw [fn_single, A_self, one_mul]

noncomputable def rf (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := Module.reflection (fn_self M i)

open Polynomial.Chebyshev in
lemma rf_liftable : M.IsLiftable (rf M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    ext1 z
    exact Module.involutive_reflection (fn_self M i) z
  · have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
    obtain ⟨m, hm⟩ : ∃ m, M i j = m := ⟨_, rfl⟩
    rw [hm] at hm1 ⊢
    rcases Nat.lt_or_ge m 3 with h3 | h3
    · interval_cases m
      · simp
      · exact absurd rfl hm1
      · have hA : A M i j = 0 := by
          unfold A
          rw [hm]
          have : Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
          rw [this, Real.cos_pi_div_two]; ring
        have hA' : A M j i = 0 := by rw [A_symm, hA]
        ext1 z
        show ((Module.reflection (fn_self M i) * Module.reflection (fn_self M j)) ^ 2) z = z
        rw [Module.reflection_mul_reflection_pow_apply (fn_self M i) (fn_self M j) 2 z]
        rw [fn_single, fn_single, hA, hA']
        norm_num
        module
    · have hmr : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi / (m : ℝ) := ⟨_, rfl⟩
      have hsin : Real.sin θ ≠ 0 := by
        apply ne_of_gt
        apply Real.sin_pos_of_pos_of_lt_pi
        · have := Real.pi_pos; rw [hθ]; positivity
        · rw [hθ, div_lt_iff₀ (by linarith)]
          nlinarith [Real.pi_pos]
      have ht : fn M i (Finsupp.single j 1) * fn M j (Finsupp.single i 1) - 2 = 2 * Real.cos θ := by
        rw [fn_single, fn_single, A_symm M j i]
        have : θ = 2 * (Real.pi / (m : ℝ)) := by rw [hθ]; ring
        rw [this, Real.cos_two_mul]
        unfold A
        rw [hm]
        ring
      have hS : ∀ n : ℤ, (S ℝ n).eval (2 * Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ) :=
        fun n => S_two_mul_real_cos θ n
      have hmθ : (m : ℝ) * θ = 2 * Real.pi := by
        rw [hθ]; field_simp
      ext1 z
      show ((Module.reflection (fn_self M i) * Module.reflection (fn_self M j)) ^ m) z = z
      rw [Module.reflection_mul_reflection_pow_apply (fn_self M i) (fn_self M j) m z (2 * Real.cos θ) ht.symm]
      rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
      · have e1 : ((m : ℤ) - 2) / 2 = (k : ℤ) - 1 := by omega
        have e2 : ((m : ℤ) - 1) / 2 = (k : ℤ) - 1 := by omega
        have h0 : (S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos θ) = 0 := by
          have h1 := hS ((k : ℤ) - 1)
          have h2 : (((k : ℤ) - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
          rw [h2] at h1
          have h3 : (k : ℝ) * θ = Real.pi := by
            have : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
            rw [this] at hmθ
            linarith
          rw [h3, Real.sin_pi] at h1
          exact (mul_eq_zero.1 h1).resolve_right hsin
        rw [e1, e2, h0]
        simp
      · have e1 : ((m : ℤ) - 2) / 2 = (k : ℤ) - 1 := by omega
        have e2 : ((m : ℤ) - 1) / 2 = (k : ℤ) := by omega
        have e3 : ((m : ℤ) - 3) / 2 = (k : ℤ) - 1 := by omega
        have e4 : (m : ℤ) / 2 = (k : ℤ) := by omega
        have h0 : (S ℝ (k : ℤ)).eval (2 * Real.cos θ) + (S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos θ) = 0 := by
          have h1 := hS (k : ℤ)
          have h2 := hS ((k : ℤ) - 1)
          have h3 : (((k : ℤ) - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
          rw [h3] at h2
          have h4 : (((k : ℤ) : ℝ) + 1) * θ = 2 * Real.pi - (k : ℝ) * θ := by
            have : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
            rw [this] at hmθ
            push_cast
            linarith
          rw [h4, Real.sin_two_pi_sub] at h1
          have h5 : ((S ℝ (k : ℤ)).eval (2 * Real.cos θ) + (S ℝ ((k : ℤ) - 1)).eval (2 * Real.cos θ)) *
              Real.sin θ = 0 := by
            rw [add_mul, h1, h2]; ring
          exact (mul_eq_zero.1 h5).resolve_right hsin
        rw [e1, e2, e3, e4, h0]
        simp

theorem simple_injective {W : Type*} [Group W] (cs : CoxeterSystem M W) :
    Function.Injective cs.simple := by
  intro i j hij
  by_contra hne
  have h1 := cs.lift_apply_simple (rf_liftable M) i
  have h2 := cs.lift_apply_simple (rf_liftable M) j
  rw [hij, h2] at h1
  have h3 : rf M j (Finsupp.single i 1) = rf M i (Finsupp.single i 1) := by rw [h1]
  have h4 : rf M i (Finsupp.single i 1) = - Finsupp.single i 1 := Module.reflection_apply_self (fn_self M i)
  have h5 : rf M j (Finsupp.single i 1) = Finsupp.single i 1 - A M j i • Finsupp.single j 1 := by
    show Module.reflection (fn_self M j) (Finsupp.single i 1) = _
    rw [Module.reflection_apply, fn_single, one_mul]
  rw [h4, h5] at h3
  have h6 := congrArg (fun v : B →₀ ℝ => v i) h3
  simp [Finsupp.single_apply, Ne.symm hne] at h6
  norm_num at h6

end Geom

end R1.BP

namespace R1.BP

open CoxeterSystem

section Sign

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open Classical in
/-- The permutation of `W × ℤ/2` attached to a simple reflection. -/
noncomputable def sg (i : B) : Equiv.Perm (W × ZMod 2) where
  toFun p := (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
  invFun p := (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)
  left_inv p := by
    have h1 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i = p.1 := by
      simp [mul_assoc]
    have h2 : (cs.simple i * p.1 * cs.simple i = cs.simple i) ↔ p.1 = cs.simple i := by
      constructor
      · intro h
        have h3 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i =
            cs.simple i * cs.simple i * cs.simple i := by rw [h]
        rw [h1] at h3
        simpa using h3
      · intro h
        rw [h]; simp
    have h3 : ∀ x : ZMod 2, x + x = 0 := by decide
    ext
    · exact h1
    · simp only [h2, add_assoc, h3, add_zero]
  right_inv p := by
    have h1 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i = p.1 := by
      simp [mul_assoc]
    have h2 : (cs.simple i * p.1 * cs.simple i = cs.simple i) ↔ p.1 = cs.simple i := by
      constructor
      · intro h
        have h3 : cs.simple i * (cs.simple i * p.1 * cs.simple i) * cs.simple i =
            cs.simple i * cs.simple i * cs.simple i := by rw [h]
        rw [h1] at h3
        simpa using h3
      · intro h
        rw [h]; simp
    have h3 : ∀ x : ZMod 2, x + x = 0 := by decide
    ext
    · exact h1
    · simp only [h2, add_assoc, h3, add_zero]

open Classical in
lemma sg_word (ω : List B) (t : W) (e : ZMod 2) :
    ((ω.map (sg cs)).prod) (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + (((cs.rightInvSeq ω).count t : ℕ) : ZMod 2)) := by
  induction ω generalizing t e with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih]
    show (cs.simple i * (cs.wordProd ω * t * (cs.wordProd ω)⁻¹) * cs.simple i,
      (e + (((cs.rightInvSeq ω).count t : ℕ) : ZMod 2)) +
        if cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i then 1 else 0) = _
    have hiff : (cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i) ↔
        ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    ext
    · simp [cs.wordProd_cons, mul_assoc]
    · rw [CoxeterSystem.rightInvSeq, List.count_cons]
      simp only [hiff, beq_iff_eq]
      push_cast
      split_ifs <;> simp [add_assoc]

lemma conj_r (i j : B) (n : ℕ) :
    cs.simple j * (cs.simple i * cs.simple j) ^ n = ((cs.simple i * cs.simple j) ^ n)⁻¹ * cs.simple j := by
  obtain ⟨r, hr⟩ : ∃ r, r = cs.simple i * cs.simple j := ⟨_, rfl⟩
  have h1 : cs.simple j * r = r⁻¹ * cs.simple j := by
    rw [hr]; simp [mul_assoc]
  rw [← hr]
  induction n with
  | zero => simp
  | succ n ih =>
    calc cs.simple j * r ^ (n + 1) = cs.simple j * r ^ n * r := by rw [pow_succ, mul_assoc]
      _ = (r ^ n)⁻¹ * (cs.simple j * r) := by rw [ih, mul_assoc]
      _ = (r ^ n)⁻¹ * r⁻¹ * cs.simple j := by rw [h1, mul_assoc]
      _ = (r * r ^ n)⁻¹ * cs.simple j := by rw [mul_inv_rev]
      _ = (r ^ (n + 1))⁻¹ * cs.simple j := by rw [pow_succ']

open Classical in
lemma sg_pow (i j : B) (n : ℕ) (t : W) (e : ZMod 2) :
    ((sg cs i * sg cs j) ^ n) (t, e) =
      ((cs.simple i * cs.simple j) ^ n * t * ((cs.simple i * cs.simple j) ^ n)⁻¹,
        e + ∑ l ∈ Finset.range (2 * n), if t = cs.simple j * (cs.simple i * cs.simple j) ^ l then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    obtain ⟨r, hr⟩ : ∃ r, r = cs.simple i * cs.simple j := ⟨_, rfl⟩
    have hc : ∀ n : ℕ, cs.simple j * r ^ n = (r ^ n)⁻¹ * cs.simple j := by
      intro n; rw [hr]; exact conj_r cs i j n
    show (cs.simple i * (cs.simple j * ((cs.simple i * cs.simple j) ^ n * t * ((cs.simple i * cs.simple j) ^ n)⁻¹) * cs.simple j) * cs.simple i, _) = _
    rw [← hr]
    have h1 : (r ^ n * t * (r ^ n)⁻¹ = cs.simple j) ↔ t = cs.simple j * r ^ (2 * n) := by
      constructor
      · intro h
        have : t = (r ^ n)⁻¹ * cs.simple j * r ^ n := by rw [← h]; group
        rw [this, ← hc, mul_assoc, ← pow_add, two_mul]
      · intro h
        have h5 : cs.simple j * r ^ (n + n) = (r ^ n)⁻¹ * cs.simple j * r ^ n := by
          rw [pow_add, ← mul_assoc, hc]
        rw [h, two_mul, h5]; group
    have h2 : (cs.simple j * (r ^ n * t * (r ^ n)⁻¹) * cs.simple j = cs.simple i) ↔
        t = cs.simple j * r ^ (2 * n + 1) := by
      have e1 : cs.simple j * r = cs.simple j * cs.simple i * cs.simple j := by rw [hr, mul_assoc]
      constructor
      · intro h
        have h3 : r ^ n * t * (r ^ n)⁻¹ = cs.simple j * r := by
          rw [e1, ← h]; simp [mul_assoc]
        have : t = (r ^ n)⁻¹ * (cs.simple j * r) * r ^ n := by rw [← h3]; group
        rw [this, ← mul_assoc, ← hc, mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
        congr 2
        omega
      · intro h
        have h3 : r ^ n * t * (r ^ n)⁻¹ = cs.simple j * r := by
          have h5 : cs.simple j * r ^ (n + (1 + n)) = (r ^ n)⁻¹ * cs.simple j * r ^ (1 + n) := by
            rw [pow_add, ← mul_assoc, hc]
          rw [h, (by omega : 2 * n + 1 = n + (1 + n)), h5, pow_add, pow_one]
          group
        rw [h3, e1]; simp [mul_assoc]
    ext
    · show _ = r ^ (n + 1) * t * (r ^ (n + 1))⁻¹
      rw [pow_succ', hr]
      simp [mul_assoc]
    · rw [(by ring : 2 * (n + 1) = 2 * n + 1 + 1), Finset.sum_range_succ, Finset.sum_range_succ]
      show ((e + _) + (if r ^ n * t * (r ^ n)⁻¹ = cs.simple j then 1 else 0)) +
        (if cs.simple j * (r ^ n * t * (r ^ n)⁻¹) * cs.simple j = cs.simple i then 1 else 0) = _
      simp only [h1, h2]
      ring

theorem sg_liftable : M.IsLiftable (sg cs) := by
  classical
  intro i j
  obtain ⟨m, hm⟩ : ∃ m, M i j = m := ⟨_, rfl⟩
  have hr : (cs.simple i * cs.simple j) ^ m = 1 := by rw [← hm]; exact cs.simple_mul_simple_pow i j
  rw [hm]
  ext1 p
  obtain ⟨t, e⟩ := p
  rw [sg_pow, hr]
  have h3 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hsum : (∑ l ∈ Finset.range (2 * m), if t = cs.simple j * (cs.simple i * cs.simple j) ^ l then (1 : ZMod 2) else 0) = 0 := by
    rw [two_mul, Finset.sum_range_add]
    have : ∀ l, (if t = cs.simple j * (cs.simple i * cs.simple j) ^ (m + l) then (1 : ZMod 2) else 0) =
        if t = cs.simple j * (cs.simple i * cs.simple j) ^ l then 1 else 0 := by
      intro l
      rw [pow_add, hr, one_mul]
    simp only [this, h3]
  rw [hsum]
  simp

/-- The sign representation. -/
noncomputable def Sg : W →* Equiv.Perm (W × ZMod 2) := cs.lift ⟨sg cs, sg_liftable cs⟩

lemma Sg_simple (i : B) : Sg cs (cs.simple i) = sg cs i := cs.lift_apply_simple (sg_liftable cs) i

lemma Sg_word (ω : List B) : Sg cs (cs.wordProd ω) = (ω.map (sg cs)).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih => rw [cs.wordProd_cons, map_mul, Sg_simple, ih, List.map_cons, List.prod_cons]

open Classical in
lemma Sg_apply (ω : List B) (t : W) (e : ZMod 2) :
    Sg cs (cs.wordProd ω) (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + (((cs.rightInvSeq ω).count t : ℕ) : ZMod 2)) := by
  rw [Sg_word, sg_word]

lemma Sg_apply' (w t : W) (e : ZMod 2) :
    Sg cs w (t, e) = (w * t * w⁻¹, e + (Sg cs w (t, 0)).2) := by
  classical
  obtain ⟨ω, _, rfl⟩ := cs.exists_isReduced w
  rw [Sg_apply, Sg_apply]
  simp

lemma Sg_reflection {t : W} (ht : cs.IsReflection t) (e : ZMod 2) : Sg cs t (t, e) = (t, e + 1) := by
  classical
  obtain ⟨u, i, rfl⟩ := ht
  have key : Sg cs (u * cs.simple i * u⁻¹) (u * cs.simple i * u⁻¹, e) =
      Sg cs u (Sg cs (cs.simple i) (Sg cs u⁻¹ (u * cs.simple i * u⁻¹, e))) := by
    rw [map_mul, map_mul]; rfl
  have h1 : Sg cs u⁻¹ (u * cs.simple i * u⁻¹, e) =
      (cs.simple i, e + (Sg cs u⁻¹ (u * cs.simple i * u⁻¹, 0)).2) := by
    rw [Sg_apply']
    congr 1
    group
  have h2 : Sg cs u (Sg cs u⁻¹ (u * cs.simple i * u⁻¹, e)) = (u * cs.simple i * u⁻¹, e) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [key, h1, Sg_simple]
  have h3 : ∀ x : ZMod 2, sg cs i (cs.simple i, x) = (cs.simple i, x + 1) := by
    intro x
    show (cs.simple i * cs.simple i * cs.simple i, x + if cs.simple i = cs.simple i then 1 else 0) = _
    simp
  rw [h3]
  rw [h1] at h2
  rw [Sg_apply'] at h2 ⊢
  have h4 := congrArg Prod.snd h2
  simp only at h4
  ext
  · rfl
  · show _ + 1 + _ = e + 1
    rw [add_right_comm, h4]

/-- Strong exchange. -/
theorem strong_exchange {ω : List B} {t : W} (ht : cs.IsReflection t)
    (h : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
  classical
  have hmem : t ∈ cs.rightInvSeq ω := by
    by_contra hn
    have hc : (cs.rightInvSeq ω).count t = 0 := List.count_eq_zero.2 hn
    obtain ⟨ω', hω', hw⟩ := cs.exists_isReduced (cs.wordProd ω * t)
    have h1 : Sg cs (cs.wordProd ω * t) (t, 0) = Sg cs (cs.wordProd ω) (t, 0 + 1) := by
      rw [map_mul, Equiv.Perm.mul_apply, Sg_reflection cs ht]
    rw [Sg_apply, hc, hw, Sg_apply] at h1
    have h2 := congrArg Prod.snd h1
    simp only [zero_add, Nat.cast_zero, add_zero] at h2
    have h3 : t ∈ cs.rightInvSeq ω' := by
      by_contra hn'
      rw [List.count_eq_zero.2 hn'] at h2
      simp at h2
    have h4 := (cs.isRightInversion_of_mem_rightInvSeq hω' h3).2
    rw [← hw, mul_assoc, ht.mul_self, mul_one] at h4
    omega
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← cs.wordProd_mul_getD_rightInvSeq, List.getD_eq_getElem _ _ hj, hjt]

end Sign

end R1.BP

namespace R1.BP

open CoxeterSystem

section Bruhat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- One step of the Bruhat order. -/
def Br (x y : W) : Prop := ∃ t, cs.IsReflection t ∧ x = y * t ∧ cs.length x < cs.length y

/-- The Bruhat order. -/
def le (x y : W) : Prop := Relation.ReflTransGen (Br cs) x y

lemma le_refl (x : W) : le cs x x := Relation.ReflTransGen.refl

variable {cs}

lemma le_trans {x y z : W} (h1 : le cs x y) (h2 : le cs y z) : le cs x z :=
  Relation.ReflTransGen.trans h1 h2

lemma le_of_br {x y : W} (h : Br cs x y) : le cs x y := Relation.ReflTransGen.single h

lemma le_length {x y : W} (h : le cs x y) : cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h2 ih => obtain ⟨t, _, _, h3⟩ := h2; omega

/-- Elements below the product of a word are products of sublists. -/
lemma sublist_of_le {x : W} {ω : List B} (h : le cs x (cs.wordProd ω)) :
    ∃ σ, σ.Sublist ω ∧ cs.wordProd σ = x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ω, List.Sublist.refl _, rfl⟩
  | head hxz _ ih =>
    obtain ⟨σ, hσ, hz⟩ := ih
    obtain ⟨t, ht, hx, hl⟩ := hxz
    subst hz
    rw [hx] at hl
    obtain ⟨j, _, hj⟩ := strong_exchange cs ht hl
    exact ⟨σ.eraseIdx j, (List.eraseIdx_sublist _ _).trans hσ, by rw [hx, hj]⟩

lemma br_mul_simple {x y : W} (h : Br cs x y) (i : B) :
    le cs (x * cs.simple i) y ∨ le cs (x * cs.simple i) (y * cs.simple i) := by
  obtain ⟨t, ht, hx, hl⟩ := h
  by_cases hti : t = cs.simple i
  · left
    rw [hx, hti]; simp [mul_assoc, le_refl]
  · rcases cs.length_mul_simple x i with h1 | h1
    · right
      apply le_of_br
      have hr : cs.IsReflection (cs.simple i * t * cs.simple i) := by
        have := ht.conj (cs.simple i)
        simpa using this
      have hxs : x * cs.simple i = y * cs.simple i * (cs.simple i * t * cs.simple i) := by
        rw [hx]; simp [mul_assoc]
      refine ⟨_, hr, hxs, ?_⟩
      by_contra hcon
      have hne : cs.length (x * cs.simple i) ≠ cs.length (y * cs.simple i) := by
        rw [hxs]; exact hr.length_mul_left_ne _
      have hlt : cs.length (y * cs.simple i) < cs.length (x * cs.simple i) := by omega
      have hys : y * cs.simple i = x * cs.simple i * (cs.simple i * t * cs.simple i) := by
        rw [hxs, mul_assoc, hr.mul_self, mul_one]
      obtain ⟨α, hα, hxα⟩ := cs.exists_isReduced x
      have hw : x * cs.simple i = cs.wordProd (α ++ [i]) := by
        rw [cs.wordProd_append, ← hxα]; simp
      rw [hys, hw] at hlt
      obtain ⟨j, hj, hjj⟩ := strong_exchange cs hr hlt
      rw [← hw, ← hys] at hjj
      have hlx : cs.length x = α.length := by rw [hxα]; exact hα
      rcases Nat.lt_or_ge j α.length with hjα | hjα
      · rw [List.eraseIdx_append_of_lt_length hjα, cs.wordProd_append] at hjj
        have hy : y = cs.wordProd (α.eraseIdx j) := by
          have := congrArg (fun z => z * cs.simple i) hjj
          simpa [mul_assoc] using this
        have h2 := cs.length_wordProd_le (α.eraseIdx j)
        rw [← hy] at h2
        have h3 := List.length_eraseIdx_add_one hjα
        omega
      · have hj' : j = α.length := by simp at hj; omega
        rw [List.eraseIdx_append_of_length_le hjα, hj'] at hjj
        simp at hjj
        rw [← hxα] at hjj
        apply hti
        have h5 : y = x * cs.simple i := by rw [← hjj]; simp [mul_assoc]
        rw [h5, mul_assoc] at hx
        have h6 : cs.simple i * t = 1 := by
          have := congrArg (fun z => x⁻¹ * z) hx
          simp at this
          first | exact this | exact this.symm
        have h7 : t = (cs.simple i)⁻¹ := (inv_eq_of_mul_eq_one_right h6).symm
        rw [h7, cs.inv_simple]
    · left
      have : Br cs (x * cs.simple i) x := ⟨cs.simple i, cs.isReflection_simple i, rfl, by omega⟩
      exact le_trans (le_of_br this) (le_of_br ⟨t, ht, hx, hl⟩)

lemma le_mul_simple {x y : W} (h : le cs x y) (i : B) :
    le cs (x * cs.simple i) y ∨ le cs (x * cs.simple i) (y * cs.simple i) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => right; exact le_refl cs _
  | head hxz hzy ih =>
    rcases br_mul_simple hxz i with h1 | h1
    · left; exact le_trans h1 hzy
    · rcases ih with h2 | h2
      · left; exact le_trans h1 h2
      · right; exact le_trans h1 h2

/-- Products of sublists of a reduced word lie below. -/
lemma le_of_sublist {ω : List B} : cs.IsReduced ω → ∀ σ : List B, σ.Sublist ω →
    le cs (cs.wordProd σ) (cs.wordProd ω) := by
  induction ω using List.reverseRecOn with
  | nil =>
    intro _ σ hσ
    rw [List.sublist_nil.1 hσ]; exact le_refl cs _
  | append_singleton α i ih =>
    intro hω σ hσ
    have hα : cs.IsReduced α := by
      have := hω.take α.length
      rwa [List.take_left] at this
    have hstep : Br cs (cs.wordProd α) (cs.wordProd (α ++ [i])) := by
      refine ⟨cs.simple i, cs.isReflection_simple i, ?_, ?_⟩
      · rw [cs.wordProd_append]; simp [mul_assoc]
      · have h1 : cs.length (cs.wordProd (α ++ [i])) = (α ++ [i]).length := hω
        have h2 : cs.length (cs.wordProd α) = α.length := hα
        rw [h1, h2]; simp
    obtain ⟨σ₁, σ₂, rfl, h1, h2⟩ := List.sublist_append_iff.1 hσ
    have h3 := ih hα σ₁ h1
    rcases List.sublist_singleton.1 h2 with rfl | rfl
    · rw [List.append_nil]
      exact le_trans h3 (le_of_br hstep)
    · rw [cs.wordProd_append, cs.wordProd_singleton]
      rcases le_mul_simple h3 i with h4 | h4
      · exact le_trans h4 (le_of_br hstep)
      · rw [cs.wordProd_append, cs.wordProd_singleton]; exact h4

/-- Every word has a reduced sublist with the same product. -/
lemma deletion (ω : List B) : ∃ τ, τ.Sublist ω ∧ cs.IsReduced τ ∧ cs.wordProd τ = cs.wordProd ω := by
  induction ω using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.refl _, by simp [CoxeterSystem.IsReduced], rfl⟩
  | append_singleton α i ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih
    have h2' : cs.length (cs.wordProd τ) = τ.length := h2
    rcases cs.length_mul_simple (cs.wordProd τ) i with h | h
    · refine ⟨τ ++ [i], h1.append (List.Sublist.refl _), ?_, ?_⟩
      · show cs.length (cs.wordProd (τ ++ [i])) = (τ ++ [i]).length
        rw [cs.wordProd_append, cs.wordProd_singleton, h, h2']; simp
      · rw [cs.wordProd_append, cs.wordProd_append, h3]
    · obtain ⟨j, hj, hjj⟩ := strong_exchange cs (cs.isReflection_simple i)
        (show cs.length (cs.wordProd τ * cs.simple i) < cs.length (cs.wordProd τ) by omega)
      refine ⟨τ.eraseIdx j, ((List.eraseIdx_sublist _ _).trans h1).trans (List.sublist_append_left _ _), ?_, ?_⟩
      · show cs.length (cs.wordProd (τ.eraseIdx j)) = _
        rw [← hjj]
        have := List.length_eraseIdx_add_one hj
        omega
      · rw [← hjj, h3, cs.wordProd_append, cs.wordProd_singleton]

lemma exists_word_left {y : W} {i : B} (hi : cs.length (cs.simple i * y) < cs.length y) :
    ∃ β, cs.IsReduced (i :: β) ∧ cs.wordProd (i :: β) = y ∧ cs.IsReduced β ∧ cs.wordProd β = cs.simple i * y := by
  obtain ⟨β, hβ, hy⟩ := cs.exists_isReduced (cs.simple i * y)
  have hβ' : cs.length (cs.wordProd β) = β.length := hβ
  have h1 : cs.wordProd (i :: β) = y := by rw [cs.wordProd_cons, ← hy]; simp
  refine ⟨β, ?_, h1, hβ, hy.symm⟩
  show cs.length (cs.wordProd (i :: β)) = (i :: β).length
  rw [h1, List.length_cons, ← hβ', ← hy]
  rcases cs.length_simple_mul y i with h | h <;> omega

lemma lift_left {x y : W} (hxy : le cs x y) {i : B} (hi : cs.length (cs.simple i * y) < cs.length y) :
    le cs (cs.simple i * x) y := by
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_word_left hi
  rw [← h2] at hxy ⊢
  obtain ⟨σ, hσ, rfl⟩ := sublist_of_le hxy
  rcases List.sublist_cons_iff.1 hσ with h | ⟨r, rfl, h⟩
  · rw [← cs.wordProd_cons]
    exact le_of_sublist h1 _ (h.cons₂ i)
  · rw [cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
    exact le_of_sublist h1 _ (h.cons i)

lemma le_simple_left {x : W} {i : B} (hi : cs.length (cs.simple i * x) < cs.length x) :
    le cs (cs.simple i * x) x := by
  apply le_of_br
  refine ⟨x⁻¹ * cs.simple i * x, ?_, by group, hi⟩
  have := (cs.isReflection_simple i).conj x⁻¹
  simpa using this

lemma lift_both {x y : W} (hxy : le cs x y) {i : B} (hx : cs.length (cs.simple i * x) < cs.length x)
    (hy : cs.length (cs.simple i * y) < cs.length y) : le cs (cs.simple i * x) (cs.simple i * y) := by
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_word_left hy
  have hxy' := hxy
  rw [← h2] at hxy
  obtain ⟨σ, hσ, hσx⟩ := sublist_of_le hxy
  rw [← h4]
  rcases List.sublist_cons_iff.1 hσ with h | ⟨r, rfl, h⟩
  · refine le_trans (le_simple_left hx) ?_
    rw [← hσx]
    exact le_of_sublist h3 _ h
  · rw [← hσx, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
    exact le_of_sublist h3 _ h

end Bruhat

end R1.BP

namespace R1.BP

open CoxeterSystem

section Par

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def Par (J : Set B) : Subgroup W := Subgroup.closure (cs.simple '' J)

variable {cs}

lemma simple_mem_par {J : Set B} {i : B} (hi : i ∈ J) : cs.simple i ∈ Par cs J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

lemma word_par {J : Set B} {ω : List B} (h : ∀ i ∈ ω, i ∈ J) : cs.wordProd ω ∈ Par cs J := by
  induction ω with
  | nil => rw [cs.wordProd_nil]; exact Subgroup.one_mem _
  | cons i ω ih =>
    rw [cs.wordProd_cons]
    exact Subgroup.mul_mem _ (simple_mem_par (h i (by simp))) (ih (fun j hj => h j (by simp [hj])))

lemma par_word {J : Set B} {x : W} (hx : x ∈ Par cs J) : ∃ ω, (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ω, h1, rfl⟩ := hx
    obtain ⟨ω', h2, rfl⟩ := hy
    refine ⟨ω ++ ω', ?_, cs.wordProd_append _ _⟩
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact h1 i h
    · exact h2 i h
  | inv x _ hx =>
    obtain ⟨ω, h1, rfl⟩ := hx
    exact ⟨ω.reverse, fun i hi => h1 i (List.mem_reverse.1 hi), cs.wordProd_reverse _⟩

lemma par_reduced {J : Set B} {x : W} (hx : x ∈ Par cs J) :
    ∃ ω, cs.IsReduced ω ∧ (∀ i ∈ ω, i ∈ J) ∧ cs.wordProd ω = x := by
  obtain ⟨ω, h1, rfl⟩ := par_word hx
  obtain ⟨τ, h2, h3, h4⟩ := deletion (cs := cs) ω
  exact ⟨τ, h3, fun i hi => h1 i (h2.subset hi), h4⟩

lemma mem_of_simple_mem {J : Set B} {i : B} (h : cs.simple i ∈ Par cs J) : i ∈ J := by
  obtain ⟨ω, h1, h2, h3⟩ := par_reduced h
  have h4 : cs.length (cs.wordProd ω) = ω.length := h1
  rw [h3, cs.length_simple] at h4
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 h4.symm
  rw [cs.wordProd_singleton] at h3
  have h5 := simple_injective M cs h3
  rw [← h5]
  exact h2 j (by simp)

lemma reduced_letters {J : Set B} {ω : List B} (hω : cs.IsReduced ω) (h : cs.wordProd ω ∈ Par cs J) :
    ∀ i ∈ ω, i ∈ J := by
  intro i hi
  have h1 : le cs (cs.wordProd [i]) (cs.wordProd ω) :=
    le_of_sublist hω _ (List.singleton_sublist.2 hi)
  obtain ⟨τ, h2, h3⟩ := par_word h
  rw [← h3] at h1
  obtain ⟨σ, h4, h5⟩ := sublist_of_le h1
  apply mem_of_simple_mem (cs := cs)
  rw [← cs.wordProd_singleton, ← h5]
  exact word_par (fun j hj => h2 j (h4.subset hj))

variable (cs) in
/-- `u` has minimal length in the coset `u W_J`. -/
def IsMin (J : Set B) (u : W) : Prop := ∀ x ∈ Par cs J, cs.length u ≤ cs.length (u * x)

lemma min_add {J : Set B} {u x : W} (hu : IsMin cs J u) (hx : x ∈ Par cs J) :
    cs.length (u * x) = cs.length u + cs.length x := by
  apply le_antisymm (cs.length_mul_le u x)
  obtain ⟨α, hα, hαu⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, hβJ, hβx⟩ := par_reduced hx
  have hα' : cs.length (cs.wordProd α) = α.length := hα
  obtain ⟨τ, h1, h2, h3⟩ := deletion (cs := cs) (α ++ β)
  have h2' : cs.length (cs.wordProd τ) = τ.length := h2
  obtain ⟨τ₁, τ₂, rfl, h4, h5⟩ := List.sublist_append_iff.1 h1
  rw [cs.wordProd_append, cs.wordProd_append, ← hαu, hβx] at h3
  rw [cs.wordProd_append, h3] at h2'
  have h6 : cs.wordProd τ₂ ∈ Par cs J := word_par (fun i hi => hβJ i (h5.subset hi))
  have h7 : cs.wordProd τ₁ = u * (x * (cs.wordProd τ₂)⁻¹) := by
    rw [← mul_assoc, ← h3]; group
  have h8 := hu _ (Subgroup.mul_mem _ hx (Subgroup.inv_mem _ h6))
  rw [← h7] at h8
  have h9 := cs.length_wordProd_le τ₁
  have h10 := h4.length_le
  have h11 : τ₁ = α := h4.eq_of_length (by rw [← hαu] at hα'; omega)
  have h12 : x = cs.wordProd τ₂ := by
    rw [h11, ← hαu] at h3
    exact (mul_left_cancel h3).symm
  have h13 := cs.length_wordProd_le τ₂
  rw [← h12] at h13
  rw [h2', List.length_append, h11]
  rw [← hαu] at hα'
  omega

lemma exists_decomp (J : Set B) (w : W) : ∃ u v, w = u * v ∧ v ∈ Par cs J ∧ IsMin cs J u := by
  classical
  have hex : ∃ n, ∃ x ∈ Par cs J, cs.length (w * x) = n := ⟨_, 1, Subgroup.one_mem _, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  refine ⟨w * x, x⁻¹, by group, Subgroup.inv_mem _ hx, ?_⟩
  intro y hy
  rw [hlen]
  apply Nat.find_min'
  exact ⟨x * y, Subgroup.mul_mem _ hx hy, by rw [mul_assoc]⟩

lemma decomp_unique {J : Set B} {u v u' v' : W} (hu : IsMin cs J u) (hu' : IsMin cs J u')
    (hv : v ∈ Par cs J) (hv' : v' ∈ Par cs J) (h : u * v = u' * v') : u = u' ∧ v = v' := by
  have h1 : u' = u * (v * v'⁻¹) := by rw [← mul_assoc, h]; group
  have h2 : u = u' * (v * v'⁻¹)⁻¹ := by rw [h1]; group
  have hm : v * v'⁻¹ ∈ Par cs J := Subgroup.mul_mem _ hv (Subgroup.inv_mem _ hv')
  have h3 := min_add hu hm
  have h4 := min_add hu' (Subgroup.inv_mem _ hm)
  rw [← h1] at h3
  rw [← h2, cs.length_inv] at h4
  have h5 : cs.length (v * v'⁻¹) = 0 := by omega
  have h6 := cs.length_eq_zero_iff.1 h5
  have h7 : v = v' := by
    have := congrArg (fun z => z * v') h6
    simpa using this
  refine ⟨?_, h7⟩
  rw [h7] at h
  exact mul_right_cancel h

/-- Subwords of a decomposition. -/
lemma exists_split {J : Set B} {x u v : W} (_hu : IsMin cs J u) (hv : v ∈ Par cs J) (h : le cs x (u * v)) :
    ∃ τ₁ τ₂ : List B, cs.IsReduced (τ₁ ++ τ₂) ∧ cs.wordProd (τ₁ ++ τ₂) = x ∧
      le cs (cs.wordProd τ₁) u ∧ le cs (cs.wordProd τ₂) v ∧ (∀ i ∈ τ₂, i ∈ J) ∧
      ∃ ω, cs.IsReduced ω ∧ cs.wordProd ω = u ∧ τ₁.Sublist ω := by
  obtain ⟨α, hα, hαu⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, hβJ, hβv⟩ := par_reduced hv
  have hw : u * v = cs.wordProd (α ++ β) := by rw [cs.wordProd_append, ← hαu, hβv]
  rw [hw] at h
  obtain ⟨σ, h1, h2⟩ := sublist_of_le h
  obtain ⟨τ, h3, h4, h5⟩ := deletion (cs := cs) σ
  obtain ⟨τ₁, τ₂, rfl, h6, h7⟩ := List.sublist_append_iff.1 (h3.trans h1)
  refine ⟨τ₁, τ₂, h4, by rw [h5, h2], ?_, ?_, fun i hi => hβJ i (h7.subset hi), α, hα, hαu.symm, h6⟩
  · rw [hαu]; exact le_of_sublist hα _ h6
  · rw [← hβv]; exact le_of_sublist hβ _ h7

lemma le_min {J : Set B} {x u v : W} (hu : IsMin cs J u) (hv : v ∈ Par cs J)
    (hx : ∀ j ∈ J, ¬ cs.length (x * cs.simple j) < cs.length x) (h : le cs x (u * v)) : le cs x u := by
  obtain ⟨τ₁, τ₂, h1, h2, h3, h4, h5, _⟩ := exists_split hu hv h
  rcases List.eq_nil_or_concat τ₂ with rfl | ⟨τ', j, rfl⟩
  · rw [List.append_nil] at h2
    rw [← h2]; exact h3
  · exfalso
    rw [List.concat_eq_append] at h1 h2 h4 h5
    have hj : j ∈ J := h5 j (by simp)
    apply hx j hj
    have h1' : cs.length (cs.wordProd (τ₁ ++ (τ' ++ [j]))) = (τ₁ ++ (τ' ++ [j])).length := h1
    have h6 : x * cs.simple j = cs.wordProd (τ₁ ++ τ') := by
      rw [← h2, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton]
      simp [mul_assoc]
    rw [h6, ← h2, h1']
    have := cs.length_wordProd_le (τ₁ ++ τ')
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega

lemma le_mul {J : Set B} {a b u v : W} (hu : IsMin cs J u) (hv : v ∈ Par cs J)
    (ha : le cs a u) (hb : le cs b v) : le cs (a * b) (u * v) := by
  obtain ⟨α, hα, hαu⟩ := cs.exists_isReduced u
  obtain ⟨β, hβ, hβv⟩ := cs.exists_isReduced v
  have hα' : cs.length (cs.wordProd α) = α.length := hα
  have hβ' : cs.length (cs.wordProd β) = β.length := hβ
  have hw : cs.wordProd (α ++ β) = u * v := by rw [cs.wordProd_append, ← hαu, ← hβv]
  have hred : cs.IsReduced (α ++ β) := by
    show cs.length (cs.wordProd (α ++ β)) = (α ++ β).length
    rw [hw, min_add hu hv, List.length_append, ← hα', ← hβ', ← hαu, ← hβv]
  rw [hαu] at ha
  rw [hβv] at hb
  obtain ⟨σ₁, h1, rfl⟩ := sublist_of_le ha
  obtain ⟨σ₂, h2, rfl⟩ := sublist_of_le hb
  rw [← hw, ← cs.wordProd_append]
  exact le_of_sublist hred _ (h1.append h2)

/-- The criterion: the condition on supports and descents says that every element of `W_J` below `w` is below
the component of `w` in `W_J`. -/
theorem crit {J : Set B} {u v : W} (hu : IsMin cs J u) (hv : v ∈ Par cs J) :
    (∀ i ∈ J, (∃ word : List B, cs.IsReduced word ∧ cs.wordProd word = u ∧ i ∈ word) →
      cs.length (cs.simple i * v) < cs.length v) ↔
    ∀ y ∈ Par cs J, le cs y (u * v) → le cs y v := by
  constructor
  · intro h y hy hyw
    obtain ⟨τ₁, τ₂, h1, h2, h3, h4, _, ω, h6, h7, h8⟩ := exists_split hu hv hyw
    have hl : ∀ i ∈ τ₁ ++ τ₂, i ∈ J := reduced_letters h1 (by rw [h2]; exact hy)
    have hd : ∀ i ∈ τ₁, cs.length (cs.simple i * v) < cs.length v := fun i hi =>
      h i (hl i (List.mem_append_left _ hi)) ⟨ω, h6, h7, h8.subset hi⟩
    rw [← h2, cs.wordProd_append]
    clear h1 h2 h3 h8 hl
    induction τ₁ with
    | nil => simpa using h4
    | cons i τ ih =>
      rw [cs.wordProd_cons, mul_assoc]
      exact lift_left (ih (fun j hj => hd j (by simp [hj]))) (hd i (by simp))
  · rintro h i hi ⟨word, hw, rfl, hiw⟩
    obtain ⟨β, hβ, hβv⟩ := cs.exists_isReduced v
    have h1 : le cs (cs.simple i) (cs.wordProd word) := by
      rw [← cs.wordProd_singleton]
      exact le_of_sublist hw _ (List.singleton_sublist.2 hiw)
    have h2 : le cs (cs.simple i * v) (cs.wordProd word * v) := le_mul hu hv h1 (le_refl cs v)
    have h3 := le_length (h _ (Subgroup.mul_mem _ (simple_mem_par hi) hv) h2)
    have h4 := cs.length_simple_mul_ne v i
    omega

lemma par_mono {J K : Set B} (h : J ⊆ K) : Par cs J ≤ Par cs K :=
  Subgroup.closure_mono (Set.image_mono h)

lemma isMin_mono {J K : Set B} (h : J ⊆ K) {u : W} (hu : IsMin cs K u) : IsMin cs J u :=
  fun x hx => hu x (par_mono h hx)

/-- refining a decomposition -/
lemma isMin_mul {L K : Set B} (h : L ⊆ K) {a b : W} (ha : IsMin cs K a) (hb : IsMin cs L b)
    (hbK : b ∈ Par cs K) : IsMin cs L (a * b) := by
  intro x hx
  rw [mul_assoc, min_add ha (Subgroup.mul_mem _ hbK (par_mono h hx)), min_add hb hx, min_add ha hbK]
  omega

/-- cancellation of a minimal representative -/
lemma cancel {L : Set B} : ∀ (n : ℕ) (b : W), cs.length b = n → IsMin cs L b → ∀ y ∈ Par cs L, ∀ c ∈ Par cs L,
    le cs (b * y) (b * c) → le cs y c := by
  intro n
  induction n with
  | zero =>
    intro b hb _ y _ c _ h
    rw [cs.length_eq_zero_iff.1 hb, one_mul, one_mul] at h
    exact h
  | succ n ih =>
    intro b hb hmin y hy c hc h
    have hne : b ≠ 1 := by
      rintro rfl
      rw [cs.length_one] at hb
      omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hi' : cs.length (cs.simple i * b) + 1 = cs.length b := cs.isLeftDescent_iff.1 hi
    have hadd : ∀ x ∈ Par cs L, cs.length (cs.simple i * b * x) = cs.length (cs.simple i * b) + cs.length x := by
      intro x hx
      apply le_antisymm (cs.length_mul_le _ _)
      have h1 := min_add hmin hx
      have h2 : b * x = cs.simple i * (cs.simple i * b * x) := by simp [mul_assoc]
      have h3 := cs.length_mul_le (cs.simple i) (cs.simple i * b * x)
      rw [← h2, cs.length_simple] at h3
      omega
    have hmin' : IsMin cs L (cs.simple i * b) := by
      intro x hx
      rw [hadd x hx]; omega
    have hdesc : ∀ x ∈ Par cs L, cs.length (cs.simple i * (b * x)) < cs.length (b * x) := by
      intro x hx
      rw [← mul_assoc, hadd x hx, min_add hmin hx]; omega
    have h4 := lift_both h (hdesc y hy) (hdesc c hc)
    rw [← mul_assoc, ← mul_assoc] at h4
    exact ih (cs.simple i * b) (by omega) hmin' y hy c hc h4

end Par

end R1.BP

namespace R1.BP

open CoxeterSystem

section Main

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

def IsBP (w : W) (J : Set B) : Prop :=
  ∃ u v : W, w = u * v ∧ v ∈ Subgroup.closure (cs.simple '' J) ∧
    (∀ x ∈ Subgroup.closure (cs.simple '' J), cs.length u ≤ cs.length (u * x)) ∧
    ∀ i ∈ J, (∃ word : List B, cs.IsReduced word ∧ cs.wordProd word = u ∧ i ∈ word) →
      cs.length (cs.simple i * v) < cs.length v

variable {cs}

lemma isBP_iff {w : W} {J : Set B} : IsBP cs w J ↔
    ∃ u v : W, w = u * v ∧ v ∈ Par cs J ∧ IsMin cs J u ∧ ∀ y ∈ Par cs J, le cs y w → le cs y v := by
  constructor
  · rintro ⟨u, v, rfl, hv, hu, h⟩
    exact ⟨u, v, rfl, hv, hu, (crit hu hv).1 h⟩
  · rintro ⟨u, v, rfl, hv, hu, h⟩
    exact ⟨u, v, rfl, hv, hu, (crit hu hv).2 h⟩

lemma isMin_not_desc {J : Set B} {x : W} (h : IsMin cs J x) :
    ∀ j ∈ J, ¬ cs.length (x * cs.simple j) < cs.length x := by
  intro j hj hlt
  have := h _ (simple_mem_par hj)
  omega

theorem inter {w : W} {J K : Set B} (hJ : IsBP cs w J) (hK : IsBP cs w K) : IsBP cs w (J ∩ K) := by
  rw [isBP_iff] at hJ hK ⊢
  obtain ⟨a, z, hw, hz, ha, hJ⟩ := hJ
  obtain ⟨a', z', hw', hz', ha', hK⟩ := hK
  obtain ⟨b, c, hbc, hc, hb⟩ := exists_decomp (cs := cs) (J ∩ K) z'
  have hcK : c ∈ Par cs K := par_mono Set.inter_subset_right hc
  have hcJ : c ∈ Par cs J := par_mono Set.inter_subset_left hc
  have hbK : b ∈ Par cs K := by
    have : b = z' * c⁻¹ := by rw [hbc]; group
    rw [this]
    exact Subgroup.mul_mem _ hz' (Subgroup.inv_mem _ hcK)
  refine ⟨a' * b, c, by rw [hw', hbc, mul_assoc], hc, isMin_mul Set.inter_subset_right ha' hb hbK, ?_⟩
  intro y hy hyw
  have hyJ : y ∈ Par cs J := par_mono Set.inter_subset_left hy
  have hyK : y ∈ Par cs K := par_mono Set.inter_subset_right hy
  -- y lies below the component of w in W_J
  have h1 : le cs y z := hJ y hyJ hyw
  -- b lies below w
  have h2 : le cs b z' := by
    have := le_mul (a := b) (b := 1) hb hc (le_refl cs b) (by
      obtain ⟨β, hβ, hβc⟩ := cs.exists_isReduced c
      rw [hβc, ← cs.wordProd_nil]
      exact le_of_sublist hβ _ (List.nil_sublist _))
    rwa [mul_one, ← hbc] at this
  have h3 : le cs b w := by
    have := le_mul (a := 1) (b := b) ha' hz' (by
      obtain ⟨β, hβ, hβc⟩ := cs.exists_isReduced a'
      rw [hβc, ← cs.wordProd_nil]
      exact le_of_sublist hβ _ (List.nil_sublist _)) h2
    rwa [one_mul, ← hw'] at this
  -- b is minimal with respect to J
  have h4 : ∀ j ∈ J, ¬ cs.length (b * cs.simple j) < cs.length b := by
    intro j hj hlt
    obtain ⟨β, hβ, hβJ, hβb⟩ := par_reduced hbK
    rw [← hβb] at hlt
    obtain ⟨k, _, hk⟩ := strong_exchange cs (cs.isReflection_simple j) hlt
    have h5 : cs.wordProd (β.eraseIdx k) ∈ Par cs K :=
      word_par (fun i hi => hβJ i ((List.eraseIdx_sublist _ _).subset hi))
    rw [← hk, hβb] at h5
    have h6 : cs.simple j ∈ Par cs K := by
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hbK) h5
      simpa using this
    have h7 : j ∈ J ∩ K := ⟨hj, mem_of_simple_mem h6⟩
    rw [hβb] at hlt
    exact isMin_not_desc hb j h7 hlt
  rw [hw] at h3
  have h5 : le cs b a := le_min ha hz h4 h3
  have h6 : le cs (b * y) w := by rw [hw]; exact le_mul ha hz h5 h1
  have h7 : le cs (b * y) z' := hK _ (Subgroup.mul_mem _ hbK hyK) h6
  rw [hbc] at h7
  exact cancel _ b rfl hb y hy c hc h7

theorem union {w : W} {J K : Set B} (hJ : IsBP cs w J) (hK : IsBP cs w K) : IsBP cs w (J ∪ K) := by
  rw [isBP_iff] at hJ hK ⊢
  obtain ⟨u, v, hw, hv, hu⟩ := exists_decomp (cs := cs) (J ∪ K) w
  refine ⟨u, v, hw, hv, hu, ?_⟩
  -- one step: if the part of y outside W_J lies below v then y lies below v
  have key : ∀ J' : Set B, J' ⊆ J ∪ K →
      (∃ a z : W, w = a * z ∧ z ∈ Par cs J' ∧ IsMin cs J' a ∧ ∀ y ∈ Par cs J', le cs y w → le cs y z) →
      ∀ y₁ y₂ : W, IsMin cs J' y₁ → y₂ ∈ Par cs J' → le cs y₁ v → le cs y₂ w → le cs (y₁ * y₂) v := by
    rintro J' hsub ⟨a, z, haz, hz, ha, hBP⟩ y₁ y₂ h1 h2 h3 h4
    obtain ⟨p, v', hpv, hv', hp⟩ := exists_decomp (cs := cs) J' v
    have hpM : p ∈ Par cs (J ∪ K) := by
      have : p = v * v'⁻¹ := by rw [hpv]; group
      rw [this]
      exact Subgroup.mul_mem _ hv (Subgroup.inv_mem _ (par_mono hsub hv'))
    have hup : IsMin cs J' (u * p) := isMin_mul hsub hu hp hpM
    have heq : u * p * v' = a * z := by rw [mul_assoc, ← hpv, ← hw, haz]
    obtain ⟨_, hvz⟩ := decomp_unique hup ha hv' hz heq
    have h5 : le cs y₂ v' := by rw [hvz]; exact hBP y₂ h2 h4
    have h6 : le cs y₁ p := le_min hp hv' (isMin_not_desc h1) (by rw [← hpv]; exact h3)
    rw [hpv]
    exact le_mul hp hv' h6 h5
  have main : ∀ n : ℕ, ∀ y : W, cs.length y = n → y ∈ Par cs (J ∪ K) → le cs y w → le cs y v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hn hy hyw
      obtain ⟨ω, hω, hωJ, hωy⟩ := par_reduced hy
      rcases List.eq_nil_or_concat ω with rfl | ⟨ω', i, rfl⟩
      · rw [cs.wordProd_nil] at hωy
        rw [← hωy]
        obtain ⟨β, hβ, hβc⟩ := cs.exists_isReduced v
        rw [hβc, ← cs.wordProd_nil]
        exact le_of_sublist hβ _ (List.nil_sublist _)
      · rw [List.concat_eq_append] at hω hωJ hωy
        have hi : i ∈ J ∪ K := hωJ i (by simp)
        have hdesc : cs.length (y * cs.simple i) < cs.length y := by
          have h1 : cs.length (cs.wordProd (ω' ++ [i])) = (ω' ++ [i]).length := hω
          have h2 : y * cs.simple i = cs.wordProd ω' := by
            rw [← hωy, cs.wordProd_append, cs.wordProd_singleton]; simp [mul_assoc]
          rw [h2, ← hωy, h1]
          have := cs.length_wordProd_le ω'
          simp only [List.length_append, List.length_singleton]
          omega
        have step : ∀ J' : Set B, J' ⊆ J ∪ K → i ∈ J' →
            (∃ a z : W, w = a * z ∧ z ∈ Par cs J' ∧ IsMin cs J' a ∧ ∀ y ∈ Par cs J', le cs y w → le cs y z) →
            le cs y v := by
          intro J' hsub hiJ hBP
          obtain ⟨y₁, y₂, hy12, hy2, hy1⟩ := exists_decomp (cs := cs) J' y
          have hlen := min_add hy1 hy2
          rw [← hy12] at hlen
          have hy2ne : cs.length y₂ ≠ 0 := by
            intro h0
            have h1 := cs.length_eq_zero_iff.1 h0
            rw [h1, mul_one] at hy12
            rw [hy12] at hdesc
            exact isMin_not_desc hy1 i hiJ hdesc
          have hle1 : le cs y₁ y := by
            have := le_mul (a := y₁) (b := 1) hy1 hy2 (le_refl cs y₁) (by
              obtain ⟨β, hβ, hβc⟩ := cs.exists_isReduced y₂
              rw [hβc, ← cs.wordProd_nil]
              exact le_of_sublist hβ _ (List.nil_sublist _))
            rwa [mul_one, ← hy12] at this
          have hle2 : le cs y₂ y := by
            have := le_mul (a := 1) (b := y₂) hy1 hy2 (by
              obtain ⟨β, hβ, hβc⟩ := cs.exists_isReduced y₁
              rw [hβc, ← cs.wordProd_nil]
              exact le_of_sublist hβ _ (List.nil_sublist _)) (le_refl cs y₂)
            rwa [one_mul, ← hy12] at this
          have hy1M : y₁ ∈ Par cs (J ∪ K) := by
            have : y₁ = y * y₂⁻¹ := by rw [hy12]; group
            rw [this]
            exact Subgroup.mul_mem _ hy (Subgroup.inv_mem _ (par_mono hsub hy2))
          have h3 : le cs y₁ v := ih (cs.length y₁) (by omega) y₁ rfl hy1M (le_trans hle1 hyw)
          rw [hy12]
          exact key J' hsub hBP y₁ y₂ hy1 hy2 h3 (le_trans hle2 hyw)
        rcases hi with hiJ | hiK
        · exact step J Set.subset_union_left hiJ hJ
        · exact step K Set.subset_union_right hiK hK
  intro y hy hyw
  exact main _ y rfl hy hyw

end Main

end R1.BP

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_08168.main := by
  intro I W _ M cs w J K hJ hK
  exact ⟨R1.BP.inter hJ hK, R1.BP.union hJ hK⟩
