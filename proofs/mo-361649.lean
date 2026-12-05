import OMAStatements.S_mo_361649
import Mathlib

/-
Disproof of the statement for https://mathoverflow.net/questions/361649: there is no bijection
`φ` from the set `X` of eventually zero infinite binary words onto the set `{0,1}^*` of all finite
binary words such that conjugating the action of Thompson's group `V` on `X` with `φ` gives a
veelike action.

Idea: a parity obstruction for one element of `V`.

1. Let `g` be the flip of the first letter, `g(b x) = (!b) x`. It is an element of `V` (it
   rewrites prefixes of length one, `flipPerm_mem`), it preserves `X` (`flipFun_mem`), it is an
   involution (`flipFun_flipFun`) and it has no fixed point (`flipFun_ne`). So for any bijection
   `φ : X → {0,1}^*` the conjugate `γ = φ g φ⁻¹` is an involution of `{0,1}^*` without fixed
   points.
2. `exists_fixed`: an involution `γ` of `{0,1}^*` that rewrites prefixes of some length `n` (for
   every word `u` of length `n` there is `u'` with `γ(uv) = u'v` for all `v`) has a fixed point.
   Proof. If `|w| ≥ n` then `γ(wt) = γ(w)t` for all `t`. Let `E` be the set of words `w` such that
   `|w| ≥ n` and `|γ(w)| ≥ n`. Then `E` is closed under extension of words and invariant under
   `γ`, and its complement is finite (it is contained in the words of length less than `n` and
   their images). Let `N` consist of the empty word and the two children `w0`, `w1` of every word
   `w` outside `E`. Then `N` is finite and has `1 + 2·|complement of E|` elements, an odd number.
   Moreover `γ` maps `N` into `N`. Indeed a word outside `E` lies in `N` (it is empty, or its
   parent is outside `E` because `E` is closed under extension), and `γ` preserves the complement
   of `E`. If `x ∈ N` lies in `E` and `γ(x) = yc` with `y ∈ E`, then `x = γ(γ(x)) = γ(y)c`, so the
   parent of `x` is `γ(y) ∈ E`, which contradicts `x ∈ N`; hence `γ(x)` is empty or its parent is
   outside `E`, that is, `γ(x) ∈ N`. An involution of a finite set with an odd number of elements
   has a fixed point (the sum of `1` over `N` in `ZMod 2` would vanish otherwise).
3. Given `φ` as in the statement, the veelike condition for `g` says exactly that `γ = φ g φ⁻¹`
   rewrites prefixes of some length `n`. By step 2 it has a fixed word `w`, and then `φ⁻¹ w` is a
   fixed point of the flip, which contradicts step 1.

In terms of the binary tree: a veelike involution permutes the cones below a finite complete
prefix code, and the finite binary tree spanned by that code has an odd number of nodes.
-/
namespace OMA.P_mo_361649

open OMA.S_mo_361649

/-- The map that flips the first letter of an infinite word. -/
def flipFun (x : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then !(x 0) else x i

theorem flipFun_flipFun (x : ℕ → Bool) : flipFun (flipFun x) = x := by
  funext i
  unfold flipFun
  by_cases h : i = 0 <;> simp [h]

/-- The flip of the first letter, as a permutation of `{0,1}^ω`. -/
def flipPerm : Equiv.Perm (ℕ → Bool) := ⟨flipFun, flipFun, flipFun_flipFun, flipFun_flipFun⟩

theorem flipFun_ne (x : ℕ → Bool) : flipFun x ≠ x := by
  intro h
  have h0 := congrFun h 0
  simp [flipFun] at h0

/-- The flip of the first letter belongs to Thompson's group `V`: it rewrites the prefix `b` of
length one to the prefix `!b`. -/
theorem flipPerm_mem : flipPerm ∈ thompsonV := by
  refine ⟨1, fun u hu => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hu
  refine ⟨[!b], fun x => ?_⟩
  funext i
  show flipFun (prepend [b] x) i = prepend [!b] x i
  unfold flipFun prepend
  by_cases h : i = 0
  · subst h
    simp
  · have h1 : ¬ i < 1 := by omega
    simp [h, h1]

/-- The flip of the first letter preserves the set of eventually zero words. -/
theorem flipFun_mem {x : ℕ → Bool} (hx : x ∈ eventuallyZero) : flipFun x ∈ eventuallyZero := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m + 1, fun i hi => ?_⟩
  have h0 : i ≠ 0 := by omega
  simp [flipFun, h0, hm i (by omega)]

/-- The parity obstruction. An involution `γ` of the set of all finite binary words that rewrites
prefixes of length `n` has a fixed point. -/
theorem exists_fixed (γ : List Bool → List Bool) (hinv : ∀ w, γ (γ w) = w) (n : ℕ)
    (hvee : ∀ u : List Bool, u.length = n → ∃ u' : List Bool, ∀ v : List Bool,
      γ (u ++ v) = u' ++ v) : ∃ w, γ w = w := by
  classical
  -- on words of length at least `n`, `γ` commutes with appending a suffix
  have hext : ∀ w : List Bool, n ≤ w.length → ∀ t : List Bool, γ (w ++ t) = γ w ++ t := by
    intro w hw t
    obtain ⟨u', hu'⟩ := hvee (w.take n) (by simp [hw])
    have h1 : w ++ t = w.take n ++ (w.drop n ++ t) := by
      rw [← List.append_assoc, List.take_append_drop]
    have h2 : γ w = u' ++ w.drop n := by
      have h3 := hu' (w.drop n)
      rwa [List.take_append_drop] at h3
    rw [h1, hu', h2, List.append_assoc]
  -- the set `E` of words `w` such that `w` and `γ w` both have length at least `n`
  have hEext : ∀ w : List Bool, (n ≤ w.length ∧ n ≤ (γ w).length) →
      ∀ t : List Bool, n ≤ (w ++ t).length ∧ n ≤ (γ (w ++ t)).length := by
    intro w hw t
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    rw [hext w hw.1 t, List.length_append]
    omega
  -- its complement is finite
  have hfin : {w : List Bool | ¬ (n ≤ w.length ∧ n ≤ (γ w).length)}.Finite := by
    have h1 : {w : List Bool | w.length < n}.Finite := List.finite_length_lt Bool n
    refine (h1.union (h1.image γ)).subset ?_
    intro w hw
    by_cases h : w.length < n
    · exact Or.inl h
    · right
      refine ⟨γ w, ?_, hinv w⟩
      show (γ w).length < n
      by_contra h'
      exact hw ⟨by omega, by omega⟩
  -- the finite set `N`: the empty word and the two children of every word outside `E`
  let S : Finset (List Bool) := hfin.toFinset
  have hS : ∀ w, w ∈ S ↔ ¬ (n ≤ w.length ∧ n ≤ (γ w).length) := by
    intro w
    simp [S]
  let f : List Bool × Bool → List Bool := fun p => p.1 ++ [p.2]
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a ++ [b] = a' ++ [b'] := h
    have h2 := List.append_inj' h1 rfl
    have h3 : b = b' := by simpa using h2.2
    rw [h2.1, h3]
  let N : Finset (List Bool) := insert [] ((S ×ˢ (Finset.univ : Finset Bool)).image f)
  have hNmem : ∀ w, w ∈ N ↔ w = [] ∨ ∃ y b, ¬ (n ≤ y.length ∧ n ≤ (γ y).length) ∧ w = y ++ [b] := by
    intro w
    simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_true, Prod.exists, hS, f]
    constructor
    · rintro (h | ⟨y, b, hy, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, b, hy, h.symm⟩
    · rintro (h | ⟨y, b, hy, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, b, hy, h.symm⟩
  -- `N` has an odd number of elements
  have hcard : N.card = 1 + S.card * 2 := by
    have h1 : ([] : List Bool) ∉ (S ×ˢ (Finset.univ : Finset Bool)).image f := by
      intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_image.1 h
      have h2 : p.1 ++ [p.2] = [] := hp
      simp at h2
    rw [Finset.card_insert_of_notMem h1, Finset.card_image_of_injective _ hf,
      Finset.card_product]
    simp
    ring
  -- every word outside `E` lies in `N`
  have hL1 : ∀ x : List Bool, ¬ (n ≤ x.length ∧ n ≤ (γ x).length) → x ∈ N := by
    intro x hx
    rw [hNmem]
    rcases List.eq_nil_or_concat' x with h | ⟨y, b, h⟩
    · exact Or.inl h
    · right
      refine ⟨y, b, fun hy => hx ?_, h⟩
      rw [h]
      exact hEext y hy [b]
  -- `γ` maps `N` into itself
  have hNinv : ∀ x ∈ N, γ x ∈ N := by
    intro x hx
    by_cases hxE : n ≤ x.length ∧ n ≤ (γ x).length
    · rw [hNmem]
      rcases List.eq_nil_or_concat' (γ x) with h | ⟨y, c, h⟩
      · exact Or.inl h
      · right
        refine ⟨y, c, fun hy => ?_, h⟩
        have h3 : x = γ y ++ [c] := by
          have h4 := hext y hy.1 [c]
          rw [← h, hinv] at h4
          exact h4
        rcases (hNmem x).1 hx with h5 | ⟨w, b, hw, h5⟩
        · rw [h5] at h3
          simp at h3
        · rw [h5] at h3
          have h6 : w = γ y := (List.append_inj' h3 rfl).1
          apply hw
          rw [h6, hinv]
          exact ⟨hy.2, hy.1⟩
    · apply hL1
      intro h
      apply hxE
      rw [hinv] at h
      exact ⟨h.2, h.1⟩
  -- an involution of a finite set with an odd number of elements has a fixed point
  by_contra hno
  have hno' : ∀ w, γ w ≠ w := fun w hw => hno ⟨w, hw⟩
  have hsum : (∑ x ∈ N, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun a _ => γ a) (fun a _ => by decide) (fun a _ _ => hno' a)
      (fun a ha => hNinv a ha) (fun a _ => hinv a)
  rw [Finset.sum_const, hcard] at hsum
  simp at hsum
  have h2 : ((S.card : ZMod 2) * 2) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, mul_zero]
  rw [h2] at hsum
  exact absurd hsum (by decide)

end OMA.P_mo_361649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361649.main) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨n, hn⟩ := hφ OMA.P_mo_361649.flipPerm OMA.P_mo_361649.flipPerm_mem
  -- the conjugate of the flip, as a map on finite words
  let γ : List Bool → List Bool := fun w =>
    φ ⟨OMA.P_mo_361649.flipFun (φ.symm w : ℕ → Bool),
      OMA.P_mo_361649.flipFun_mem (φ.symm w).2⟩
  have hinv : ∀ w, γ (γ w) = w := by
    intro w
    show φ ⟨OMA.P_mo_361649.flipFun (φ.symm (φ ⟨OMA.P_mo_361649.flipFun (φ.symm w : ℕ → Bool),
      OMA.P_mo_361649.flipFun_mem (φ.symm w).2⟩) : ℕ → Bool), _⟩ = w
    have h1 : (⟨OMA.P_mo_361649.flipFun (φ.symm (φ ⟨OMA.P_mo_361649.flipFun
        (φ.symm w : ℕ → Bool), OMA.P_mo_361649.flipFun_mem (φ.symm w).2⟩) : ℕ → Bool),
        OMA.P_mo_361649.flipFun_mem (φ.symm (φ ⟨OMA.P_mo_361649.flipFun
        (φ.symm w : ℕ → Bool), OMA.P_mo_361649.flipFun_mem (φ.symm w).2⟩)).2⟩ :
        OMA.S_mo_361649.eventuallyZero) = φ.symm w := by
      apply Subtype.ext
      simp [OMA.P_mo_361649.flipFun_flipFun]
    rw [h1, Equiv.apply_symm_apply]
  have hvee : ∀ u : List Bool, u.length = n → ∃ u' : List Bool, ∀ v : List Bool,
      γ (u ++ v) = u' ++ v := by
    intro u hu
    obtain ⟨u', hu'⟩ := hn u hu
    refine ⟨u', fun v => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := hu' v
    have h1 : y = ⟨OMA.P_mo_361649.flipFun (φ.symm (u ++ v) : ℕ → Bool),
        OMA.P_mo_361649.flipFun_mem (φ.symm (u ++ v)).2⟩ := Subtype.ext hy1
    rw [← hy2, h1]
  obtain ⟨w, hw⟩ := OMA.P_mo_361649.exists_fixed γ hinv n hvee
  -- a fixed word of `γ` gives a fixed point of the flip, which has none
  have h2 : (⟨OMA.P_mo_361649.flipFun (φ.symm w : ℕ → Bool),
      OMA.P_mo_361649.flipFun_mem (φ.symm w).2⟩ : OMA.S_mo_361649.eventuallyZero) = φ.symm w := by
    apply φ.injective
    rw [Equiv.apply_symm_apply]
    exact hw
  exact OMA.P_mo_361649.flipFun_ne _ (congrArg Subtype.val h2)
