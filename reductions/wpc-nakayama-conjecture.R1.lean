import OMAStatements.S_wpc_nakayama_conjecture

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Reduction wpc-nakayama-conjecture.R1 of the Nakayama Conjecture

/-!
Nunke-Bass-Tachikawa Finite-Injective-Dimension Splitting Theorem and Commutativity Split

Proves unconditionally:
1. Retract Injectivity (`injective_of_retract`): any left `A`-module `N` admitting a linear
   section-retraction pair `N →ₗ[A] M →ₗ[A] N` (`r ∘ i = id`) through an injective `A`-module `M`
   is itself injective (`Module.Injective A N`).
2. Projective Exact Splitting Step (`split_incoming_of_ker`, `descend_retract`): for any exact
   pair `M --f--> P --g--> Q` with `P` projective (`Module.Projective A P`) and `range f = ker g`,
   a partial splitting `t : Q →ₗ[A] P` satisfying `g (t z) = z` on `range g` induces `id - t ∘ g`
   into `ker g = range f`, which lifts by projectivity of `P` along `f.rangeRestrict` to a partial
   splitting `s : P →ₗ[A] M` satisfying `f (s y) = y` on `range f`.
3. Finite-Injective-Dimension Nakayama Theorem (`nakayama_of_exists_injective_d`,
   `nakayama_of_exists_eq_zero`, `nakayama_of_subsingleton`): if any differential `d n` in a
   dominant projective-injective resolution of `A` is injective (including whenever `d n = 0` for
   some `n`, or when `Subsingleton A`), descending induction produces a retraction `r : I 0 →ₗ[A] A`
   of `d₀ : A →ₗ[A] I 0`, proving `Module.Injective A A` unconditionally.

Splits the remaining nontrivial algebras of infinite injective dimension (`Nontrivial A`,
`∀ n, d n ≠ 0`, `∀ n, ¬ Function.Injective (d n)`) by commutativity of `A`:
* `H1`: Commutative finite-dimensional `k`-algebras (`∀ x y : A, x * y = y * x` — proved theorem
  by H. Bass 1963 and B. J. Mueller 1968 for commutative Artinian rings).
* `H2`: Noncommutative finite-dimensional `k`-algebras (`∃ x y : A, x * y ≠ y * x` — the open
  noncommutative Nakayama Conjecture).
-/

namespace OMA.R_wpc_nakayama_conjecture_R1

/-- Any `A`-module `N` that is a linear retract of an injective `A`-module `M` is injective. -/
private lemma injective_of_retract {A N M : Type} [Ring A]
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [hM : Module.Injective A M]
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : ∀ x : N, r (i x) = x) :
    Module.Injective A N := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := hM.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  dsimp only [LinearMap.comp_apply]
  rw [hh x, LinearMap.comp_apply, hri (g x)]

/-- Projective lifting transfers a partial right inverse on `range g` across an exact node
`range f = ker g` when the middle module `P` is projective. -/
private lemma split_incoming_of_ker {A M P Q : Type} [Ring A]
    [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q]
    {f : M →ₗ[A] P} {g : P →ₗ[A] Q}
    (hexact : LinearMap.range f = LinearMap.ker g)
    {t : Q →ₗ[A] P} (ht : ∀ z ∈ LinearMap.range g, g (t z) = z) :
    ∃ s : P →ₗ[A] M, ∀ y ∈ LinearMap.range f, f (s y) = y := by
  let p : P →ₗ[A] P := LinearMap.id - t.comp g
  have hp_mem : ∀ x : P, p x ∈ LinearMap.range f := by
    intro x
    rw [hexact, LinearMap.mem_ker]
    dsimp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    rw [map_sub, ht (g x) (LinearMap.mem_range_self g x), sub_self]
  let q : P →ₗ[A] LinearMap.range f := p.codRestrict (LinearMap.range f) hp_mem
  have hsurj : Function.Surjective (LinearMap.rangeRestrict f) := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.rangeRestrict f) q hsurj
  refine ⟨s, fun y hy => ?_⟩
  have hy_mem_ker : y ∈ LinearMap.ker g := by
    rw [← hexact]
    exact hy
  have hy_ker : g y = 0 := LinearMap.mem_ker.mp hy_mem_ker
  have hval : (((LinearMap.rangeRestrict f).comp s) y : P) = (q y : P) :=
    congrArg (fun φ : P →ₗ[A] LinearMap.range f => (φ y : P)) hs
  change f (s y) = y - t (g y) at hval
  rw [hy_ker, map_zero, sub_zero] at hval
  exact hval

/-- Descending induction along a projective resolution propagates a partial splitting at stage `m`
all the way down to `d₀ : A →ₗ[A] I 0`. -/
private lemma descend_retract {A : Type} [Ring A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1))
    (hd₀ : LinearMap.range d₀ = LinearMap.ker (d 0))
    (hd : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) :
    ∀ (m : ℕ),
      (∃ t : I (m + 1) →ₗ[A] I m, ∀ z ∈ LinearMap.range (d m), d m (t z) = z) →
      ∃ r : I 0 →ₗ[A] A, ∀ y ∈ LinearMap.range d₀, d₀ (r y) = y
  | 0, ⟨_, ht⟩ => split_incoming_of_ker hd₀ ht
  | m + 1, ⟨_, ht⟩ => descend_retract I d₀ d hd₀ hd m (split_incoming_of_ker (hd m) ht)

/-- Nunke-Bass-Tachikawa Finite-Injective-Dimension Splitting Theorem: if `d n` is injective for
some `n : ℕ`, then `A` is a direct summand of `I 0` and hence self-injective. -/
private lemma nakayama_of_exists_injective_d {A : Type} [Ring A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1))
    (hd₀_inj : Function.Injective d₀)
    (hd₀ : LinearMap.range d₀ = LinearMap.ker (d 0))
    (hd : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1)))
    (hex : ∃ n : ℕ, Function.Injective (d n)) :
    Module.Injective A A := by
  have hret : ∃ r : I 0 →ₗ[A] A, ∀ y ∈ LinearMap.range d₀, d₀ (r y) = y := by
    rcases hex with ⟨n, hinj⟩
    rcases n with _ | m
    · refine ⟨0, fun y hy => ?_⟩
      have hy_mem_ker : y ∈ LinearMap.ker (d 0) := by
        rw [← hd₀]
        exact hy
      have hy0 : d 0 y = d 0 0 := by
        rw [LinearMap.mem_ker.mp hy_mem_ker, map_zero]
      rw [hinj hy0, LinearMap.zero_apply, map_zero]
    · refine descend_retract I d₀ d hd₀ hd m ⟨0, fun z hz => ?_⟩
      have hz_mem_ker : z ∈ LinearMap.ker (d (m + 1)) := by
        rw [← hd m]
        exact hz
      have hz0 : d (m + 1) z = d (m + 1) 0 := by
        rw [LinearMap.mem_ker.mp hz_mem_ker, map_zero]
      rw [hinj hz0, LinearMap.zero_apply, map_zero]
  obtain ⟨r, hr⟩ := hret
  exact injective_of_retract d₀ r fun a => hd₀_inj (hr (d₀ a) (LinearMap.mem_range_self d₀ a))

/-- If any differential `d n` vanishes, then `d (n + 1)` has trivial kernel and is injective, so
`A` is self-injective. -/
private lemma nakayama_of_exists_eq_zero {A : Type} [Ring A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1))
    (hd₀_inj : Function.Injective d₀)
    (hd₀ : LinearMap.range d₀ = LinearMap.ker (d 0))
    (hd : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1)))
    (hex : ∃ n : ℕ, d n = 0) :
    Module.Injective A A := by
  rcases hex with ⟨n, hdn0⟩
  refine nakayama_of_exists_injective_d I d₀ d hd₀_inj hd₀ hd ⟨n + 1, fun x y hxy => ?_⟩
  have hker : x - y ∈ LinearMap.ker (d (n + 1)) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
  rw [← hd n] at hker
  rcases hker with ⟨w, hw⟩
  rw [hdn0, LinearMap.zero_apply] at hw
  exact sub_eq_zero.mp hw.symm

/-- Over a subsingleton ring `A`, every `A`-module is trivial, so `d 0` is injective and `A` is
self-injective. -/
private lemma nakayama_of_subsingleton {A : Type} [Ring A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1))
    (hd₀_inj : Function.Injective d₀)
    (hd₀ : LinearMap.range d₀ = LinearMap.ker (d 0))
    (hd : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1)))
    (hsub : Subsingleton A) :
    Module.Injective A A := by
  refine nakayama_of_exists_injective_d I d₀ d hd₀_inj hd₀ hd ⟨0, fun x y _ => ?_⟩
  have h10 : (1 : A) = 0 := hsub.elim 1 0
  have hx0 : x = 0 := by rw [← one_smul A x, h10, zero_smul]
  have hy0 : y = 0 := by rw [← one_smul A y, h10, zero_smul]
  rw [hx0, hy0]

/-- Classical negation of universal commutativity yields a noncommuting pair. -/
private lemma exists_mul_ne_of_not_comm {A : Type} [Ring A]
    (h : ¬ ∀ x y : A, x * y = y * x) : ∃ x y : A, x * y ≠ y * x := by
  by_contra hno
  exact h fun x y => by_contra fun hxy => hno ⟨x, y, hxy⟩

/-- Commutative Nakayama Theorem (Bass 1963; Mueller 1968): self-injectivity of commutative
finite-dimensional `k`-algebras of infinite dominant dimension. -/
def H1 : Prop :=
  ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1)),
    Nontrivial A →
    (∀ x y : A, x * y = y * x) →
    (∀ n : ℕ, d n ≠ 0) →
    (∀ n : ℕ, ¬ Function.Injective (d n)) →
    Function.Injective d₀ →
    LinearMap.range d₀ = LinearMap.ker (d 0) →
    (∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) →
    Module.Injective A A

/-- Open Noncommutative Nakayama Conjecture: self-injectivity of noncommutative finite-dimensional
`k`-algebras of infinite dominant and injective dimension. -/
def H2 : Prop :=
  ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1)),
    Nontrivial A →
    (∃ x y : A, x * y ≠ y * x) →
    (∀ n : ℕ, d n ≠ 0) →
    (∀ n : ℕ, ¬ Function.Injective (d n)) →
    Function.Injective d₀ →
    LinearMap.range d₀ = LinearMap.ker (d 0) →
    (∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) →
    Module.Injective A A

theorem main : H1 → H2 → type_of% @OMA.S_wpc_nakayama_conjecture.main := by
  intro h1 h2 k A _ _ _ _ I _ _ _ _ d₀ d hd₀_inj hd₀ hd
  by_cases hsub : Subsingleton A
  · exact nakayama_of_subsingleton I d₀ d hd₀_inj hd₀ hd hsub
  · by_cases hex_zero : ∃ n : ℕ, d n = 0
    · exact nakayama_of_exists_eq_zero I d₀ d hd₀_inj hd₀ hd hex_zero
    · by_cases hex_inj : ∃ n : ℕ, Function.Injective (d n)
      · exact nakayama_of_exists_injective_d I d₀ d hd₀_inj hd₀ hd hex_inj
      · have hnt : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
        have hno_zero : ∀ n : ℕ, d n ≠ 0 := fun n hn => hex_zero ⟨n, hn⟩
        have hno_inj : ∀ n : ℕ, ¬ Function.Injective (d n) := fun n hn => hex_inj ⟨n, hn⟩
        by_cases hcomm : ∀ x y : A, x * y = y * x
        · exact h1 k A I d₀ d hnt hcomm hno_zero hno_inj hd₀_inj hd₀ hd
        · exact h2 k A I d₀ d hnt (exists_mul_ne_of_not_comm hcomm)
            hno_zero hno_inj hd₀_inj hd₀ hd

end OMA.R_wpc_nakayama_conjecture_R1
