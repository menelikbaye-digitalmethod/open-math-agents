import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2
-- Credit: @ancientastronauttheorist

/-!
The target is modularity of every elliptic curve E over ℚ: a weight-two cusp form on Γ₀(N)
whose q-expansion coefficients are the coefficients a_n of the L-series of E. This file splits
it into the ingredients of the proof by Wiles, Taylor–Wiles, Diamond, Conrad–Diamond–Taylor
(CDT) and Breuil–Conrad–Diamond–Taylor (BCDT), assembled by the 3–5 trick.

Vocabulary (spelled out inline in each H, since only the H's may be defined). V is the
G_ℚ-module E(ℚ̄) = `E.galoisRepresentation`, with G_ℚ = `Field.absoluteGaloisGroup ℚ`.
* E[p] irreducible: no subgroup of V of order p is G_ℚ-stable. (A subgroup of order p lies in
  E[p], so this says ρ̄_{E,p} has no stable line.)
* Good at 3: E[3] irreducible, and there are σ, τ in G_ℚ fixing both square roots of -3 and a
  point x of E[3] with σ(τ x) ≠ τ(σ x). The second clause says that G_{ℚ(√-3)} acts on E[3]
  through a nonabelian group. Since det ρ̄_{E,3} is the mod-3 cyclotomic character, that image lies
  in SL₂(𝔽₃), whose abelian subgroups (orders 1, 2, 3, 4, 6) are absolutely reducible and whose
  nonabelian subgroups (Q₈ and SL₂(𝔽₃)) are absolutely irreducible. So the clause is exactly
  the Taylor–Wiles condition: ρ̄_{E,3} restricted to G_{ℚ(√-3)} is absolutely irreducible.
* E mod-p modular: a cusp form f on Γ₀(N), a prime P of the algebraic integers
  `integralClosure ℤ ℂ` containing p, and M ≥ 1 such that, for every n ≥ 1 coprime to M, the
  coefficient a_n(f) is an algebraic integer congruent to a_n(E) mod P. Asking this for all n
  coprime to M, not only for primes, makes the mod-P reduction of the M-depleted form an
  eigenform with eigenvalues a_ℓ(E). Deligne–Serre then lifts it to a characteristic-zero eigenform
  g with ρ̄_{g} ≅ ρ̄_{E,p}, which is the usual meaning of mod-p modular.

H1 (Langlands–Tunnell). If E[3] is irreducible, then E is mod-3 modular. ρ̄_{E,3} is odd and
   its image lies in GL₂(𝔽₃), a solvable group, so it lifts to a complex representation with
   image in GL₂(ℤ[√-2]). Langlands [Base change for GL(2), 1980] and Tunnell [Bull. AMS 5 (1981)]
   give a weight-one form for that lift. Multiplying by the weight-one Eisenstein series of the
   character of conductor 3, which is ≡ 1 mod 3, gives a form of weight two with trivial
   character, since both characters are χ₋₃. The Deligne–Serre lemma then gives a Γ₀(N)
   eigenform, which is cuspidal because ρ̄_{E,3} is irreducible. See Wiles, Ann. Math. 141 (1995),
   Ch. 5, Thm 5.1 and the argument after it. The eigenform and E have multiplicative
   coefficients with the same Hecke recursion at primes not dividing 3·N·cond(E), so the
   congruence passes from primes to all n coprime to M.
H2 (modularity lifting at p ∈ {3, 5}). If E is mod-p modular and E[p] is irreducible, and for
   p = 3 E is good at 3, then E is modular.
   p = 3: the hypothesis is ρ̄_{E,3} modular and absolutely irreducible on G_{ℚ(√-3)} = G_{ℚ(ζ₃)}.
   This is the setting of Wiles and Taylor–Wiles (Ann. Math. 141, 1995), extended by Diamond
   (Ann. Math. 144, 1996), CDT (JAMS 12, 1999, Thm 7.1.1) and BCDT (JAMS 14, 2001, Thm 5.5 of
   Edixhoven's Bourbaki report 2000), which treat the local types at 3 they need. For every
   local type of an elliptic curve at 3 the statement follows from Kisin (Ann. Math. 170, 2009,
   potentially Barsotti–Tate lifts) and Skinner–Wiles (potentially multiplicative, ordinary). I am
   not sure every case of this general form is stated in exactly this way in one reference.
   p = 5: this is case (1) of the deduction of the modularity theorem in BCDT, as reported by
   Edixhoven (Sém. Bourbaki 1999/2000, exp. 871, §5). There, for E[5] irreducible and ρ̄_{E,5}
   modular, the 5-adic lifting theorems of Diamond (1996, Thm 5.3) in the potentially ordinary case
   and Conrad (Duke 97, 1999, Thm 4.2.1) in the potentially supersingular case are applied.
   The Taylor–Wiles condition on G_{ℚ(√5)} is not a separate hypothesis there, since it holds for
   elliptic curves over ℚ with E[5] irreducible (I have not pinned down the exact lemma).
   The conclusion of H2 holds for every E by BCDT, so H2 is true as stated.
H3 (the 3–5 switch). For every E there is an elliptic curve E′ over ℚ that is good at 3 and
   satisfies a_n(E′) ≡ a_n(E) mod 5 for all n coprime to some M ≥ 1. The curves E′ with
   E′[5] ≅ E[5] (symplectically) are parametrised by a twist of X(5), which has genus 0 and the
   rational point E, so it is ℙ¹ over ℚ. Hilbert irreducibility gives E′ with ρ̄_{E′,3} onto
   GL₂(𝔽₃), so E′ is good at 3 because SL₂(𝔽₃) is nonabelian. See Wiles 1995, Ch. 5, proof of
   Thm 5.2, and BCDT §2.1 (with Manoharmayum's thesis, Cambridge 1998) for the refined version.
   The congruence holds for primes ℓ ∤ 5·cond(E)·cond(E′) as traces of Frobenius on
   E[5] ≅ E′[5], and extends to all n coprime to M = 5·cond(E)·cond(E′) by multiplicativity
   and the Hecke recursion. The registry L-function uses local minimal models, so it is the
   classical one. No hypothesis on E is needed.
H4 (the residual case). If E is not good at 3 and E[5] is reducible, then E is modular. These
   are the curves for which ρ̄_{E,5} is reducible and ρ̄_{E,3} is not absolutely irreducible on
   G_{ℚ(√-3)}. They correspond to rational points on a few modular curves of level 15, X₀(15)
   among them, which has genus 1 and eight rational points, four of them cusps. By CDT
   (JAMS 12, 1999, Lemma 7.2.3, with Elkies), up to isogeny and quadratic twist there are only
   three such curves, each checked to be modular. The one coming from X₀(15) has j = -5·29³/2⁵
   and conductor 50. Modularity is invariant under isogeny, since isogenous curves have the same
   L-series, and under quadratic twist, by twisting the cusp form. This is case (3)
   in Edixhoven's account.

Proof of main (the 3–5 trick). Let E be an elliptic curve over ℚ.
1. If E is good at 3, H1 makes it mod-3 modular and H2 at p = 3 makes it modular.
2. Otherwise, if E[5] is irreducible, H3 gives E′ good at 3, which is modular by step 1. Its
   cusp form has integer coefficients a_n(E′) ≡ a_n(E) mod 5 for n coprime to M. Any prime P
   of the algebraic integers above 5 makes E mod-5 modular. P exists because 1/5 is not an
   algebraic integer, since ℤ is integrally closed. H2 at p = 5 makes E modular.
3. Otherwise E[5] is reducible and E is not good at 3, and H4 applies.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), (p = 3 ∨ p = 5) →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = p ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (p = 3 → ∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
      ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
        E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
          E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (p : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬((¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w ∧ τ.toAlgHom w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- `5` is not a unit among the algebraic integers, since `1 / 5` is not an algebraic integer. -/
theorem not_isUnit_five : ¬IsUnit (5 : integralClosure ℤ ℂ) := by
  rintro ⟨u, hu⟩
  have hv : ((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) * 5 = 1 := by
    rw [← hu]; exact u.inv_mul
  have hc : (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ) = ((1 / 5 : ℚ) : ℂ) := by
    have := congrArg (fun z : integralClosure ℤ ℂ ↦ (z : ℂ)) hv
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    push_cast
    have h5 : ((5 : integralClosure ℤ ℂ) : ℂ) = 5 := rfl
    rw [h5] at this
    field_simp
    linear_combination this
  have hint : IsIntegral ℤ (((1 / 5 : ℚ) : ℂ)) := by
    rw [← hc]; exact (u⁻¹ : (integralClosure ℤ ℂ)ˣ).val.2
  have hq : IsIntegral ℤ (1 / 5 : ℚ) := by
    have e : ((1 / 5 : ℚ) : ℂ) = ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (1 / 5 : ℚ) := rfl
    rw [e] at hint
    exact (isIntegral_algHom_iff _ (RingHom.injective _)).mp hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have : (5 * y : ℚ) = 1 := by
    have : (y : ℚ) = 1 / 5 := by simpa using hy
    rw [this]; norm_num
  have h' : 5 * y = 1 := by exact_mod_cast this
  omega

/-- There is a prime of the algebraic integers above `5`. -/
theorem exists_prime_above_five :
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((5 : ℕ) : integralClosure ℤ ℂ) ∈ P := by
  have hne : Ideal.span {((5 : ℕ) : integralClosure ℤ ℂ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact_mod_cast not_isUnit_five
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨P, hP.isPrime, hle (Ideal.subset_span rfl)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  have key := fun (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] h ↦
    h2 E 3 (Or.inl rfl) (And.left h) (fun _ ↦ And.right h) (h1 E (And.left h))
  intro E hE
  refine (em _).elim (key E) (fun hg ↦ ?_)
  refine (em _).elim (h4 E hg) (fun h5 ↦ ?_)
  obtain ⟨E', hE', hg', M, hM, hcong⟩ := h3 E
  obtain ⟨N, hN, f, hf⟩ := key E' hg'
  obtain ⟨P, hP, h5P⟩ := exists_prime_above_five
  refine h2 E 5 (Or.inr rfl) h5 (by omega) ⟨N, hN, f, P, hP, h5P, M, hM, fun n hn hco ↦
    ⟨(E'.LFunction n : integralClosure ℤ ℂ), by rw [hf n hn]; rfl, ?_⟩⟩
  obtain ⟨k, hk⟩ := hcong n hco
  have : (E'.LFunction n : integralClosure ℤ ℂ) - (E.LFunction n : integralClosure ℤ ℂ) =
      ((5 : ℕ) : integralClosure ℤ ℂ) * (k : integralClosure ℤ ℂ) := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [this]
  exact P.mul_mem_right _ h5P

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
