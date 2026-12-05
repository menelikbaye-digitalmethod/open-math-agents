import Mathlib

/-! # Total transform of an effective Cartier divisor in blow-up
https://mathoverflow.net/questions/235793

The affine Noetherian integral case of the proposed identity, on an arbitrary
standard blow-up chart. The closed point is the maximal ideal `m`. Its order
can be tested by membership in powers of `m` in the affine ring: the powers
of a maximal ideal are primary, so localization at `m` does not change
this test. The ambient domain `S` contains the indicated fractions, which
are unique by cancellation. The chart ring is `R[m/a]`, the exceptional
ideal there is `(a)`, and the proper transform ideal is the contraction of
`(f)` from the open where `a` is invertible, i.e. the saturation by `a`.
A counterexample to this affine integral case disproves the general claim.
-/
namespace OMA.S_mo_235793

def chart {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (m : Ideal R) (a : R) : Subring S :=
  Subring.closure (Set.range i ∪ {b | ∃ x ∈ m, i a * b = i x})

def saturation {R : Type*} [CommRing R] (I : Ideal R) (a : R) : Ideal R where
  carrier := {x | ∃ n : ℕ, a ^ n * x ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    refine ⟨n+k, ?_⟩
    rw [pow_add, mul_add]
    exact I.add_mem (by simpa [mul_assoc, mul_comm, mul_left_comm] using I.mul_mem_left (a^k) hn)
      (by simpa [mul_assoc] using I.mul_mem_left (a^n) hk)
  smul_mem' := by
    rintro r x ⟨n, hn⟩
    exact ⟨n, by simpa [smul_eq_mul, mul_left_comm] using I.mul_mem_left r hn⟩

theorem main :
    ∀ (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [CommRing S] [IsDomain S] (i : R →+* S), Function.Injective i →
    ∀ (m : Ideal R), m.IsMaximal →
    ∀ (a f : R), a ∈ m → a ≠ 0 → f ∈ m → f ≠ 0 →
    (∀ x ∈ m, ∃ b : S, i a * b = i x) →
    ∀ d : ℕ, f ∈ m ^ d → f ∉ m ^ (d+1) →
    let B := chart i m a
    let a' : B := ⟨i a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
    let f' : B := ⟨i f, Subring.subset_closure (Or.inl ⟨f, rfl⟩)⟩
    Ideal.span {f'} = saturation (Ideal.span {f'}) a' * (Ideal.span {a'}) ^ d := by
  sorry

end OMA.S_mo_235793
