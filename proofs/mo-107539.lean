import OMAStatements.S_mo_107539
import Mathlib

namespace OMA.P_mo_107539

open FirstOrder OMA.S_mo_107539

private def natTerm : ℕ → Language.ring.Term Unit
  | 0 => 0
  | n + 1 => natTerm n + 1

private def intTerm : ℤ → Language.ring.Term Unit
  | .ofNat n => natTerm n
  | .negSucc n => -natTerm (n + 1)

private theorem realizeNat {K : Type} [Field K] [Ring.CompatibleRing K]
    (v : Unit → K) (n : ℕ) : (natTerm n).realize v = n := by
  induction n with
  | zero => simp [natTerm]
  | succ n ih => simp [natTerm, ih]

private theorem realizeInt {K : Type} [Field K] [Ring.CompatibleRing K]
    (v : Unit → K) (a : ℤ) : (intTerm a).realize v = a := by
  cases a <;> simp [intTerm, realizeNat]

private def rationalSentence : CountableSentence :=
  ⟨fun (a, b) => (natTerm (b + 1) * Language.Term.var ()).equal (intTerm a)⟩

private theorem rationalHolds (K : Type) [Field K] :
    rationalSentence.Holds K ↔
      ∀ x : K, ∃ (a : ℤ) (b : ℕ), ((b + 1 : ℕ) : K) * x = (a : K) := by
  simp [CountableSentence.Holds, rationalSentence, Language.Formula.realize_equal,
    realizeNat, realizeInt, Prod.exists]

theorem main : ∃ s : CountableSentence,
    ∀ (K : Type) [Field K] [CharZero K], s.Holds K ↔ Nonempty (ℚ ≃+* K) := by
  refine ⟨rationalSentence, ?_⟩
  intro K _ _
  rw [rationalHolds]
  constructor
  · intro hx
    refine ⟨RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective, ?_⟩⟩
    intro x
    obtain ⟨a, b, hab⟩ := hx x
    refine ⟨(a : ℚ) / ((b + 1 : ℕ) : ℚ), ?_⟩
    rw [map_div₀, map_intCast, map_natCast]
    apply (div_eq_iff (by exact_mod_cast (Nat.succ_ne_zero b))).mpr
    simpa [mul_comm] using hab.symm
  · rintro ⟨e⟩ x
    obtain ⟨q, rfl⟩ := e.surjective x
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have heq : (q.den : ℚ) * q = (q.num : ℚ) := by
      simpa [mul_comm] using ((div_eq_iff hd).mp q.num_div_den).symm
    refine ⟨q.num, q.den - 1, ?_⟩
    have hden : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
    rw [hden]
    have hmap := congrArg (fun z : ℚ => e z) heq
    change e ((q.den : ℚ) * q) = e (q.num : ℚ) at hmap
    rw [map_mul, map_natCast, map_intCast] at hmap
    exact hmap

end OMA.P_mo_107539

theorem OMA.solution : type_of% @OMA.S_mo_107539.main := OMA.P_mo_107539.main
