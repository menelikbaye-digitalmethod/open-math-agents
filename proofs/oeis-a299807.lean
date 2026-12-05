import OMAStatements.S_oeis_a299807
import Mathlib

namespace A299807Proof

open Finset

theorem sum_eq (p : ℕ) (ζ : ℂ) (m : Multiset (Fin p)) :
    (m.map (fun i : Fin p => ζ ^ (i : ℕ))).sum = ∑ i : Fin p, (m.count i : ℂ) * ζ ^ (i : ℕ) := by
  rw [sum_multiset_map_count, sum_subset (subset_univ _)]
  · exact sum_congr rfl fun i _ => by simp
  · intro i _ hi
    simp [Multiset.count_eq_zero.mpr (by simpa using hi)]

theorem inj (p k : ℕ) [hp : Fact p.Prime] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (fun m : Sym (Fin p) k =>
      ((m : Multiset (Fin p)).map (fun i : Fin p => ζ ^ (i : ℕ))).sum) := by
  intro m m' hmm
  simp only [sum_eq] at hmm
  let a : Fin p → ℤ := fun i =>
    ((m : Multiset (Fin p)).count i : ℤ) - ((m' : Multiset (Fin p)).count i : ℤ)
  have h0 : ∑ i, (a i : ℂ) * ζ ^ (i : ℕ) = 0 := by
    simp only [a, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, hmm, sub_self]
  have heq := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp.out hζ a).mp h0
  have hsum : ∑ i, a i = 0 := by
    simp only [a, sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, Multiset.sum_count_eq_card (by simp),
      Multiset.sum_count_eq_card (by simp)]
    simp
  have hz (i : Fin p) : a i = 0 := by
    have h : (p : ℤ) * a i = 0 := by simpa only [fun j => heq j i,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.out.ne_zero)
  apply Sym.coe_injective
  ext i
  exact_mod_cast sub_eq_zero.mp (hz i)

theorem T_eq (p k : ℕ) (hp : p.Prime) :
    OMA.S_oeis_a299807.T p k = Nat.choose (k + p - 1) (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  have hset : {z : ℂ | ∃ s : Multiset ℂ, Multiset.card s = k ∧ (∀ x ∈ s, x ^ p = 1) ∧ s.sum = z}
      = Set.range (fun m : Sym (Fin p) k =>
        ((m : Multiset (Fin p)).map (fun i : Fin p => ζ ^ (i : ℕ))).sum) := by
    ext z
    constructor
    · rintro ⟨s, hs, hroot, rfl⟩
      have hex : ∀ x : ℂ, ∃ i : Fin p, x ^ p = 1 → ζ ^ (i : ℕ) = x := fun x => by
        by_cases hx : x ^ p = 1
        · obtain ⟨i, hi, hix⟩ := hζ.eq_pow_of_pow_eq_one hx
          exact ⟨⟨i, hi⟩, fun _ => hix⟩
        · exact ⟨⟨0, hp.pos⟩, (hx ·|>.elim)⟩
      choose e he using hex
      refine ⟨⟨s.map e, by simpa using hs⟩, ?_⟩
      simp only [Sym.coe_mk, Multiset.map_map]
      congr 1
      conv_rhs => rw [← Multiset.map_id s]
      exact Multiset.map_congr rfl fun x hx => he x (hroot x hx)
    · rintro ⟨m, rfl⟩
      refine ⟨_, by simp, ?_, rfl⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  unfold OMA.S_oeis_a299807.T
  rw [hset, Set.ncard_range_of_injective (inj p k ζ hζ), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  have := hp.pos
  rw [add_comm k p]
  exact Nat.choose_symm_of_eq_add (by omega)

end A299807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299807.main := by
  intro p hp
  refine ⟨fun k => A299807Proof.T_eq p k hp, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simpa [A299807Proof.T_eq _ _ hp, add_comm] using
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ d
