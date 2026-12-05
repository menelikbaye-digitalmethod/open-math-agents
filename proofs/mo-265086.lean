import OMAStatements.S_mo_265086
import Mathlib

private abbrev K := ZMod 2

private def S : Subring (K × (ℕ → K × K)) where
  carrier := {a | ∃ N, ∀ n ≥ N, a.2 n = (a.1, a.1)}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  neg_mem' := by rintro a ⟨N, ha⟩; exact ⟨N, fun n hn => by change -a.2 n = (-a.1, -a.1); rw [ha n hn]; rfl⟩
  add_mem' := by rintro a b ⟨N, ha⟩ ⟨M, hb⟩; exact ⟨max N M, fun n hn => by
    change a.2 n + b.2 n = (a.1 + b.1, a.1 + b.1); rw [ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]; rfl⟩
  mul_mem' := by rintro a b ⟨N, ha⟩ ⟨M, hb⟩; exact ⟨max N M, fun n hn => by
    change a.2 n * b.2 n = (a.1 * b.1, a.1 * b.1); rw [ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]; rfl⟩

private def spk (n : ℕ) (v : K × K) : ↥S :=
  ⟨(0, fun k => if k = n then v else 0), n + 1, fun k hk => by simp [show k ≠ n by omega]; rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_265086.main := by
  have idem (a : ↥S) : IsIdempotentElem a := by
    have sq : ∀ c : K, c * c = c := by decide
    exact Subtype.ext (Prod.ext (sq _) (funext fun _ => Prod.ext (sq _) (sq _)))
  let ax : Ideal ↥S :=
    { carrier := {a | ∀ n, (a.1.2 n).2 = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun ha hb n => by change _ + _ = 0; rw [ha n, hb n, add_zero]
      smul_mem' := fun a _ hb n => by change _ * _ = 0; rw [hb n, mul_zero] }
  let res : ↥S →+* K := (RingHom.fst K _).comp S.subtype
  refine ⟨↥S, inferInstance, ⟨fun a => (idem a).eq_zero_of_isNilpotent⟩, ax, RingHom.ker res,
    (IsMinimalPrime.iff_minimal _).mpr ⟨RingHom.ker_isPrime res, fun Q hQ hQP a ha => ?_⟩,
    fun a ha => ?_, fun a ha => ?_⟩
  · have he : a * (1 - a) = 0 := by rw [mul_sub, mul_one, (idem a).eq, sub_self]
    refine (hQ.mem_or_mem (he ▸ Q.zero_mem)).resolve_right fun hm => one_ne_zero (α := K) ?_
    have h1 := hQP hm
    rwa [RingHom.mem_ker, map_sub, map_one, RingHom.mem_ker.mp ha, sub_zero] at h1
  · obtain ⟨n, hn⟩ := a.2
    have hz := congrArg (fun z : ↥S => (z.1.2 n).1)
      (Submodule.mem_annihilator.mp ha (spk n (1, 0)) fun k => by change (if k = n then (1, 0) else (0 : K × K)).2 = 0; split <;> rfl)
    change (a.1.2 n).1 * (if n = n then ((1, 0) : K × K) else 0).1 = 0 at hz
    change a.1.1 = 0; simpa [hn n le_rfl] using hz
  · obtain ⟨n, hn⟩ := a.2
    have hr : spk n (0, 1) ∈ ax.annihilator := Submodule.mem_annihilator.mpr fun b hb =>
      Subtype.ext <| Prod.ext (zero_mul _) <| funext fun k => by
        change (if k = n then (0, 1) else (0 : K × K)) * b.1.2 k = 0
        split
        · exact Prod.ext (zero_mul _) (by change 1 * _ = 0; rw [one_mul, hb k])
        · exact zero_mul _
    have hz := congrArg (fun z : ↥S => (z.1.2 n).2) (Submodule.mem_annihilator.mp ha _ hr)
    change (a.1.2 n).2 * (if n = n then ((0, 1) : K × K) else 0).2 = 0 at hz
    change a.1.1 = 0; simpa [hn n le_rfl] using hz
