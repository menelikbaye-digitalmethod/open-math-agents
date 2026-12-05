import OMAStatements.S_oeis_a348007

namespace OMA.S_oeis_a348007

private theorem orbit_succ (n i : ℕ) : orbit n (i + 1) = step (orbit n i) :=
  Function.iterate_succ_apply' step i n

private def InTail (x : ℕ) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8

/-- The only entrance into the final four values from outside is 16 → 8. -/
private theorem entrance_value {x : ℕ} (hout : ¬ InTail x) (hin : InTail (step x)) :
    x = 16 := by
  unfold InTail at hout hin
  unfold step at hin
  split at hin <;> omega

private theorem four_halvings {n t : ℕ} (hstart : ¬ InTail n) (hhit : orbit n t = 1) :
    ∃ i, HalvingRun n t i 4 := by
  classical
  have enters : ∃ j, InTail (orbit n j) := ⟨t, Or.inl hhit⟩
  have hfirst : InTail (orbit n (Nat.find enters)) := Nat.find_spec enters
  have hle : Nat.find enters ≤ t := Nat.find_min' enters (Or.inl hhit)
  have hpos : 0 < Nat.find enters := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hfirst
    exact hstart hfirst
  let i := Nat.find enters - 1
  have hnext : i + 1 = Nat.find enters := by dsimp [i]; omega
  have hout : ¬ InTail (orbit n i) := Nat.find_min enters (by omega)
  have hin : InTail (step (orbit n i)) := by
    rw [← orbit_succ, hnext]
    exact hfirst
  have h16 : orbit n i = 16 := entrance_value hout hin
  have shift (j : ℕ) : orbit n (i + j) = orbit 16 j := by
    calc
      orbit n (i + j) = step^[j] (orbit n i) := by
        rw [Nat.add_comm i j]
        exact Function.iterate_add_apply step j i n
      _ = orbit 16 j := congrArg (fun x => step^[j] x) h16
  have fits : i + 4 ≤ t := by
    by_contra! h
    have hsum : i + (t - i) = t := by omega
    have hshort := shift (t - i)
    rw [hsum, hhit] at hshort
    have noHit : ∀ j : Fin 4, orbit 16 j.val ≠ 1 := by decide
    exact noHit ⟨t - i, by omega⟩ hshort.symm
  refine ⟨i, by decide, fits, ?_⟩
  intro j hj
  rw [shift]
  have evenPrefix : ∀ j : Fin 4, orbit 16 j.val % 2 = 0 := by decide
  exact evenPrefix ⟨j, hj⟩

private theorem mem_runs {n t i k : ℕ} : (i, k) ∈ runs n t ↔ HalvingRun n t i k := by
  classical
  rw [runs, Finset.mem_filter]
  constructor
  · exact And.right
  · intro hr
    have hpos := hr.1
    have hfit := hr.2.1
    refine ⟨Finset.mk_mem_product (Finset.mem_range.mpr ?_) (Finset.mem_range.mpr ?_), hr⟩ <;>
      omega

private theorem bestStart_attains {n t i : ℕ} (hfour : HalvingRun n t i 4) :
    ∃ j, HalvingRun n t j (longest n t) ∧ 4 ≤ longest n t ∧
      bestStart n t = orbit n j := by
  have hi : (i, 4) ∈ runs n t := mem_runs.mpr hfour
  have hlen : 4 ≤ longest n t := Finset.le_sup (f := Prod.snd) hi
  obtain ⟨p, hp, hpl⟩ := Finset.exists_mem_eq_sup _ ⟨(i, 4), hi⟩ Prod.snd
  have hmax : ((runs n t).filter (fun q => q.2 = longest n t)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, hpl.symm⟩⟩
  obtain ⟨⟨j, k⟩, hj, heq⟩ := Finset.exists_mem_eq_sup _ hmax (fun p => orbit n p.1)
  obtain ⟨hmem, hk⟩ := Finset.mem_filter.mp hj
  exact ⟨j, hk ▸ mem_runs.mp hmem, hlen, heq⟩

private theorem mod_sixteen_of_run {n t i k : ℕ} (hr : HalvingRun n t i k)
    (hlen : 4 ≤ k) : orbit n i % 16 = 0 := by
  have twice (j : ℕ) (hj : j < 4) :
      orbit n (i + j) = 2 * orbit n (i + (j + 1)) := by
    have he := hr.2.2 j (by omega)
    rw [← Nat.add_assoc, orbit_succ, step, if_pos he]
    omega
  have h0 : orbit n i = 2 * orbit n (i + 1) := twice 0 (by decide)
  have h1 : orbit n (i + 1) = 2 * orbit n (i + 2) := twice 1 (by decide)
  have h2 : orbit n (i + 2) = 2 * orbit n (i + 3) := twice 2 (by decide)
  have h3 : orbit n (i + 3) = 2 * orbit n (i + 4) := twice 3 (by decide)
  omega

end OMA.S_oeis_a348007

open OMA.S_oeis_a348007 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348007.main := by
  classical
  intro collatz n hn h2 h4 h8
  have reaches := collatz n (by omega)
  have hit : orbit n (firstHit n) = 1 := by
    rw [firstHit, dif_pos reaches]
    exact Nat.find_spec reaches
  have outside : ¬ InTail n := by
    unfold InTail
    omega
  obtain ⟨i, hfour⟩ := four_halvings outside hit
  obtain ⟨j, hj, hlen, hbest⟩ := bestStart_attains hfour
  refine ⟨?_, ⟨i, hfour⟩⟩
  rw [a, if_pos reaches, hbest]
  exact_mod_cast mod_sixteen_of_run hj hlen
